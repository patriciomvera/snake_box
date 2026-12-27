import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s44447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712114409) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 16643981379) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 14966882372) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 1062977066146562152) (lf 2056413) (lf 2056413))) (node (node (lf 92918464454791) (lf 3244301) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 927836086473162780) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 114358336749576) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 97867675353126) (lf 1990819) (lf 1990819))) (node (node (lf 5301739535) (lf 3260741) (lf 5301739535) (lf 5301739535)) (node (lf 130304812884133) (lf 136350985551916) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 130851279847436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 936852088532107314) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 12148170917) (lf 14161084424) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726246480931749908) (lf 7010564470111323176980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9224480056519836713138))) (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 123156108132496) (lf 9663905808) (lf 123156108132496) (lf 123156108132496)) (node (lf 55530505183301) (lf 720654014831771656) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321693) (lf 91270471270436) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3440925) (lf 1006739467) (lf 1006739467)) (node (lf 97318121808009) (lf 15033171996) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 747685508469276684) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 130853024677926) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764490) (lf 3457359) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228259855) (lf 136351522422836) (lf 4228259855) (lf 4228259855)) (node (lf 44535523156041) (lf 7674638246268285353998) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 1062957276816310340) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 3539327) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 116011094409236) (lf 134702322458773) (lf 134702322458773)) (node (lf 974919) (lf 765702107344224292) (lf 974919) (lf 974919)) (lf 112434676557187076642734132))) (node (node (node (lf 11074084997) (lf 1139544861982818492) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 112159850332176) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 6125057697579801018376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778271) (lf 97867541135396) (lf 778271) (lf 778271))) (node (node (lf 24740957888523) (lf 3162407) (lf 24740957888523) (lf 24740957888523)) (node (lf 1053936882281627786) (lf 98966650126366) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 8781388846397831544844) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 114360618450986) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 3318163) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 123158724870216) (lf 3288702993) (lf 3288702993)) (node (lf 6510223433) (lf 114358739402766) (lf 6510223433) (lf 6510223433)) (node (lf 1040495) (lf 8707800055974254477374) (lf 1040495) (lf 1040495))) (node (node (lf 10134659209) (lf 10603749406) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 14966620196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 792727003643379754) (lf 2023575) (lf 2023575)) (lf 134705544077493))) (node (node (node (lf 10134610055) (lf 3195139) (lf 10134610055) (lf 10134610055)) (node (lf 100616656707719) (lf 918821190502694940) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 93467615510536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714698912) (lf 8781695104366632828964) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112711552835723) (lf 3522869) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511147) (lf 109962437656616) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960662733) (lf 882808890453426188) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108474212521) (lf 12617908272) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114909770817677) (lf 3285391) (lf 114909770817677) (lf 114909770817677)) (node (lf 7717969971) (lf 136353669906516) (lf 7717969971) (lf 7717969971)) (node (lf 1008921229322190992) (lf 6493992585651732906004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449747505) (lf 8781713142954398154832) (lf 7449747505) (lf 7449747505))) (node (node (lf 237595) (lf 13422362659) (lf 237595) (lf 237595)) (node (lf 1414197357364723738) (lf 116011094655026) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 16711885001) (lf 103366039699506) (lf 16711885001) (lf 16711885001)) (lf 16712130743)))) (node (node (node (node (lf 1106053) (lf 2056315) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 16912449603) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819284126) (lf 1099008065611399276) (lf 12819284126) (lf 12819284126)) (node (lf 1826971) (lf 1099008062188847212) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111943) (lf 3408145) (lf 110512261111943) (lf 110512261111943)) (node (lf 10920940892388331913224) (lf 12080021532) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107668906181) (lf 130851011411976) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 12617826342) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794823) (lf 3424585) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488486564) (lf 7600959372857044434988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 765699907113009166) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 9002866889763781591090) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122323) (lf 3391869) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 950357387305697292) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1062952876085444628) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306159669))) (node (node (node (lf 872488965) (lf 1711436586065690716) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 1008885487810871312) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 78074452492296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369933) (lf 93469494558756) (lf 8389369933) (lf 8389369933))) (node (node (lf 9597722763) (lf 3359007) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 918844280247222300) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 855771899526365196) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 96768432144426) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3391829) (lf 9346855575561) (lf 9346855575561)) (node (lf 2886000655) (lf 7822320306140008218676) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412361) (lf 846774596010393614) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 1071971073140834384) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 13087408144) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578646) (lf 14966489108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777875) (lf 855774099891798052) (lf 1777875) (lf 1777875)) (lf 139104664576213))) (node (node (node (lf 13221601413) (lf 14093884496544365527102) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 136349106503696) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 7231862342004387381256) (lf 5302198343) (lf 5302198343)) (node (lf 1826975) (lf 1062952877159186468) (lf 1826975) (lf 1826975))) (node (node (lf 42334217707533) (lf 3391789) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 113260301500446) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 8707610877302113878028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121032807) (lf 130853293113386) (lf 8121032807) (lf 8121032807))) (node (node (lf 97316511015053) (lf 3473761) (lf 97316511015053) (lf 97316511015053)) (node (lf 401425) (lf 113263388508236) (lf 401425) (lf 401425)) (node (lf 114912858317001) (lf 130851414065166) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452495) (lf 127556100358206) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237129) (lf 11274838056) (lf 1237129) (lf 1237129)) (node (lf 1499305) (lf 14161330214) (lf 1499305) (lf 1499305)) (node (lf 5973385289) (lf 936842191719497770) (lf 5973385289) (lf 5973385289)) (lf 9150688575524852891828))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981128999074) (lf 1134993975837704220) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535120437257) (lf 96766150443016) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 130852890460196) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3506487) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 123156577386536) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1071960074803331084) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 8560226095687728234544) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114910844559497) (lf 3457393) (lf 114910844559497) (lf 114910844559497)) (node (lf 1089971177462849698) (lf 138553498501216) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 680003) (lf 8560027921910960783380) (lf 680003) (lf 680003)) (node (lf 7047094321) (lf 8781713156148537688168) (lf 7047094321) (lf 7047094321))) (node (node (lf 86871821664394) (lf 13691543628) (lf 86871821664394) (lf 86871821664394)) (node (lf 12685050028) (lf 14966734898) (lf 12685050028) (lf 12685050028)) (node (lf 761931) (lf 11946688562) (lf 761931) (lf 761931)) (lf 17114783927)))) (node (node (node (node (lf 1597573) (lf 1007731) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 17046683715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139650796011678) (lf 16376291444) (lf 139650796011678) (lf 139650796011678)) (node (lf 2056395) (lf 6494001601647080685604) (lf 2056395) (lf 2056395))) (node (node (lf 13490004101) (lf 3522833) (lf 13490004101) (lf 13490004101)) (node (lf 128104447402149) (lf 1116991671687872540) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013001) (lf 6124958620587021942796) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 107763280150566) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3391821) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488437388) (lf 8265060173910305767468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532717199) (lf 1044923084010487822) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315693645) (lf 127555295051826) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645083369476) (lf 3506557) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058197) (lf 1098994316951322636) (lf 12685058197) (lf 12685058197)) (node (lf 9003002017000365523092) (lf 104463537258516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867093))) (node (node (node (lf 1409392645) (lf 139105067180221) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 86871082516496) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 765699906710355976) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305037) (lf 8707655926492527198244) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403045515) (lf 3490079) (lf 10403045515) (lf 10403045515)) (node (lf 15637749897) (lf 1144026463994478620) (lf 15637749897) (lf 15637749897)) (node (lf 13758980235) (lf 1062937482385784844) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 936852087995236394) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3539285) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449436175) (lf 116560447045686) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412305) (lf 1044938477173276686) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135037413930401964) (lf 1071984267280367720) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1237127) (lf 1597468) (lf 1237127) (lf 1237127)) (node (lf 12282388631) (lf 14161510560) (lf 12282388631) (lf 12282388631)) (node (lf 1777815) (lf 11007164452) (lf 1777815) (lf 1777815)) (lf 139104933028053))) (node (node (node (lf 7231862348606289805445) (lf 140204578824383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 7600959357463881646096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302181895) (lf 6494001586253917896712) (lf 5302181895) (lf 5302181895)) (node (lf 1585320401457348696) (lf 9002866882067200196644) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 80999653353768227677749252) (lf 3440943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 138549069316126) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 93467883945996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047028777) (lf 9002812845468741419056) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059465) (lf 3162467) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390276241) (lf 138552156323916) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858284177) (lf 801728704534691860) (lf 114912858284177) (lf 114912858284177)) (node (lf 139654017663182) (lf 8560226106682844512324) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1777813) (lf 12080021539) (lf 1777813) (lf 1777813)) (node (lf 16711590057) (lf 14966669354) (lf 16711590057) (lf 16711590057)) (node (lf 8120901705) (lf 11409817642) (lf 8120901705) (lf 8120901705)) (lf 8121147507))) (node (node (node (lf 40134925950983) (lf 3514795) (lf 40134925950983) (lf 40134925950983)) (node (lf 1384489) (lf 918826688060915740) (lf 1384489) (lf 1384489)) (node (lf 99135754527523827993837576) (lf 936852085713534984) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925351) (lf 6567833615037838524454) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401546) (lf 3440955) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 9371873823335123632168) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 107761535320076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 8707908134668730171440) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638247921714299016) (lf 3309941) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 29140480991253) (lf 139654889193596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 91269397528596) (lf 1728707) (lf 1728707)) (node (lf 1657385142991847472) (lf 130857722298476) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1279072873654468620) (lf 14227767331) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564735) (lf 129756533588076) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 134153036365940) (lf 1007699) (lf 1007699)) (lf 13872496543863466164312)))) (node (node (node (node (lf 1597575) (lf 16980599019) (lf 1597575) (lf 1597575)) (node (lf 10805829777) (lf 711647907975233552) (lf 10805829777) (lf 10805829777)) (node (lf 1630403) (lf 6493884492663606050824) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 7674593222366639472676) (lf 1810525) (lf 1810525))) (node (node (lf 110512261177481) (lf 3277077) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766217) (lf 13422362652) (lf 11342766217) (lf 11342766217)) (node (lf 7969930299079227113608) (lf 8781289767206029213708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 8781695105466144456742) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955783) (lf 3539277) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485355) (lf 112162266251316) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092566125297806) (lf 90169483231246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792233005) (lf 936853188714823742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925125) (lf 3408255) (lf 12147925125) (lf 12147925125)) (node (lf 16443154581) (lf 116011094360078) (lf 16443154581) (lf 16443154581)) (node (lf 729111) (lf 129752305074196) (lf 729111) (lf 729111)) (lf 66528305913909))) (node (node (node (lf 4630683653) (lf 1139548161054703804) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 7600833256674315042832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 936836692550746120) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 846774597486788644) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624500363) (lf 3227941) (lf 13624500363) (lf 13624500363)) (node (lf 876587) (lf 1135043453861691420) (lf 876587) (lf 876587)) (node (lf 1679437) (lf 6493992581253686394892) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 12617859114) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 3490135) (lf 44533509398541) (lf 44533509398541)) (node (lf 11142328850567661961254) (lf 139650191573046) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 44535388905489) (lf 8560145012202737745934) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449960527) (lf 15973449838) (lf 7449960527) (lf 7449960527))) (node (node (lf 10671546503) (lf 138551552344092) (lf 10671546503) (lf 10671546503)) (node (lf 16577454263) (lf 950356289404665892) (lf 16577454263) (lf 16577454263)) (node (lf 1827015) (lf 1044926383753330726) (lf 1827015) (lf 1827015)) (lf 136905641074869))) (node (node (node (lf 2617368583) (lf 1148555359906676926) (lf 2617368583) (lf 2617368583)) (node (lf 3691323431) (lf 8265069165716397735952) (lf 3691323431) (lf 3691323431)) (node (lf 13490512007) (lf 8560036922513145774088) (lf 13490512007) (lf 13490512007)) (node (lf 123709622460577) (lf 8560226089090658467876) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017453136196747268) (lf 3162419) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 98967321215016) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 8707655913298387664908) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915945) (lf 1044938479454978096) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520417976457) (lf 3342697) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879645328) (lf 136353267253326) (lf 11879645328) (lf 11879645328)) (node (lf 123709085556881) (lf 1062937482922655764) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449976913) (lf 130855037943876) (lf 7449976913) (lf 7449976913))) (node (node (lf 1777801) (lf 12214255651) (lf 1777801) (lf 1777801)) (node (lf 4228276267) (lf 950373882396278832) (lf 4228276267) (lf 4228276267)) (node (lf 1777877) (lf 1044931881311469616) (lf 1777877) (lf 1777877)) (lf 8523800631))) (node (node (node (lf 9740205152082650513412) (lf 3293449) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 810742494416699420) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 8560145008904202862600) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 8707655927592038826022) (lf 1990891) (lf 1990891))) (node (node (lf 1140973579) (lf 3547567) (lf 1140973579) (lf 1140973579)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 61028331806735) (lf 8781695091172493295628) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 129754184122416) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 8265069198701746569292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 64327135043605) (lf 8560081965106489327636) (lf 64327135043605) (lf 64327135043605)) (lf 16846332147)) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516127) (lf 14161526846) (lf 516127) (lf 516127)) (node (lf 104576584825608356753915930) (lf 13154648132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988264484952))))) (node (node (node (node (node (lf 90117) (lf 16712114393) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 16644595832) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 14966980688) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810587) (lf 1071984265401319528) (lf 1810587) (lf 1810587))) (node (node (lf 110510650499207) (lf 3293453) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 1008900880973791260) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013061) (lf 8781695088973470040072) (lf 119311039013061) (lf 119311039013061)) (node (lf 8929278100447367282850) (lf 936852087726800934) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497675) (lf 3293509) (lf 2080497675) (lf 2080497675)) (node (lf 130303739076749) (lf 138550008840236) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 134149814779916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 1071960077353467954) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170901) (lf 14966390792) (lf 12148170901) (lf 12148170901)) (node (lf 134704738771093) (lf 7674647256766074994708) (lf 134704738771093) (lf 134704738771093)) (lf 2007157))) (node (node (node (lf 1597587) (lf 14020088513050675347548) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 900799095143366672) (lf 303139) (lf 303139)) (node (lf 42336097181701) (lf 6051171642093026263048) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241820749) (lf 6494019616045590200356) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885787659) (lf 3473693) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289445) (lf 16643981340) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 765699906978791436) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 846773498377797674) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764486) (lf 3490127) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449600049) (lf 138550545711156) (lf 7449600049) (lf 7449600049)) (node (lf 53331750412365) (lf 8707655914397899292686) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 13154877508) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 79169333723152) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 950367283447365652) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 792723705108496420) (lf 581655) (lf 581655)) (lf 139104933028083))) (node (node (node (lf 13221568645) (lf 2089087) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 113259361976336) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 6493992579054663139336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843423) (lf 882808892064038948) (lf 1843423) (lf 1843423))) (node (node (lf 15944059559941) (lf 3457321) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 100066161770526) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388872717) (lf 90169349013516) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 8781695107665167712298) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 3375457) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 401453) (lf 136352864600136) (lf 401453) (lf 401453)) (node (lf 53331750363153) (lf 8781695092272004923406) (lf 53331750363153) (lf 53331750363153)) (node (lf 909391) (lf 8781587032269226901566) (lf 909391) (lf 909391))) (node (node (lf 1237141) (lf 13087522846) (lf 1237141) (lf 1237141)) (node (lf 12282405033) (lf 950356289538883622) (lf 12282405033) (lf 12282405033)) (node (lf 9076798002143725928598) (lf 801734202898137130) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9298276040563618513108))) (node (node (node (lf 11208351879) (lf 3227907) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 927828389891653660) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 846773496096096264) (lf 1646665) (lf 1646665)) (node (lf 1013431976446263456) (lf 9003056033251550101540) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 112161460944936) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 936852085981970444) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835670185) (lf 8781505959779352690736) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559501) (lf 3375473) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031301390908245950482) (lf 138552693194836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008921229322158224) (lf 846766899831537684) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315726417) (lf 129756331606096) (lf 7315726417) (lf 7315726417))) (node (node (lf 253979) (lf 13423108168) (lf 253979) (lf 253979)) (node (lf 1414197356559417370) (lf 950367285460631602) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1777865) (lf 855781796473192498) (lf 1777865) (lf 1777865)) (lf 17114783987)))) (node (node (node (node (lf 1138821) (lf 8523849851) (lf 1138821) (lf 1138821)) (node (lf 105014032031887) (lf 16913031292) (lf 105014032031887) (lf 105014032031887)) (node (lf 17047216310) (lf 15839420524) (lf 17047216310) (lf 17047216310)) (node (lf 1728715) (lf 15839002732) (lf 1728715) (lf 1728715))) (node (node (lf 9731907717) (lf 3440913) (lf 9731907717) (lf 9731907717)) (node (lf 97318121824421) (lf 900818886352863260) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 134149546344456) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 8560145025396877279270) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301854223) (lf 3457353) (lf 5301854223) (lf 5301854223)) (node (lf 8707655931444491223180) (lf 8265042159511796252716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 792721504877281294) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501035) (lf 104465550524466) (lf 8389501035) (lf 8389501035))) (node (node (lf 46731190509573) (lf 3416479) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573477) (lf 116011094343692) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 1098981673104474132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329415253))) (node (node (node (lf 1409359877) (lf 1711436585663037532) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 1116971880478375952) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 6124985639985762959368) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 6567833613938326896676) (lf 6241755165) (lf 6241755165))) (node (node (lf 10403029131) (lf 3408159) (lf 10403029131) (lf 10403029131)) (node (lf 11879653513) (lf 954873077803057180) (lf 11879653513) (lf 11879653513)) (node (lf 99740291179273090748661770) (lf 882793497290637324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9003074085041038983332) (lf 846774597889441834) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854093) (lf 3424597) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449436199) (lf 109963377180726) (lf 7449436199) (lf 7449436199)) (node (lf 5436465225) (lf 97866064740366) (lf 5436465225) (lf 5436465225)) (node (lf 1135037413930598604) (lf 1098992670905106512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3691175943) (lf 100066497314844) (lf 3691175943) (lf 3691175943)) (node (lf 11437512784544503480342) (lf 116009483894820) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827033) (lf 1044925284241702948) (lf 1827033) (lf 1827033)) (lf 139104664576181))) (node (node (node (lf 11074183301) (lf 14093884494345342271550) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 138548129792016) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912811079) (lf 8560027915313891016712) (lf 6912811079) (lf 6912811079)) (node (lf 1843297) (lf 1098981674178215972) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888517) (lf 3457325) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131661) (lf 116558836432926) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 6494019602851450667020) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500754985) (lf 134151828045866) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 114908697059469) (lf 3490145) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288703017) (lf 116561923440716) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573325) (lf 134149948997646) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 129755123646526) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805747849) (lf 13087604776) (lf 10805747849) (lf 10805747849)) (node (lf 16711606441) (lf 14966636582) (lf 16711606441) (lf 16711606441)) (node (lf 8120901717) (lf 1044928582776586282) (lf 8120901717) (lf 8120901717)) (lf 9298262528114529304756))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 810740295393411100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 8560090965708674318344) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 134151425392676) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3522871) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 136350717116456) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 1098981672567603212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150634525732254580904) (lf 8707800048277673082928) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844690577) (lf 3482023) (lf 114910844690577) (lf 114910844690577)) (node (lf 8929043885775664726162) (lf 139653010145376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942163) (lf 90169885884436) (lf 942163) (lf 942163)) (node (lf 1657385143260479568) (lf 129757942218856) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1279038238836817932) (lf 13691805772) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16912982196) (lf 122608298721342) (lf 16912982196) (lf 16912982196)) (node (lf 1007709) (lf 104466222415934) (lf 1007709) (lf 1007709)) (lf 16577781943)))) (node (node (node (node (lf 1138823) (lf 1007723) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104910) (lf 17047249022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 16376389748) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 6567788577942053109796) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111941) (lf 3178773) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879653543) (lf 1144013269854748700) (lf 11879653543) (lf 11879653543)) (node (lf 128107132035209) (lf 6493893502061884063756) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 8560226090190170095654) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431687) (lf 3440973) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288686631) (lf 8265069181109560524844) (lf 3288686631) (lf 3288686631)) (node (lf 131405532684431) (lf 10738581518) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 129754318340146) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 3539325) (lf 12147925139) (lf 12147925139)) (node (lf 16443220149) (lf 14161117196) (lf 16443220149) (lf 16443220149)) (node (lf 729171) (lf 9002947938064399990804) (lf 729171) (lf 729171)) (lf 68727597867061))) (node (node (node (lf 2483134469) (lf 139104664527037) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 92368640737296) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 792721504474628104) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980386013) (lf 8781442902787499622436) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476787339) (lf 3522847) (lf 11476787339) (lf 11476787339)) (node (lf 8560081976655523119240) (lf 1117005965339246620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772278987) (lf 10738565132) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 1044938479052324906) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398543) (lf 3359063) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449600039) (lf 123157516910646) (lf 7449600039) (lf 7449600039)) (node (lf 5436465169) (lf 1062952875682791438) (lf 5436465169) (lf 5436465169)) (node (lf 9298226494919463764140) (lf 15570796648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1499287) (lf 116559171977244) (lf 1499287) (lf 1499287)) (node (lf 16577388723) (lf 104464342736958) (lf 16577388723) (lf 16577388723)) (node (lf 1728711) (lf 765703206855852070) (lf 1728711) (lf 1728711)) (lf 139104933028021))) (node (node (node (lf 1105927) (lf 140204310388927) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 8265042144118633463824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6912794631) (lf 6567788562548890320904) (lf 6912794631) (lf 6912794631)) (node (lf 1585320401457348688) (lf 104464611000356) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000833945388945089052676) (lf 3457327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 139648580960286) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 846773496364531724) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 97868346441776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97317584773263) (lf 3228003) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879678120) (lf 139651667968076) (lf 11879678120) (lf 11879678120)) (node (lf 123709085573265) (lf 103364831641620) (lf 123709085573265) (lf 123709085573265)) (node (lf 139654017630414) (lf 114362363281476) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1319049) (lf 12080930868) (lf 1319049) (lf 1319049)) (node (lf 2039989) (lf 116011094638640) (lf 2039989) (lf 2039989)) (node (lf 15101272277) (lf 103365905481776) (lf 15101272277) (lf 15101272277)) (lf 8523817079))) (node (node (node (lf 40134926016521) (lf 3178761) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 954855485616750620) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 1044938476770623496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 846773498109362214) (lf 1990887) (lf 1990887))) (node (node (lf 918828891447050372) (lf 3506491) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511141) (lf 98967589650476) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 8707800028486463782924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 8781695110963702595632) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 7600977402648716738632) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 93468420816916) (lf 1990867) (lf 1990867)) (node (lf 1657384043480219696) (lf 134156257230956) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10478164980977407000588) (lf 14228414548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516151) (lf 134154580099188) (lf 516151) (lf 516151)) (node (lf 1007691) (lf 1540256) (lf 1007691) (lf 1007691)) (lf 1693419988264583272)))) (node (node (node (node (lf 1204363) (lf 17114816755) (lf 1204363) (lf 1204363)) (node (lf 15100813471) (lf 756683904920027152) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 846753704886501384) (lf 1663171) (lf 1663171)) (node (lf 6510321749) (lf 8560036937906308562980) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490266249) (lf 3293461) (lf 13490266249) (lf 13490266249)) (node (lf 15637749927) (lf 13690830876) (lf 15637749927) (lf 15637749927)) (node (lf 8560226109437932765320) (lf 78074720927756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 9003056034351061729318) (lf 15638241477) (lf 15638241477))) (node (node (lf 711647915559436422) (lf 3359055) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259879) (lf 113261777895476) (lf 4228259879) (lf 4228259879)) (node (lf 8781650092566125265038) (lf 846767998940528654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824868412175078228012) (lf 12752224318) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295408773) (lf 3441023) (lf 14295408773) (lf 14295408773)) (node (lf 103915996881045) (lf 1044951121556996110) (lf 103915996881045) (lf 103915996881045)) (node (lf 680007) (lf 130851816718356) (lf 680007) (lf 680007)) (lf 68727329300565))) (node (node (node (lf 4630814725) (lf 1139548161054572732) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 98965710602256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 1044923083607834632) (lf 125908377182341) (lf 125908377182341)) (node (lf 794719) (lf 7010564478907416199204) (lf 794719) (lf 794719))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204227498123) (lf 1144050653250650140) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551710789) (lf 846766899294666764) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 104465013653546) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398537) (lf 3359067) (lf 44533509398537) (lf 44533509398537)) (node (lf 11142328850567661961230) (lf 112163608428616) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 6510223437) (lf 8781532962685419290638) (lf 6510223437) (lf 6510223437)) (node (lf 7449927759) (lf 16376103028) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282224791) (lf 139651063988252) (lf 12282224791) (lf 12282224791)) (node (lf 12282290327) (lf 116011094540324) (lf 12282290327) (lf 12282290327)) (node (lf 1826967) (lf 1062940782262845478) (lf 1826967) (lf 1826967)) (lf 139104664461525))) (node (node (node (lf 9597689991) (lf 1148553160883421374) (lf 9597689991) (lf 9597689991)) (node (lf 3691307015) (lf 756691601501437980) (lf 3691307015) (lf 3691307015)) (node (lf 15503843527) (lf 8781397851398063046664) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976714764496) (lf 8781587017975575740452) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017453136398098436) (lf 3277107) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 7527082322370501181480) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 8781442889593360089100) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608430249) (lf 1062952877964492848) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316510998665) (lf 3244397) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318323159184) (lf 138552290541646) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085524113) (lf 1098966279941685268) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449976881) (lf 8707908152260916215888) (lf 7449976881) (lf 7449976881))) (node (node (lf 972865490509791368) (lf 12215148598) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1414164371210584090) (lf 1044951123838697520) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101272265) (lf 1062946279820984368) (lf 15101272265) (lf 15101272265)) (lf 16712130803))) (node (node (node (lf 9740205152083120300038) (lf 3326217) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727649128487) (lf 11543085084) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 8781505937789120135176) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 96768163708966) (lf 1925315) (lf 1925315))) (node (node (lf 1140973575) (lf 3178821) (lf 1140973575) (lf 1140973575)) (node (lf 130304812916909) (lf 113261241024556) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 127552744914956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 130853695766576) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 14966587475) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400632900) (lf 9002803822876323872788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662515)) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1040447) (lf 14966833214) (lf 1040447) (lf 1040447)) (node (lf 1827037) (lf 1044949473497514064) (lf 1827037) (lf 1827037)) (lf 1693419988130267224))))) (node (node (node (node (node (lf 90119) (lf 16712016089) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 16912449571) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 15570985064) (lf 8523341855) (lf 8523341855)) (node (lf 1827019) (lf 15570567272) (lf 1827019) (lf 1827019))) (node (node (lf 11342520455) (lf 3326221) (lf 11342520455) (lf 11342520455)) (node (lf 57727649128457) (lf 1116987273641295900) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 127552476479496) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 1044938478783889446) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789794827) (lf 3342661) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884109) (lf 139649520484396) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967755) (lf 846758103335731214) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 1098981675117740082) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 16443154611) (lf 950340894631034892) (lf 16443154611) (lf 16443154611)) (node (lf 134705007206549) (lf 97866467393556) (lf 134705007206549) (lf 134705007206549)) (lf 68727597867123))) (node (node (node (lf 7158066364012550996100) (lf 1711436586065756268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 918813493921284112) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 6493893499862860808200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369941) (lf 846770199440212004) (lf 8389369941) (lf 8389369941))) (node (node (lf 2885804043) (lf 3490077) (lf 2885804043) (lf 2885804043)) (node (lf 11342749833) (lf 16912449564) (lf 11342749833) (lf 11342749833)) (node (lf 5302231115) (lf 792721504743063564) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 7010555475006696325162) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394254614662) (lf 3539279) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449485327) (lf 139650057355316) (lf 7449485327) (lf 7449485327)) (node (lf 5436465229) (lf 8781442890692871716878) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 1044949475376562256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563219) (lf 107212047613968) (lf 2080563219) (lf 2080563219)) (node (lf 11437260579116744491030) (lf 1062965520469164052) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974871) (lf 801730904363253796) (lf 974871) (lf 974871)) (lf 136905641320661))) (node (node (node (lf 10000375941) (lf 14093884496544902529118) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 116557896908816) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 846766899026231304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827023) (lf 936852087592583204) (lf 1827023) (lf 1827023))) (node (node (lf 24740957921293) (lf 3522857) (lf 24740957921293) (lf 24740957921293)) (node (lf 128654337392778) (lf 109961766567966) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928820162573) (lf 6494001588452941152268) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 127554758180906) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3408225) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 138551887888456) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 127552879132686) (lf 5436416017) (lf 5436416017)) (node (lf 8523735119) (lf 114361960628286) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805764233) (lf 11274616867) (lf 10805764233) (lf 10805764233)) (node (lf 1499317) (lf 855775194236043302) (lf 1499317) (lf 1499317)) (node (lf 1777753) (lf 103365502828586) (lf 1777753) (lf 1777753)) (lf 9298276040563618513076))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 127005875298439) (lf 954849988058529820) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453701) (lf 8560081958509419560968) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 127554355527716) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3408183) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577771) (lf 113260972589096) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 1044938477039058956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020816129425608) (lf 104465416306736) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97317584773257) (lf 3408241) (lf 97317584773257) (lf 97317584773257)) (node (lf 133602945179827) (lf 139652204838996) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229187940496) (lf 7010501419716539875348) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315726385) (lf 130855843250256) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671579283) (lf 13422362691) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532353863706) (lf 1062965522482430002) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 2040025) (lf 1062947379332612146) (lf 2040025) (lf 2040025)) (lf 16577880247)))) (node (node (node (node (lf 1204357) (lf 1024123) (lf 1204357) (lf 1204357)) (node (lf 105014031999119) (lf 17046683683) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796011678) (lf 15839518828) (lf 139650796011678) (lf 139650796011678)) (node (lf 2056403) (lf 15973220462) (lf 2056403) (lf 2056403))) (node (node (lf 92918464454789) (lf 3457297) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766245) (lf 918833285130780700) (lf 11342766245) (lf 11342766245)) (node (lf 128106595131529) (lf 720654015100207116) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 8781505954281794551846) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 3244363) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 9150485875051465343020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532717255) (lf 103364831592462) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742797) (lf 9002947954557074407474) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 122608164110348) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 12617678868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 64329148440629))) (node (node (node (lf 2483101701) (lf 139105067245805) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 1134986279256293392) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 81372987424776) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 846773497975144484) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476770955) (lf 3440927) (lf 11476770955) (lf 11476770955)) (node (lf 15637815465) (lf 927853678659469340) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 936836692819181580) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 97867943788586) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3473749) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228210703) (lf 112162400469046) (lf 4228210703) (lf 4228210703)) (node (lf 44535523123217) (lf 882808890587643918) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413930598572) (lf 13960183888) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1237139) (lf 107214597963804) (lf 1237139) (lf 1237139)) (node (lf 12819292339) (lf 116010289201200) (lf 12819292339) (lf 12819292339)) (node (lf 1777863) (lf 1071946882005975076) (lf 1777863) (lf 1777863)) (lf 134706483601589))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 139647641436176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528711) (lf 8781388844198808289288) (lf 4899528711) (lf 4899528711)) (node (lf 12986944728738600517712) (lf 12617809956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 3506477) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926672416811) (lf 123155906297886) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 846770197829599244) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121032777) (lf 846774598292095024) (lf 8121032777) (lf 8121032777))) (node (node (lf 88520417992841) (lf 3514795) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288702993) (lf 123158993305676) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 738678309751390228) (lf 114912858316945) (lf 114912858316945)) (node (lf 139654017663206) (lf 130854635290686) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1319061) (lf 11544059948) (lf 1319061) (lf 1319061)) (node (lf 2039991) (lf 122608164356138) (lf 2039991) (lf 2039991)) (node (lf 6510288969) (lf 1062942981286101034) (lf 6510288969) (lf 6510288969)) (lf 9298276040562678857908))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 11274616860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 97865662087176) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 8560054953404329705510) (lf 1876163) (lf 1876163))) (node (node (lf 918813498284261508) (lf 3359035) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 138549740404776) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 12617613324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129196200) (lf 8781587024572645507120) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 6493974569610265067656) (lf 3506545) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1089970077883973778) (lf 138555109113976) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 679955) (lf 6494001592850987663380) (lf 679955) (lf 679955)) (node (lf 13577299093589848621104) (lf 130857453863016) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10478164980977407000588) (lf 13825761358) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16912982188) (lf 116011631607876) (lf 16912982188) (lf 16912982188)) (node (lf 761883) (lf 127555966599272) (lf 761883) (lf 761883)) (lf 9372063017957968363702)))) (node (node (node (node (lf 1204359) (lf 17114833147) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 1008922877850550356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 614467) (lf 5239505895649074839560) (lf 614467) (lf 614467)) (node (lf 2056347) (lf 846768000416923684) (lf 2056347) (lf 2056347))) (node (node (lf 11342585993) (lf 3195157) (lf 11342585993) (lf 11342585993)) (node (lf 97318121824393) (lf 12214255644) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 846754804666581004) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 8781587019075087368230) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124972175) (lf 3457357) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259883) (lf 100067638165556) (lf 4228259883) (lf 4228259883)) (node (lf 8781650092566125297862) (lf 846766899428884494) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 130853829984306) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 12148056213) (lf 14966423564) (lf 12148056213) (lf 12148056213)) (node (lf 729159) (lf 114359142055956) (lf 729159) (lf 729159)) (lf 66528306045013))) (node (node (node (lf 4630618117) (lf 139104664395965) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 9150341744470226436112) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 103364831543304) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832804045) (lf 9002803831672416895012) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3178789) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 1144027563506122780) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 6125057699778824273932) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 1062952877561839658) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 3408215) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449403407) (lf 136351656640566) (lf 7449403407) (lf 7449403407)) (node (lf 53331750395977) (lf 1071960074937548814) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413527748780) (lf 1071986466303623276) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671546515) (lf 116561319460892) (lf 10671546515) (lf 10671546515)) (node (lf 12819292327) (lf 1310803) (lf 12819292327) (lf 12819292327)) (node (lf 2023635) (lf 792724804620124198) (lf 2023635) (lf 2023635)) (lf 136905641205973))) (node (node (node (lf 1006706695) (lf 1148555360443678942) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 7600977371862391160848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 846767998537875464) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457315920) (lf 8781532974780047196196) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3506479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 94569274638376) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 7674638245168773726220) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751456828358694338600) (lf 882808892869345328) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114909770817679) (lf 3260771) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318323159184) (lf 116562057658446) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085556937) (lf 855771900063236116) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983758) (lf 127556503011396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14563942537) (lf 12080144436) (lf 14563942537) (lf 14563942537)) (node (lf 2039977) (lf 122608164405296) (lf 2039977) (lf 2039977)) (node (lf 14564368585) (lf 855780696961564720) (lf 14564368585) (lf 14564368585)) (lf 8121147495))) (node (node (node (lf 9740061023700435124228) (lf 3211529) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 1116985074618007580) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 1071960074534895624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892547) (lf 7674638259462424887334) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401540) (lf 3522875) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8781587004781436207116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 127555160834096) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 8265060189303468556360) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 6567833605142233874452) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 134156391448686) (lf 7852679219) (lf 7852679219))) (node (node (lf 1279072873654419468) (lf 14227767363) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228309023) (lf 1728700) (lf 4228309023) (lf 4228309023)) (node (lf 614427) (lf 12751994942) (lf 614427) (lf 614427)) (lf 1693419988264583256)))) (node (node (node (node (lf 1335435) (lf 17114816747) (lf 1335435) (lf 1335435)) (node (lf 123705863954577) (lf 774698303697944592) (lf 123705863954577) (lf 123705863954577)) (node (lf 1613893) (lf 7231754255613330292744) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 8781397866791225835556) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454313395251101828) (lf 3375389) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 13825064988) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 81373255860236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 127554489745446) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600770206283894702214) (lf 3408207) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288653839) (lf 116560312827956) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092016033906830) (lf 846770197963816974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639757) (lf 936856487249707076) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295670933) (lf 3473791) (lf 14295670933) (lf 14295670933)) (node (lf 134702859460773) (lf 14161133582) (lf 134702859460773) (lf 134702859460773)) (node (lf 679959) (lf 134150351650836) (lf 679959) (lf 679959)) (lf 68727329169461))) (node (node (node (lf 9463472261) (lf 1139548160517701820) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 100065222246416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 1062937482117349384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778319) (lf 7674647265562168016932) (lf 778319) (lf 778319))) (node (node (lf 1155085) (lf 3309861) (lf 1155085) (lf 1155085)) (node (lf 94569476931722) (lf 92369580261406) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336231399437) (lf 7231862344203410636812) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 107763548586026) (lf 16040911047) (lf 16040911047))) (node (node (lf 82209907429028706310520840) (lf 3391835) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11142328850567661928462) (lf 113263120072776) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 53331750395921) (lf 107761669537806) (lf 53331750395921) (lf 53331750395921)) (node (lf 909415) (lf 8781532989073698357310) (lf 909415) (lf 909415))) (node (node (lf 12282159239) (lf 10603487262) (lf 12282159239) (lf 12282159239)) (node (lf 16577388711) (lf 122608164306980) (lf 16577388711) (lf 16577388711)) (node (lf 2023623) (lf 1071947981517602854) (lf 2023623) (lf 2023623)) (lf 139104664461493))) (node (node (node (lf 11208302727) (lf 9408965512754617893054) (lf 11208302727) (lf 11208302727)) (node (lf 6912663591) (lf 10603446300) (lf 6912663591) (lf 6912663591)) (node (lf 13893165191) (lf 91268592222216) (lf 13893165191) (lf 13893165191)) (node (lf 8302034753247350751392) (lf 9002947946860493013028) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 95117487743115) (lf 3309875) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532859376786292748) (lf 7822230227550390878248) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323589) (lf 96766418878476) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 1071960077219250224) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114908697043081) (lf 3309933) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 139651802185806) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 10738630676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449944145) (lf 8781695128555888640080) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269787) (lf 12214362166) (lf 1269787) (lf 1269787)) (node (lf 1414197357364789290) (lf 14161412144) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 16711950553) (lf 1071953479075741744) (lf 16711950553) (lf 16711950553)) (lf 17114800375))) (node (node (node (lf 9740205152083120300036) (lf 3178765) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 57727112241161) (lf 900814488306286620) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 104462731952136) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 846774597621006374) (lf 1925283) (lf 1925283))) (node (node (lf 2080514063) (lf 3195205) (lf 2080514063) (lf 2080514063)) (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 8781713105571002810380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 134152230699056) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 950356287525617672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762089264516544363790356) (lf 96766955749396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 10551960982613777399822) (lf 16643981347) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 1098994320709419076) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 1062963872007028816) (lf 1810643) (lf 1810643)) (lf 16712130805))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1121531563521933528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 16912769148) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551833759) (lf 15571083368) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056415) (lf 1071986464424575084) (lf 2056415) (lf 2056415))) (node (node (lf 13490004103) (lf 3375377) (lf 13490004103) (lf 13490004103)) (node (lf 10920940892388331929608) (lf 1144008871808172060) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912455598217) (lf 129751499767816) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 1071960076548161574) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497671) (lf 3408201) (lf 2080497671) (lf 2080497671)) (node (lf 6936768500368374268044) (lf 7527172396562072010796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 81373390077966) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 12617924658) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460787) (lf 87970326142988) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704470204565) (lf 936852086518841364) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159701))) (node (node (node (lf 1089541) (lf 1711436586065756252) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 927820693310242832) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 8781289765007005958152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820701) (lf 8707628904894762926116) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033517067) (lf 3522845) (lf 5033517067) (lf 5033517067)) (node (lf 15637749925) (lf 17046683676) (lf 15637749925) (lf 15637749925)) (node (lf 5167996939) (lf 103364831576076) (lf 5167996939) (lf 5167996939)) (node (lf 16443547813) (lf 8707655929791062081578) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (node (lf 4228210727) (lf 7527172400960118521908) (lf 4228210727) (lf 4228210727)) (node (lf 44535523155985) (lf 96766553096206) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307497500845) (lf 1062963873886077008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691175955) (lf 10939924496) (lf 3691175955) (lf 3691175955)) (node (lf 11437512784544503578662) (lf 14161182740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038938879508502) (lf 103365100175396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641320629))) (node (node (node (lf 11074117765) (lf 14093884496544902398014) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 123154966773776) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7010501413119470108680) (lf 1630279) (lf 1630279)) (node (lf 2089183) (lf 1044938478649671716) (lf 2089183) (lf 2089183))) (node (node (lf 42333143965709) (lf 3375405) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 846767998806310924) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 129753781469226) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992845) (lf 3440993) (lf 88520417992845) (lf 88520417992845)) (node (lf 401449) (lf 139651399532616) (lf 401449) (lf 401449)) (node (lf 6510223377) (lf 129751902421006) (lf 6510223377) (lf 6510223377)) (node (lf 140203773485263) (lf 8781695118660283990078) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1319063) (lf 11275624488) (lf 1319063) (lf 1319063)) (node (lf 16711606453) (lf 11140751398) (lf 16711606453) (lf 16711606453)) (node (lf 6510288981) (lf 882798996190953514) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618382004))) (node (node (node (lf 11208417415) (lf 3260675) (lf 11208417415) (lf 11208417415)) (node (lf 819747502366670982) (lf 1116979577059786780) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729796874309) (lf 8781442887394336833544) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 129753378816036) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 116559507521576) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629957) (lf 1062952875548573708) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020816129425576) (lf 107763951239216) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114909770817673) (lf 3441009) (lf 114909770817673) (lf 114909770817673)) (node (lf 819754100241744018) (lf 136354475212896) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 696403) (lf 7674584206371291693076) (lf 696403) (lf 696403)) (node (lf 7315529777) (lf 134154378182736) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671579275) (lf 13423370312) (lf 10671579275) (lf 10671579275)) (node (lf 139100905971885) (lf 14161428530) (lf 139100905971885) (lf 139100905971885)) (node (lf 761939) (lf 1098976176351641650) (lf 761939) (lf 761939)) (lf 17114783975)))) (node (node (node (node (lf 1335429) (lf 1040507) (lf 1335429) (lf 1335429)) (node (lf 8191075032088930599054) (lf 17046986878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17047216286) (lf 15973736558) (lf 17047216286) (lf 17047216286)) (node (lf 1728667) (lf 16375873652) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499205) (lf 3490065) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 1008905279020367900) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668971721) (lf 6051171644292049518604) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 104464745218086) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431691) (lf 3375437) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709974640019669132) (lf 7600977387255553949740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 936836692953399310) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 114361155321906) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182981046450943836164) (lf 3473789) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058213) (lf 1071933684510777356) (lf 12685058213) (lf 12685058213)) (node (lf 9002984002601856041108) (lf 9002866873271107174420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867109))) (node (node (node (lf 4630585349) (lf 139105067245757) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 1143993478645252112) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 738678308946083848) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305045) (lf 8560081973902582349860) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 3473695) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289417) (lf 1117004865827602460) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 1044923083876270092) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 882808892466692138) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3490133) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449600043) (lf 113261912113206) (lf 7449600043) (lf 7449600043)) (node (lf 6510223439) (lf 936852086116188174) (lf 6510223439) (lf 6510223439)) (node (lf 1067481769849749676) (lf 1062977068025610344) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302679) (lf 1335324) (lf 1302679) (lf 1302679)) (node (lf 12282388647) (lf 116010423418930) (lf 12282388647) (lf 12282388647)) (node (lf 2023641) (lf 1098968479770247204) (lf 2023641) (lf 2023641)) (lf 139104933028069))) (node (node (node (lf 13221798021) (lf 140204578889967) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 7527172381168909221904) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912860231) (lf 90169080578056) (lf 6912860231) (lf 6912860231)) (node (lf 12986944728738600517712) (lf 8560145024297365651492) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 3359023) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 136350046027806) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 8707628891700623392780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121032745) (lf 8560090987698906873904) (lf 8121032745) (lf 8121032745))) (node (node (lf 97316511015049) (lf 3539297) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288670225) (lf 136353133035596) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573321) (lf 765699907515662356) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407344877774) (lf 134153170223166) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1220745) (lf 13087637548) (lf 1220745) (lf 1220745)) (node (lf 1482921) (lf 14161362986) (lf 1482921) (lf 1482921)) (node (lf 8120967257) (lf 1098971778305130538) (lf 8120967257) (lf 8120967257)) (lf 2023543))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035927981061849222) (lf 900812289282998300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 882808890184990728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876131) (lf 93469628776486) (lf 1876131) (lf 1876131))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884139) (lf 139649252048936) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707800064226900869260) (lf 104463000387596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117020815994978472) (lf 114361021104176) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7674566190327676371080) (lf 3277173) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 8560036929110215540756) (lf 1745107) (lf 1745107)) (node (lf 1657385143260282928) (lf 134155988795496) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1279072873654468628) (lf 13826023502) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138551150149804) (lf 116012436914256) (lf 138551150149804) (lf 138551150149804)) (node (lf 680011) (lf 129754989854828) (lf 680011) (lf 680011)) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 16980599027) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 720652915320127496) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 7010510435711887654948) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490069641) (lf 3227925) (lf 13490069641) (lf 13490069641)) (node (lf 128104984289447) (lf 1144014369366392860) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 7674485122781442850828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 114360350015526) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955787) (lf 3490125) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288686607) (lf 109963242962996) (lf 3288686607) (lf 3288686607)) (node (lf 8191291231262545068174) (lf 8781388847497343172622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 134152364916786) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154597) (lf 122606285078542) (lf 16443154597) (lf 16443154597)) (node (lf 974937) (lf 127553281785876) (lf 974937) (lf 974937)) (lf 66528306044981))) (node (node (node (lf 2483200005) (lf 1139548161054703836) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 94567664025616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 855771899257929736) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 96768029491236) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476885643) (lf 3195173) (lf 11476885643) (lf 11476885643)) (node (lf 368683) (lf 1008922871206674460) (lf 368683) (lf 368683)) (node (lf 8634004080183119200394) (lf 6272631652368769122316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 1071960076816597034) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3424599) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449600015) (lf 138550679928886) (lf 7449600015) (lf 7449600015)) (node (lf 5436448841) (lf 12617629710) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 15839232108) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 123158389325852) (lf 12282159251) (lf 12282159251)) (node (lf 12819292311) (lf 1826976) (lf 12819292311) (lf 12819292311)) (node (lf 1728663) (lf 103365234393126) (lf 1728663) (lf 1728663)) (lf 136905641205941))) (node (node (node (lf 2617319431) (lf 1148555360443547838) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 8265060158517142978576) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7010510420318724866056) (lf 15503794375) (lf 15503794375)) (node (lf 123709890896033) (lf 107763145932836) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000834017453136398098442) (lf 3522863) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 9150359772062875484200) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 8560081960708442816524) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 936852088397889584) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844559503) (lf 3309923) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879678096) (lf 123159127523406) (lf 11879678096) (lf 11879678096)) (node (lf 114912724066449) (lf 1044923084413141012) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449976937) (lf 129755526299716) (lf 7449976937) (lf 7449976937))) (node (node (lf 1777825) (lf 13087703092) (lf 1777825) (lf 1777825)) (node (lf 136351657132200) (lf 950363986791481392) (lf 136351657132200) (lf 136351657132200)) (node (lf 16711885013) (lf 936845490254381104) (lf 16711885013) (lf 16711885013)) (lf 8121147447))) (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 1134999473395925020) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 12617580552) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892515) (lf 8560081975002093977638) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 114358605185036) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 8781713125362212110384) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 8265069196502723313736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 846773496901402644) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1827004) (lf 8523341879) (lf 8523341879)) (node (lf 1007643) (lf 1062957274937262148) (lf 1007643) (lf 1007643)) (lf 13872496543863466164312)))) (node (node (node (node (lf 1597579) (lf 1144052860663513322) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 819734300642738192) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 76974940848136) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389402717) (lf 9002758795676143108132) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 3391773) (lf 1138699) (lf 1138699)) (node (lf 11879653541) (lf 14227767324) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769480) (lf 738678309214519308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 129753513033766) (lf 16443613413) (lf 16443613413))) (node (node (lf 927820697673220230) (lf 3440975) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449485351) (lf 123157382692916) (lf 7449485351) (lf 7449485351)) (node (lf 1712209) (lf 93468018163726) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1044942878306795588) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 116009215361044) (lf 134702859460757) (lf 134702859460757)) (node (lf 778263) (lf 747687708834709540) (lf 778263) (lf 778263)) (lf 112434676543674628493180980))) (node (node (node (lf 10000343173) (lf 9335178535360133824700) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 109960827043856) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 10738532360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1040479) (lf 8560090981101837107236) (lf 1040479) (lf 1040479))) (node (node (lf 15944059559947) (lf 3326245) (lf 15944059559947) (lf 15944059559947)) (node (lf 128654404575394) (lf 94568603549726) (lf 128654404575394) (lf 128654404575394)) (node (lf 59928551710733) (lf 8707601870102859120652) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 8781587021274110623786) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3490139) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 8781587005880947834894) (lf 5436448785) (lf 5436448785)) (node (lf 8523735119) (lf 107764890763326) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805764245) (lf 10940039198) (lf 10805764245) (lf 10805764245)) (node (lf 105015642742935) (lf 14161313828) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 11141382182) (lf 1630359) (lf 1630359)) (lf 139104664330421))) (node (node (node (lf 13355786375) (lf 3162371) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 900806791724777500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 846770197561163784) (lf 15503777927) (lf 15503777927)) (node (lf 1013431976714764448) (lf 114360215797796) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 112709673787531) (lf 3391797) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292645) (lf 100066832859176) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 97865930522636) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 1098981674983522352) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97317584773261) (lf 3342701) (lf 97317584773261) (lf 97317584773261)) (node (lf 3691405331) (lf 123159530176596) (lf 3691405331) (lf 3691405331)) (node (lf 941365585509941392) (lf 6125057704176870785044) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449944113) (lf 127557308317776) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080612379) (lf 13087719478) (lf 2080612379) (lf 2080612379)) (node (lf 1414197357364789274) (lf 14966718512) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1843417) (lf 11812470832) (lf 1843417) (lf 1843417)) (lf 16712130791))) (node (node (node (lf 9731907719) (lf 3195149) (lf 9731907719) (lf 9731907719)) (node (lf 26940786647049) (lf 918828887084204060) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 8560226073697495678984) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 8560090982201348735014) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3227973) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 129751768203276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 855787295239290930) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 12685058227) (lf 116011094310920) (lf 12685058227) (lf 12685058227)) (node (lf 102762974726248130400632852) (lf 846774596413046804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315699)) (node (node (lf 10551960982613777367054) (lf 16644333688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 14161576004) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 13959954512) (lf 1810635) (lf 1810635)) (lf 16712130793))))))
set_option maxRecDepth 524288 in
private def p44447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17342a1864ea1fb18dc2c650fb8e821dc281ec56f207922ce47c88b2a1f318c42ac865ca1ef19a437450f58802211a879c615107543c64bd88e6a1df1f7c3ed8682a1db3e5c85550eb9316262441450b5a16a22a2874c50b0e9d439e40e881b0d0543962b9881b0f013fc62b78ff0a1c7045428b50e18ade18d42c650df8ade163286ec42b0b11436e2a684ad09d9436634b872ca1af128c27950d5817a07c2869c56f0b1143464a6894aa0ab1bd482a50cf82fa0d9a866c1e103dd432e1e983e8a19318cc41d50c78d66431634b86e8a187190407e81fea1831cdc3b850bf839a363285ec35d1e0d1ede1e384088f4f1e9c3db8682a17719041fc81faa10b159c84248b19ef60d744588f95129a23ca85cc9451316262485bc80d104d422631f9088a16b265c4a150b383760842844c6511286265c4548995211142a632190a8a163079c086820e91d723e447550af928642b64cb8994a123063484850ab8c7e1f642018846a153175c317865ea14f1d0442450a583c6203432081a906ba0fd41ef88ef131622ac0fd50a387e63c2a843c643210d428622a849ea13f3eac413509d9316262284dc98d125615fa84cc9451ef9425e49489079316241a84ac35d07bd24ae4bd892aa123189c2b39090a1270fb43d983e8a123171c2bf8fbb1ef9423e31f880b20da211c846c9892117262c4cc508983f6169442350878bba41d2842c57f125625ec45081eea1071acc42a5081904e19447d5cfab131141fe2b787b51f7e1a0a83ec7a30f5e1a0a83dc94d116141e67d681eea0ef262c44f50758c66197a839c7f520e3252c4a6897ea0df191c3ee8856a0db202c413506b83de41a6454899711391cd63218734a0cf079c1084239807608e2832c6350856162a7d0c4b51f41418e0568fe0a0c31b0c36085c2a0bf1c043a6503b8fd2215a811c22d0d86408a810c22d20420ef42e186c320754086116826907ae1f7c810505d8cf219f40c0836ca0b702b407550598d4a161c3e650578d2e1b9a82ac6970e5d414e0a480ea85871bec05682f10585407635c901ca0a31afc3a6504f816e185a07ac69f107503c6078800b01e941362f085c289eb1afc38084f504dd412e37d82bea0931a5c35c82970dcd0e36118838ca08f1a943e250458dea0c3a821c6b9052e400a820c0610b8540fe359874c871b05f41c68fe2917722644b088baa07b18bc2c6503b80d209aa81cc0b3058140de20984c70851240e4a08902916b230445a503588ae127a819c6f30e3540c635a8682a05f0b8c161502d88b20092815c0a301b140a62098579084d409e050812b01a140962ea85c2a04701a413650218d86170a7e0c04d1f81407e37a872ca03b018c137487f930a21fa80dc639107540664cb8974a02f19e43a6485f90be001a430c861000d4056351872ca027083408d50118e06185a807c97312b5403620986910af210a244bc89712e622024b8c4e709ae185a46cc98311b121b630884f0908321b44b84839907218044204445882e1112805c0690b85402635986e8a00f1acc373496f920225844b750058456011c17f824ca007018c135495f84ce09a400986710589254e115895290df21bc4af48c193062302800c22b009e1aa41294fff8832019428986bd08c13ff63958ffb8dee1be430b4ff98dea1d327fbc22b0d4e1dec12a800d06d53fb6145822b1fee094433386691fd93fde004800b04d619c416048db8df60b02434c86911b53fd620b804f0d5211027f9c417009e1aa42214ff18bae163a44dc19110db21b444d4fef8df61cba7f6c26b09eb004c16044ef89ea17fc277495d8e3603644ae88839282220a7f5c8811fd325cc47f4fe78456013c3548250917325cc45c4fe58e0a02e41614fe38ef60db24a9c6a70ef60db4006825490cb21944a986649fc31c0416047358c5e174c32e47318e6219a439a4fdf910e3f764cb88a89fb71a8441b41238b4e22b44bd8936824304840098122961b1dec1c587c894a329442a28537161929467ed8b0d0a4a29427edc53f0a662dca586ca550a56293a56bcad70da22c327ecc0b90c2d3f5e05986fb05893f564be890b92d6242a377c6430bb6156c32e46ed8dde199c3764fd38c8615bc2e985c2989709ec1398c4a9fa3190c2ee865e9f9f190c2a584ad0a2d146e322851a9f9b122423c85c29f971c043a74fc990a61d427e3c70305813f167df874a9f873e3c10b84a183ce009224dc4a10b5a126a7e0c4170b0e1a942224fbf8dfe1bf430b4fbd8966185c37e851c9f7725147dcc98b12513ede0f380ba9f6b189c2be8fb383da3ec6495897b11413ebe31081ed0c9e3eb644f8fab931625127d4c4a5099521c643889229f4f176c321854f1f4217fc32d459f8b4a167c4234fa58c8a115425685490a2d3e8e321854f0a37115428d4fa188aa190c2a785169f3f190c2aa86310cb51d4e38082c48ea31d4c33887509f3b1fa42074f9b8c82078c40781fd1f33211c7cbc8b1129a267a7cac1e107bd3e4e38286169f2302dc1614f8f836a079410b4f8d8d321b927c5c71d0e461a0a7c4c71f0e4a1a0a7c3c35d07513e162de85af1f07026c24e4f818eba1d647974f7f83b602541eb4f7d8c76171c30d86509ef706a40fd4f79815602bc30b4cbd82fa0daa624c223047130766248033005a3072624ccbd005231227bbc04501d9) (q (ReplayFast.packedGroup 6 0x17142ef85d90bc62bfc57e8af70f221b4c89287f0932b476c57f864311aa2c0c5808b050c5a2b54367899515fa18bc32f821f146e0d6c8c8834f0dda3bd24cac7d3101618fc2b385cb0f221fc44ba8977132e262c4ca8929131221142bd88230e7e1074384871315f62be48f1c4ad23c318c42a584eaa3bf262c4c48826a3bb25dc3f851db91aa2c042e78b03160a202c316915f22262bcc1e28af4a3b3201c41b86c70e121db28ebc5410ee144061159100a343061486f50fd8da61fe287bc819102e1a0a865c54d09d5429e3018615107d24264bd8908a1270f342045085929e4334453c8f9114d40760d78219012e076a588c52116213dee3fc89751d9b265c31f8995108d39d6321907499af41c43fc4bd9932e265487a4bc3928627364cb89951247203c85348d599ae07842f291d70c8e20543ee885511aa2bfc31989230f06424c3d987b10f5e20f45798afd0dea1cbc87e86271f3e42142e48af69247432c41d48d5a3ae205466b906f11aa0f3455f863b102a41bc1f885e503c22bd47bd88a9132e468246ac6210c76191c3ee88550e6e0fc42f289cd15aa06bc81d8af506a60d1c12c8e75146e151c5ec8bc315f6040419e88cf11aa265c4a689431246193c2ca85009787191c28387490b8609a45e14e7595aa0d1c1a98af5035e17944e682191cea025c0ed83d3219e0fa4579835d1d9939d656a8af504b20d1c1a989cd15ee15043688bd91cea170c35e850720461d3c87b8e769ceb183c5ed8bc3203a083a5eccbd91cea408c2e151d7960a475c66b50a787f618fc85350f5901e43d28ebc3cd07a62bd4579908b8fb245848e588efa11623ba8eac621101e46fe0f083fd211342242cc85971f31469e1f48838a2c3203c1fb910ea1fb06140c690fd15f9335e8b08abf1602078456a91a715fe190c31986cf0bbe197c32d821f0a3e28dc1a78cd715f603fc8df8af71f3e2be4315917f1112262c44f91c6a37f01cc8df4cd795aa28dc1a7835b0a9e152c3768af901e2031c66b51a7957e19040f086210b9e474c5828647102a1b3c32889431296265c4a688a912fe25b48e88af50fd2215c42a83f10e6e07f407b8347234e1dc28e9c5cf101e0ff48445161a2c2462c57f50e38c9211542a890e2a3a31f5c3fc51619602173c310863b22c22c1440a8ad520762bd43eb86cf224a1fe26dac34504b236d28e7c9451316227c0f8510d8bb2443281dc649080e40ea8e6c0bd099d472e407915d8c7e45728e4c0e5004915f62b3857ca2c3462c8b08afea24b44944bc51c7818e07c28b0cb010b9e18843e9880f0c7e45822c4c58921ba10c439751c58b4a1fe28e1c9630ee1239e456897b11ce45ba8e0c6cf1de946fe8bd8141121225ec44551bd8da23bd28ddc41f1ea946e62248472a36f246c44351b595ee46c42ef9191946e2b547cf835b15f203c41a79190a2b318ac8ac51b38ee625e44bd8966a363087c37751af8bae43f28d6c18d210946ae20f846ea35306340f751a18c4222744a18f7d15fa15bc3d891a0a34f14ec2a0852f15f22bdc7d28afaa34b0dd40f751a38f06449a435c007128221aa886c7bf22193f861178fe0a24f15bc31b9126a34318dc8a3858ca33f0d1c3b8519d8c82100c7bd519b83b606cc1eb511b8c82446a8ccc5e3012e05dc0ba80a901e601240229197893246562df81daa32741dc44451778ff21cfc8bb897c925f25344975191818e3372448c8f91121463e032811e98b7320c626827718b5246e4cb891aa31318fc3e99188a31b461c3b848db845e236a8c5c633227f190c10d913ea3131d043b8884b230f42b44b151858bee17ac0f750fd8ade43f28c1c5990b2e0eaa8c0c5670b9606343cc86270afd43762b790dca2ff031c293813ea2fb15bc832517b8da6174403984490a5a11ca8bcc04901d545de3b8896992d625a28bac639106d45ce2188588a1fb1ec487e510d8ade18dc88651718c7220f246bc8f911ad45be12c83aaa2db2674469c96b11a545ae2b7910ca2d31d5c3ae8f40a2cf1fd48a7d14f131145961fe8f998c7e3e628b1d1370fe945863288943132e26548ae419f9016457a0cbc19f032e00928afc793210145761fd8846a2b71b342395159818e07b28abc4ad0c2d455630984f2a2a7065401250738b9e3df43cc9072a22318ec30f880b222145460c686270f3242128a7c98b12ed4536452894d1321452e4068793104d3e667cc81faa2931fa4890c6472241451e0c281eea28b159c3c8857ea287190c89f51418a16048289fc5df0cbd44f6310913b830a433289cc5d921c142ce30185fb216541e631d9079222d44de7dc897680ff022c03f8024a26b1e643fa51338fa6423a840c63b0b9e187c84048e587be2394898c98b11dd44be2b3841f0af5238e4cb88e2a0334064471512d889224ce4cb89330b4d44ae3f187e70d0544a62fb90aaa24f17642c6512592f6251c3285123933a24864b58920a243205442b511f8f7e18dc41d511d83be190488e50ed8c82100c876511d8c4219444a189971152446e1ff8f7aa2331f5c7c351178b9e188432851158e261b347b551138c761f5c40783f72223211c8578650a21f0d747ca510d833a1632885c5d122131b343fc51078c7e1014853464d8b9a15043265105822a3e92881c6b90dd143d631f87d921e9440634e824ea1db202c8768f7aa1ff) (ReplayFast.packedGroup 6 0x441a81bc8bd1106036a430c86110e940be22a84969f8718bc32f403f807e010c2c54fbd80be170a7dac10f00493ebe21b90d2836f06dc0124f9b8a4a1c4c26484fb1236243a625c7a520fd16262b78588932f189c8d6498b8c923f0a4c2c5671f69260e31d8fae92f7078c8e949798b9e444a4b9c6451f7925ae1fe8f9a92c318ec87f42398d2a08e24afc62d20d9256631d911692af08b48254955845e257a4a8c22f20952536117902e92831a3481b44f5845e13d249fc279189523e610d8a5c83fb19040fe46558c7619521b1c22906c510962098424884f104c2134429882610a211ec223047913f631e84fc8aff159c2bf457b8ace15ea2c0c5670b01194e31d8652908f18fc42342018c8208020fcc64103f107fe32081fe909318fc42448458c7e2112426c63f1099140e31e85028a0318f428044fb8c7a13ea27fc63d09fd08ee111823a846f088c11b48f591f223d2462c8f91189238647c88e08bf325342fc490d929a2432447c94d111d22964a688a490c725cc431487792e621da430c98510c123f64c288fc912b261444a48b7930a22da48ac96b1229232e4b588ca911b25ac44648c392d6230a2d3c97b0b4d24f64bd8978926b262c49a49119316244246fc98b11bd23264c588c8926f265c49b48ed932e23b2467c997119d23de47b8958920b23dc4824879928221e244cc961113124ee4c1893a90bf260c42f466592aa199249dc9510cc924e64ab86648bf324fc2fc4937927617e249ac93d0bf1169e49b85a6921b24e42d34867926a169a255c90d0955001e433800690c7218c00352138fa6459640781e322c9097e112825e8c9b18ec3265211835207ee32081fa8c9f18ec327520f80360db2906c3850ef605fc1d8836aa1bb175431a90dca41706bc108484b8c7e212a8b9c63722e5420e3239082a1f3190c87c501d8bc64072833c64920cd433e11890cea0eb191c83a500d8072403281cc22f2071400e1169002a0c708bc8314fd7845e3f5a586c6a716193f8e1188fe292a70e2c4a94ff787163fda904c6bf1f953f1e1178fc68ea708bc3a9425584560952129c22b04a510f620b843c8887105c22147818ae61e027c8c22f1f21060e2ba8182849f08ac127425184560942126c22b049909b6116826c84df08b413742bd845e0af2330c6430cc1197e321865e8cbb190c32e465b8c86196a135c22d04d509a6116826884cf08b413345918ade16422c5c56f0b15163e2b7858e896f106c25b443f882e10fa220c4170881145e32285168cc7190c331446188321182162c22f05890afe11782be858308bc16045198c8a146228ac6450a291476322851c90bb191c42e48558c8e215242cc64710b10db6118836c86d708c41b5436784620d9a1b4c23106d132f61188cbc842b192410a420f8c92083a108c6490421084e324821290af191c42b485b8c8e216a8fac5db23e9481e40a906ea1cb1f8c87242c3845e0b0a821c22d20853f961178fe49fdb0b7c7f64f9f8bb63e7a7c7c6491f1d48160d681da842f192410b520388ae170a8fec53b0e263d8a8fbd1f915f6127c24e8557083a47dc57c51f988aa154424f51f78e26129426451ed895a13c28dac89f0049466620390b2a32319cc37351738ade1eec8b950838fce420a4a5c8152075163632888b10c5e252c46a8ad507a60fbc8da862f0c86175c2b7865f043e07340e98a370b1a01cc40086d118e5419632284550b8522c646a8b0312960f4c57983cd15ea2bfc31d906511622afa832c8d512960f4c1f791910ca2175c2b78df3039a086483291eca3232bdc8c881c711aa2c0c4a583d3079a2bd41f786510bae466455f81df21da2c1432391f8a333074c56a8219146e01cc63b519191aa252c1e983ef1be522c60ef880d07ea22c2858d1311155227e32490b08ca3252c44f86510bc2466410f9190a1371e7484d51999296227c32885e123ea46648f6c8d523da2b528fac6430c62155432e498993162624807c62d216d24a61a787708ca32bfc46a8b031296194457e48ffa01e23fa328d1f50b8e18b431d8651128a262c494856723ee15fa44fc94b0bca227a4e7c62d2199227e57e889f15ee17244a588d51606273c10d8abf03be0f4c57991eb8f3a47aa4e7cafd15aa23544a5889f23fa2bdc36889cea403077c87651ff9322245e4a68916a3fb47dc581509b8ace18b484d4e09925e26424e7c64315ee2bf458189cf0cbe18c457c87310e26107c7008e091bee1a6421e4907920e24428fdc69d0dd1227e57f863b15ee17244a588d5160618b432889451316227c0f081ef23eb06348fa509b904e063484d51f997ea2b541e6902115ea096474451f78f3a47d61e98af2a3db28dc1ad834f23d947ce89b87fa8fef44dc3fb51f1821a2656088802492972c0446a8ad51296178c57b86d30dda0fb4799494b91aa2b541f6894b146e0d6c1a78ee09297235458183ed16022b54367894b132a191c10f90f915f21cc43898f2f0dda46662ad8353233147be24d84990d321adc37351ed946e2c0c57c873101e21c4c0638cd89153265c454911aa3d718b48d6494b96022354581862d15aa2bfc2e786cf23d225144a5898b129a26244bf91d115ea452c1e28af2a3d318ec32851e783be446a8f2c7912249476e3eb87f4a24b2034840499596022c143e988d5160618fc3168ad5132a))) (q (ReplayFast.packedGroup 6 0x22cc0fe4a378f3a06346c549198fe22436486897e8f9b073448c8af71162087c51b8a7b234e2be4063862b25be48a428f87cd0c66086c55f81df0bbe46bc2c590df160210743c185d10d9a4c8445081f0923322c410f8a3714f6469c57c80c70c564b7c914851f0f9a18cc10d8abf03be177c2a78afb01fe129448c818503da4bc644e8fdd12364b9e97381f8923318ac2c5841d0996246445381f0a34f4b7c45892290a3e1f34886863314f6086c55f81df043e28dc2ef8f9f0a962bdc57d80ff08924bc44ba91a70f061ec458085d10d9a1fc42d292e183f222bc3a189210a01469e86984dd234d4b7e0e68afd116229ec3e688d5043e28dc9708af901e2031c64e818d25bd4b8645887cd0c66177c32d851f14f623547cf854b15ee2bec1ea8b0125e2249c97052f19162086c55f821f146e246c97852e39fba07f2957c57908e91f3645892e30c5e177c91492af0a3e152c7cf8afb15ee4cbc9988b010d9a1f342c5819d07de4ca479947cd960217443668783089222c410d8abf043e28dc07f841d2642247c3e6533194f616361ea858ca65f22c4971932d8c5e177c0e690dea6531a647c692ff8ce61f12971d2e316054bce352843ca55f2c0c4588a7b043e4abc51b48f587be23d44c952e3916229ec3288afd04362afc0ef83d5079e2c0457985cb23d547de25884f2960b4c7c7d691e895ff1de43e24af5815203aa458caff14f6188445888d525fe2c042e791e9128e24f457a878323ed2bd653d8aff0c424bfc58085cf23d2251c49e88b111aa4bcc45892e314f6235404d8aff0c6e443431092ff1602173c8f489450bb2434c9948af90a7610744a3893d1222250c85683c915ea1f5c3fc86c7265a1c243ab932f160a21144048836a65f20541f4883ea65b134426480c7094a28dc8fc8afaa657115428a5329a5c622c453d8aff0c424bfc58085cf23d2251c49e88d521ba4bca993cf8b21ee20da981c0850362076a8fbc7f50fae4c0a458d2e315fe2c0c8fb8185033a29ec57988b1264e0f5458053278c3e173c3c991e9128a494683b909d24a147de57f8b030c3e29ec45892ff1602173c8f48947127a47dc979d2f315ed4c9631a90e10b161e0c20e9220a3ef29ec57f8b030c3e4bfc58085cf23d2251484e891111624b8c2ec917d01362be4398853b0e263d8c8fb878310554c8e2f984cea3ef17648be8af90b1e107424284d123ee031c51b5321927a2424910531f83be07ba98ed0d10ca54c6e2528936a63316bc2e081daa62f012421f53158c2613c2989c0490d4a110a988c0ff03f94c3e2249216a61b186c2e38535083e4982985c11300494c2622186a109e14bfe1ea92fea60f018c13753058da64742981c3c915e94c063848772a5ff22c453d52fda16a193a97dc81525f31f7442a52f78a0204bc3b852578fb2495a97ac6df0d05430607b812f21821472979c3c922121f5c57a52f181fa4bbe22487cca5db1aa422252eb8fae41ca974c92112914b9e2d184fca5cb148c90b51f3a3e615fa971caff15fa186c2e38a7b0ca20f5458091e9128a3ee4970d18125bf0f3c57952dd87ea078c90852db8e7e140427f85a325b317d40fc52d788aa158296ac499083a15f2969c3f110ad4b46856891b10161cfc42285a10a014b3e37a872ea59b174c7e152cb883a4b263c190d2a58f101c10852c5883a132a961c921133a212a960c6b30e9d4afe8b1857ea57b012422052bb9c12208a95cc4fb2246211295bc61109e5098e13187eb0d894ad62ea87b50862434a959c7e9080e2172922c1e324894ac640592a18fa64a82957caf90e6203c4956c713018e33fa955c85710aa0fc439b81ff09fe4aa649088aea54f43dc30b52a590162112951c5a50fe94a8639f8844a53f13ac0248442a2f313ac0549178a53b18cc32d529b8bea132a94ccf8b095e13aa1b2c7e506ca1e0294bc4fb252b17cc422529388661262894cfdd215a44a48ce498993122662948c80b251f1f4c42248678ace127c24d8447083a219c7dc857aa12f425c2bd528d92361402945c0b31fc14a26384876ea50f203c942c7d3108d4a0e3a2884aa3431e0c8d052819f7e144425b527f88aa145a93ec1011a7d49ee25884eca2231f4c8885279808610fa93bc0a901e506de0de81b6a4eb177432d52738b5a196a938c61b0f223df4937cfbb0af549b631091e903be49ae4a192699fba07e2933c0990bc21b8c8fc5265922a24b2931c61b0f3248fa930c57d1f72497e4a2864ea4bb13ec3b5887190e225b2483c46f120e132292dc1b5004949663e992579016211a92ac20f0c261472929c40b042949468c28826a49f1c4c3b7524d8d4a1102925d1370af5492625685148f9b1d0c28047c78f9a19ac3e352478bba198a922c80f07ea3e62921c4a509f949062fa84fca47f193c7dd857ea47b06d40c1523b8d7e09ba91ccfbf0e9d48de40a8858a46b21ac49c51f78baa163c23b91f6a4671d0442552318fd2215a917c5db0cb548b634d8440a45702b40795221a4421fc2914c62f0ba6196a90ec93d243a487c20e87830b21489e42f8892a44b013c3548254a44741c432a52218b4211ba90fc6cd0ff54876484893d0d9a486e23785a10ff1486640a8854a42f129427d5215923613ea8e9c4c9235b17cc4145117809a1102889c4ad0a2d43fe318865aa0ff1cfc27d504b9016) (q (ReplayFast.packedGroup 6 0x314e635828304ee314a635ce7f04ea31aaa3cd4791c99523672282cf19c551cea469473199a0b4465d547385a651caa46cce71c920b3c75a548b99c63ac41698f26a913173c29d9392a90f005c00c912aa90b0104a41c6a304a14f6638093d8a47f171c91f548187b23ae2a3fc891129d51f60638142a8f7152c32d547999da0b3c75c54778d4e093a1bec79906f951d67228ce305aa3b5aa39c2db1c4951c6023824c9fb718dc3dd8fdb21a5497e0f0899691c341dc92f437da302063449888e106f936761b98d9ca8df38dc66182d91ccd51b67f287011f233e4430b5391a7221fe2a35c701057d384613e8e10a8d3173c3678cd799ae47a2a33c2a1049951963109362a8c7006c0d054619ef25014075545fa1a60682a2ec5cb22a1516e351824ea8b301140d05457801e004489554558c56033c0f953078d7e4c1a0fad3b9189107ae0f585ed03e9514e2e791e8a85f50bc8f45451856e3ae2a27c4ff0bd2193aa26c85910b61f9c873544b8cde1102a24c61d0c9d511e30e853b0c9d511608c81170049510e024943ea88304bc689543f815203b2a1ec0ad01d950ee116822b056550e60258590a7eb1b1c9fa54378096013c2c554358cea19ec3a754338cd21d3aa18c26f0fce1afc42e542f97b2250a9acd35923d150b6777816119b9488e2e7854124464422a15c61f0c9d17be4578921115a190407f84490b4e17bc27e52978e7e112494b54298be613eaa13c41d08e9509649e910aa8471a7c3e254219f1220f2a0fc3690efe1df442b541d8f8a1a942c5541ba1ee2bfaa0cc4550a16127aa0bc00901d95056830826ea827158c8be8560a8233e3ca0882171316184c22e8516a82316fc0dc8517096a0092a07c613042d45f62ea917ca81b1df41b4540b8a7e031c66a540987fe3c6aa03c6710dc9501602280490b15084e9f791f1011b4fbc10a821303721282040c08d010200929cdc0472735500e054811ea80319ac1b453ff83be22a47be53fd901e3b329fdc61109d54fe60598752a7ef3f748f353f58b6216fc24e53f38aae126a9a8d35124214fc622e81130a2d4e2633c87c89b4f37846a983711b4d23ae0d490f511d64e229f7c1e5036a0842968d2d1084948f60f2923ca7db0da43bf877b107523a61fa81a9277e078c474907b04014fae3fa914f10554fa631c93e78e5220f21bdd181031a0d741bd53e583ca185a9f1c50b0ac14f8629193df894a13fa9eec30927b70c449ecc0ad058925e63108978a78b4efc9e292dca38f18ac8e353d781fa0d2409f525b8372496a83fc537094a112483f53cd8c624f32896c1a922594f560d4844907fe4f0a54bc7d70fa62a5a486c90d0ff14f4e39b8854a7a31e448b153cf8bb6156c33153cd8ab219829e5c713101a20a29e4c41f1bf1458e8b1857aa77f06a49df53c78cf21cba9e2d07b11d14f0e085935da6ba0802580c623083e2c029e0c79322494efe1fa9118a70b187c9c245f98bf226429dec81d10b94eee15e93b0a77322e444053b7860e3f5c18853858f264e129d8d3b127724edc75153b985920b5466653b7859e334a9d8ce2d276238929dac2c905ae3ad29d9c2d11db54ec61658cbaa75f19cc3e453ad80964eae3538254a7531b348c453a78bd647a29d2c48f08fa170a9d1c6b70d6a170a9d0c61b0afd4d9634c9364a73f3cec78383731c994e369c68df0a73b1f64766cecd0c9d4e6e351830304a91046324864708214e6630d92bea72f1e6431192bea72b107c2be53938fea4e46838864ea71f002c160538d9bc20dcc6d348eb91d626829c5c5cb0f22189495f538987ee44629c3c46b1bf14e168b3914aa707078431681f0991b323461081351a154e062a38652a63f188498f53738c424dcc4ac534383524d0a766cecd12853eee7dd9180a13341dc84c50858c4e42147be437b926223841bd537f8a7a031c4c1537da5d214029bdc7910fe94de64a19377a15a472a9bac6271efa4dce4a29077263d4dc6807936fa13a22aa9b6c7d301fa25aa9b5d19d20f6267c20187d9246549a607f9268a6d320343c191dea68f4d1c44e5367808e03aa87dc34921f5219605980248957219425553658d2e20e29b1c1df20d64b729b0c80b21354d7e49d88fa915322a44a150158df640529aed2a90a014d6e2ff865aa6b344a44a153578836185a861c40521854d560808500a6a7186c3275351a16a3df29a7c7d312d54d363a184fea6971e7485b5349895a13ca9a3cfdd25b94d1635990e6a6870ffc861534183c6250c7ee9210a67f078c99ec3f903f94cee0f183fd101e422299cc04704a94cde3e987f4a66b02240498024a6671b6c3708682a6631bd434149399272240c212532f9fd6109296cc0ff25b213fa8aec80b22b94b7e07f81f8a5a3241445f52659dce15e46be4fc38e921d1c3414abfa1be434c41b819b130b1a8422048b1883e06344c247cd90aa215c39b83f1157e14022c6c8b10bbe1f347e1858ca48b1b342e887d3094a112439f84fb15ee247a8cec1df23392c0e39f880b215a4b4442480f707e2085257ec1df03f52bce063871319cd29ee2378fd50fe1194623085c28b1b1f3445885df15fa39d45818a7b0ca22bcc1f7879d1e7616343e351a783524912580c57b24ca13423fbc7f70af5194653d83cf0ca12bee406893695f3247c4cd929695ef24f43fc4abf924a) (ReplayFast.packedGroup 6 0x1f639f807d0ee2165490a89628e234f7c438877080fb1f4c8bb407ba12e11ba000c07b000201f2210c5370e22108426447f38fe6165c3fd55c18fa6212e39f884b22464f7a925d24b0ff52bee0f18afaa7eb10749fa457f8b9615faadfc1b1010e076a8b1c5d10c46107c3cc9162ab7b154493f55bb8fa6203c39f92b8ab67129438986cd2b6556e63f487e306d556de38986cd0a6e1294224925cab6b176c2a7865cab6717443148791083e4c8448984c8ab6316b432e55af8e7e14943b755ad8aa619742d685b10a2e184c10753958c464e52ad5c62126b156a63eb9468a79718a49e551098b9a4422931c5cf24c5487e2e6921e9aa31bec6a854cd8a5e533291fc61b247d4ece16493b2a4e3171c93855998c8e56621eec6a507b9569e3599056a8f718c4a3d54d180ce5342a62c4b5298952ae05694aaa8cf0104a3355a581660af2963c1bb258d08e6111823892af0b944ab55a385ca25424a0c035128149862e3861b24c155be2e9956ea75b0e849d652758c6649d28b9c5d522e5566e2e5959aab431cfca148848a6eb06349ba558387be23cc898907b1332560aacfc64d0a8225244b48772a04b15bc812559d8a52112427d450d8a1a1d3a940c617016a4a028b3c7d322ce41b202fc05f08f611827cdc4a50c523e6aacdd1eb0bee426aaccc57108321794acbc7dd0b8552ce40794b298cb105c20c86750cda175463255958f6620e2ac9c6750cda1b9a8f0c41708364782ac8c5d30c5e434aa44c41b0cf6106433a85532911563e20b841b0c6215642754e1d882e106433a866d0bb6156c632c497093202643734c5b98ca316c13e82831c39197e318865eab1b155c73b558b882e19fc33685d90b16434c0ce87c48aff1e442bf5589813656127adcf5b1dd21d6c7ae55878fa64ff2a44c74d0a293a663a6851c9c370a841284c838c2a20f2632cc831d3209d47304c598c3a522249fcc4318ca24fc70d827f18b1561620b84190bc61272a46d48d1d61560e0f1884787fa211c2d281faab0314e4580557f8c8e15c420c95758fd255d2988c3fd262139de20b8419012e178c24c4c659886319471782751ced55f630d91cf26a555ee1519558aaf3175c2c555778bca15c420c87e12aeb06cc2e14d5185ca1cba6a6cd5106e63532ab9c9eb083e27da4a6c0ad129955c608784b50a2d4aeea65872b0dee21522bfc625257615fa927c53f249d55be317858a87bb161c22143db87ba17dc1ed52f58db24bd2415c34d2add209641285eb105555be38a876eaadb177c83a556b835207e2ab4c1df2111559e32990b503f94a0e45989a12505559622184eaaac72bac573879115d95586004800b0249557e5b7874516b1557600780f2a907011ca41555b815a0af2aacc69d2aaf011c128555582a60482aa9c6b904d15546019953caa9f1ae41da8268aa9b0b6c60655498d3a5522aa5c87f01a95526154954780820942a99c29d2a6501d645e887900e9551603b954390f222f2aa0c6710e5d54fe249809caa7b545c11e553b8c8e192450983fd138554e6565841f15892e5e07f8b96aa6f0fd456955358eea05e41b155338d72017413655318c8e1924a82552f8d7e09a2a96c06304cd54ae02e826aaa530174133552780ba549635c826a95e31914323874315e1548e02a8074aa433e5c426551f91720e9a8d3c7d9234d5476231855caa37482415955198b9a2cfa578c74115e1545e9dc80d0aa2b190c3248220aa27220c0685511a3aa29b2a87c61b2675543632386492a172af41fe8aeea37f18b440691beaa1301540948074aa0f19a4162550587f20fec5695503852a540602e94ff8d7e09aaa7ec05704bd53ee27293e2a9f3049c09054f7824e03b2a7ac6470c92103aa79c6450c8e1d42a78c7210d051d5632286470e021d52a77c1df0c4207b2a76c94326a7171c9a947558d7e1d52a75c6bf20050e9e0198236874b0e9c2d283a4a9d300d42128feb01a5539e0168c48a9cb01a40318516a9c71bec1729038a1d31bd435f90e8a9c300cc62454df890e3fd2a6ec6bf082e08bc7f090f7001602dc05c94a10c2d536e482887aa9b3177c87cc21f21f1535e3a28848a9ab112429484fca9a71d0c29784fea9a3170442a88570d7e0efc13754cf8ef60daaa1fc03d028a50fa5b9c53b16e55336292852b16e92dce297854116e5532e37a872aa99305442b254c78bae18dc3d890d2a98b045c7db52a78c724a9aa61c48d0d36010c22154c18afe3ec48ac4b018b922c02a5fc6970d3e201aa5ec5cd285552ee2e68654a973018ca1854b78b2a168c32790b503f552d62e886cd264152ce297873f296621142cb85a10c9e4ba427d54b3933a267c49090d109f6165432752c38e7e41fc3ec92c281171764045819b03b552c62e685411d9952be6698e2d05b63b6a9edd3db057d52b6021869b091a1102703c6fb0d460bac3974ddd9c0e37743b28e02a9570ba402380f2a9530baca2d54a784b239daa52c2c5060d528e4b48948a94318dc31c8444a93f118c372549d801e00740754c518d421a9441c4c4398860a0413d82851881310e621828304ee3142708d49d1dc1310e7088c42a93b393416a8ceca9371a9c1cb87c8a933003407654979c8e339416a8ed8a92b06346b8549388c61092a48c6390e4620f2a47cc3b1b7209d46d54ad795aa1b3c56b4c6b9c82)))) (q (q (ReplayFast.packedGroup 6 0x4dee2e5937aae671e4449651b38ba246cab98c5cb0c4a1e448ed914f216d4c162e89304ae5f172c3c891daa74f4e9c9425309a61213b2b96c5590e695cae31580cf03e1237646e881190220d8aab8c54d2ae15ca606f816e9fbf3f7c0fe4897912e0352ac1c1e32b05226e0bc889aae4f12b42a684f0ae4b1a2c11e524b883a492a44dc89b11b94c460f19310ae47048468948718e8621c2b90c0c503e15a8638a88249047501407644c989925a844114051886600fca02943700a15c7e2de8854ae3b1c4c31680c70a7e07c4af3c8a3114e24544c995e6a61f1484987571b8b9e5c12b21c6252c855c6636987f2a7e710ac04b93f2ae2f1e443f986250ba225dc4be8fb91216590c8dc818500da076ab8ac0e709dd5c4e86e842b012e155c8f7571181ce05da9b9c18526e556c6318854b2b624922b87c54b0cb95c362ad8734ae170a948025709815205dab83c6110c0243742158aff0d3e13aab82c61f23d15c0e2e79392ae03159c3eb96e583525b92438c77110e21402b7fc63122854a8e2cc92a2adfb141c2e150478b16411c86f51d38c52474ab7dd14d03e15be64b4898eadef377c61f827f1b614bc607f84a525e207c2b7ac8a712495bce36685d1127a1fec2d0910aade30fac6f9492d8a6e24b24cbc5cb0f32265ab77c7931c1d265e0ef8996a487148c92156ed8ba21b347bd56eba48a2d52b74c6cf0d9a2b82b73c41f2dc55b96224890c8aff06142bf492d8c46107c366892cadc7172c311857aadc306c4b2556df99ba31a40948d26adbb1fac90156db8ae61f942e156d985d25872b6bc6a1087924b62e8892cadab102442b56d38fae4faab68c4550aa2570ab67d02d09395b3620696cb9e1636441b88e52ad931ef43d58682ad8f45b419d56c5a1061b923fbc5cb0fed5b0e3c187f2ad83042c3e651ab8a6e46aab5fc5db2d67153c32d51cd86120c1c38491cca4433fd4b598440925b15ec4968fb9121625dc91056bd8d9e1fcab5dc705096d3ea62938fa8ad73259492756b78cce1d3a81ec5d320795ad62ed84550a9e1262816c41920595ace3508308ad6314fc1a495f0ad5f107426656ad819233fab42d0f72d095aae3508697092d5aa63668b16ad4f21fc43a52cb923e5a223fdc93d12121fec965846ead4b14fc0648717099d3f7e7ef813ead471fa442a56a1883a5a7e3c19590ad3b154c39a569ba4262c92b4cc6970dc95a5e3c88826ad2b101492c56938f76437ab48c7bb0e4a20fab47d3c516655a362a8851aad171b3429b8770ad13149408595ecad0f14940858201255257b2b42c83d10761ea47c45683894a246c49b96818b36485ab3fc3fd16d559f6337967b8d021f12b3cc1770a1605b2b3bc0472c354bfe33392fe91eb23d485b567584de116c35f851cace74184136563b8cce58eab38c66d0cea1b92b37d3a30dc93a6633a84190cf6106c74c566d8cde19dc373566b80b6046ab34cbc117520dc45f456678d9e3812976c04f25d946ee36691baaccb1b4c7bd566398a210f27bdc7d3101e0ff47bd56618cd219c4373565f872a59760258252acb71c5c3b943e589261bb2114c22704520f92b2cc0a90235595e0be836cacab1fac3f28f88a36714dc8d956538cde19f439756478d9a591ab28c26704d2019c830564f8ba640f4926956e97b32f644ba564d81720b12b25c45920494f1e33593c689a308ac1178306899b13342f484d0ac931b347af564786924622916c485245959160be838306d5590e2e591448aff20342bf56418d421be4395563f8d46094ab1ec6fb0e5558ee338872aac731bec1625441987e51046ef481f8ef2207ab1bc6690cf21f12b1ac0ff09f9508eb139422aaaf1a9c17a9556ac670bdc398563185c65872b17c6a500921112b0cd6272c3158b63f4885aac570bf439856298b56185ab01c77b2c05589e33586790e552bee3208afaac4b116424f56238a465122b10cfb92289587e3518254ac3b02b4077530b821e4c2ab0dc6a704a5586634f87c2ac2f205441e5615861220649ed56138c8a11548125611856e3aa2b07c1011a8158362e7861d0f3249bab05c3fb1d9958261fe9286868303f41a0813ea5af127496b849aac0f03fc3e6560588aa55c24d9c05d013912ee84e8fb90c52172c3c8857b097626ca937c535083e49bc32756038d4e1f1225dc4bb1045580602e826ea71319a49c455ff8d8e127aafec2b707c116262ea8588abf70ff49fe55f98bee07f2afbc03f03b557d68a787f2abe71b3457b55f18e8657b4438876eabdf14fc3a195ed10e2493aaf6c74327bd57ae004800b023557a62ed854f21414f4e3e793d2a36746cc3fc55e790524c8e2f59322abcb0db41e055e38f261c4c41255e1922e25b2aefc7d70fa62ce2aeed5dd0f261e4458e55dd96461e645b155db883215c42e155d98e2e1dbaaebc6470ade18dc40a8f78abab03740718024a40b17640ca9204a497172c92555d3a0ae1a5caa055d188ba1572ae7c5af0b821fa47bf55cd835a060aae5c1b100d55726a2d824f0d4e20daae3cc7d1e920a0c7294edf9daa3b7c2bc8d76a32b16b48ca55c588b201aaac2c0972b265612ae1c49f0932485634d8444a2ef016c01e809ca26b178c0ed809b07ad425e2e5913494b314fc29d852514b126d64cc913107bd26ce2b38623126926b64d989b5004926ae4d689ab0049) (q (ReplayFast.packedGroup 6 0x26486e842b0f52126c36d929926654ae629b907f0e7e1294224891f257217c42d3575da1be16442ea8ff4aeb75a2454e575186865d42bacc4ad27e137ee6fd842383f20ab421157578a8214ec59d5753a2620f82ba4c6a108895d1e1a5965aae8736c41398dbeae731764981858b087200929dfc04b03413e3684196991f1a20da80cc7d7277e406488543dd809a0f7290ec5410ba218dc90e54bb8a8252eab8bc5410ca947ce4ba91f312fd52ee4a194baae2306cc20657078e6e475e36691d6ada7162c92690dea38b250c4a38fdd127a47140fd567b8c72039c3949726ac43012c12653ff917608f29f5c10b2b814f4661f8db104ea36fa9d3d6d1021e3e92028c5e303360142938d14721bd47ce85690d1274d41ce3e99072a28b08c411683c089fb05b40bb80f70a3e13f289bd0b512b14356a518770976b1efc81e473b8f0640f239cc249060d098613095c48adb3144222456b876a215a232c5572e21108e07b8174884311945da8b6308422d1421194d916a215ac496442188ca108459b8bb516c6108c37786192e8e15aeaee856b079e2bb22b5c46508422cdc3eb8bb516c6172c367975c884711945da8b6316d2108459b93ff154910862328bb516c6108ca6c8b510c4610845a2892d078a5772211c465176a2d8c5b48aa51efa25147dc9181078a2c8a210c1b316c6172c04b85e307920f140ed8aed2bba0614084c6cf23e5041698784fd0ad615b4210846f0e761ce4082810908452ed62328bb529b22d4439a855316b6156c5a2851f0c5e176496550bb8c02215a5dac46516d22a9431085cf23d2250c7ee81df2e92119455286210b9e47a44a3893d128a41dc4a18fdd03be17640d983c915da15fc5a286d312331fe43fbc5a5217515fe31081df012e451c0ed44658c8215fc5da85670f22172ca6c90d5226e2ccc0d487d708ca15342ab8b5716821124366891888cb53642e587910c4a159c8a28b410d9a1fc43fb8975126611946ff51458b961e4431280970bc6451290fc7511c1944de2bf94d921aa2ed43c89137232f0f241e28ae92eb62c7a86ac7ef0afe44dc0ef8bb50f2218942bb8f7d24e2383c4a2841d0f8e41dc84e90d5079e209438484ef0aae5b4a8a2c8670d8e1fc49258977030a588289bc57f29b22ed43c88625154244dc54c864d128e24f490f51378f22025c89b9197152944de2f185cb0f2218940d983c903b629b40c296bd226e45128efc80d0c4a477a5dac57f0c8253649f58b5f153e173c30f81df2e0a250c4a289471fba41dc49e90d5176a59ec59f97450a8237fc2a68b5508920f249e88b30acf753645af85cf0aae025c2f18dff02de14bc07b8b5503f247e42d286c70ff157fe1e48ae6a7d715fca6c87ef0c8218d4aff967b0c5a5c1cb8b85d12e725d0c58f8b330f2606a43eb91db0d9a4fac4bb87090e2a42742c6882701ce17c448684492e4e2d5aba1c5d10fde5d4c70793292e855d4eb8289431fba077c3c99752ae730f3cba2571796562d04b3385cf079e5c1458b89470f2624f48ed57078fde15fcaff83c92da75d14b33c7ef0dda599c570567b8fde15fcaff94d91542173c30f967b128e24f4b698a950fae442454c55ff8aae57fab69c3c507922a2453687932d7959ee327864d0a3e2a64affd17d0336067486e93f32bfe1a64b3d55ff8bb218d42b7917d0856025cb838195093216e48168f7909625ce2958c40503f946ce4a29077263d15fe32092b12eae15fc5a585df0ace1e442e593cf16761b348d98b2d03521f5c3f889751fba24cc22384491692154c32e85ff07fe145c54d80f703be08028d9c6cd0bbe06cc33185df0a3e154cb8b8b488aff4ac48d987910afe24b4b69457f8f22177c314855b012e1c4c2bf91952bfe492e8ca924b09315d1e04b855b0b96159c2ef864103521f5cba356d3a366172c3c897592da546cebac86292eae2cc43eb87132ec22cfc2e891b32bba4faa8d9d1b32ec70f3c57351b38d9a1c4c3eb834723655d869e792b0aebb47444ba88e322dd5d66bae97332eb15d7695897590b961e442ef83c9036618a4bae809703b606148a28fb9125625dc4c687f3201e5d7e3678a6caebb1e4454c8ae1078a2c5cbadd181226e5af2bacc3c92eae2b9c36783c52bba2c743f98977213a578ababd2cd25615b4e3148b2b0e265b4aba3c8670d8e1fc43fb8975083a24cc2238498a32f1f5c8cb56f1a40a00928b7c1a907fe45ba958d6f10fde4ac45a683cf0e262ba470586cf2c765d1ab77c6a10d3e434a958c5cf2e0a251c49e96ef078a18b40ef83cf2eae577c885946915c24ac457157578b9e5c144a18fdd22362cb456f87130d9e51a47058e050f9e1a5c95d5755830a4c7aba9d11b1629239e0d483ff11ce446ab77c7ef15422a6c30f87131c165d4c54494232ddd5d4e1e783c514da56a454a575188925d3e0858870a5975bcc96552e18a56112408592e0ae9b246cb44574b847e0d441884423884648d2ba4d11b166d444e2a69112a563173cb828943215a2bbc29d92b11bfe15445725747a0ae3812962c4a525895d163f786ed2e871b3470253d18fae06a4499538b8ce21cb28cbc5e30c3e173c9c593d12e06061420e851f232d5d0649e87f0ae7f1f5cb81573d8cfa1cb2b9dc74306755ce62ab842b09d941060329040a16342c41f057378b965992b9ac05b0049) (ReplayFast.packedGroup 6 0x15fc48c8e6d0e6a147c2a990fd12ea246c96486cd248a2b94202834723114b26b448b5ca1fb15fc1e4807d123239b439a85530a3e174496487d321fa491457252c98bb201f42108637123215fc1e48e6d0e6a147c2a992cb16b9486e5539245153939b62e88e6ca38b116c2e14e6d95d259945b54919884218dc0d985d900fa118c2e8808b079215fc886856f0fde191c40a956d0fd255fc4fc8ae91542170c36681df088e1bb429b96f3123e259cb44974716ae163422e845b123225f4485847308de01b420e920521a600943d487bb096a3e243418fc305761c1a48cc53715d21764b7989672e8e163445689f90ba2118c2b7971921fa1e0c2d290d321be400422081950d420094aea84b50c2e02dc185833f2d160fe41358201066a0cc4736407d8792108431b84fd2ada1bbc39a8b471676147c2a98b3d094a2b84367834700f915fe2bf8919238a486c59692eb1695486e8e289190afe192c27e85350c3a583459885cf0c9e250c7ee91e7153d471648c864b09fa1fdc2e78b19162a14d430e87d70c9e50944a349198afe192c27e87f7123247145a58a9b1f773eec7be51c58c961fdc27e857f1232173c21085350c3a58343278947127a2a7c8e28b650fa643f4aff51c583be173c30e85350c9e25244b48947127a250c7ee88150fd21b343fc85a503f607e41f8976b10b924662e78b19163a14d430e841f0c9e251c1e4893d12122b64369921a8aff192c27e857f12322cb43eb9222923315fc30e89192ede173c5539359152924662e7861d0c9613f429a864f084215fc4a3893d12863f748e281df0d9a24628e2c815127a176431b84630b9e2a548ed8783157d23aebc28a948aff108432584fd0b9e0f242bf88eb16a62b8c54d87d30da6335e3108cd691d718742e7864b09fa108431b83c90afe23ac3e985352bf523ae2e7861d0a6a193c4a3893d15de1b4c3fc85a111d515fe31b85d9036615bc2e786470fd2170c22386cd11d62a6c31091e9128e15042bf48eb8b9e14d430e864f128e15fe2ec87fa89fb1fdc27e857f169a2dac58f8aa10fa64b4c2bf84fd16d61fdc58f91c511d62cca8e2c57f168210848b9856f09fa2dac2f18097169a1fbc0d983c9259216548e28b570a4a1294add52c98afe2d040d983c915d210848b9856f09fa2dac3e985e3012e2d343f786cf0ff225d448d9775238b19148fc8b05a7461b9a2bfc4fd238a173c2bf8b052b562d4a582c57f2ede18742e7853b0c9e250c8568aa721ea2a522bfc5e30b9e06cc5828a9b0c4247a44a290770afd2c1604b85e30366076c0c283c90b9e1874582861d0b9e2a9cbaf87d30a764e428e2cb4723aa2a6227ec7f709fa2d345a08b1f1542471459987d725924b4e5af85cb031a4e5a964c4210fee2d3455091c5166606a40ef8097163e27e44fd8637240a45cc02892c9004a575c1fa88e901ee05bc2a8977ca59306a432383ff2d0e2d5c08995bd0362592c2599486a38b2a843fb8b1f169a47145af8799232d47161e48ae90d9e025c2f181b30fd227e44fd84210c8e15bc31b920500a24094b259065004a111c5ab95d70a4a5a2448f893d238a5af423b92c8a38b025c0bb833f2e9d13f627e80971676187404a91c489fb173c3fb84fd16764b4c1e48b2d223a2a6a969c5e30b9e1fbc8cd818525a504262e7861b0f320422969ca9b212f188458244fd8b9e1fdc30e974d079213f4969909703be47a44a189451fba41dc9fa818529de02f4067858d06a205dc0b6851f01ee55acae753f58c3a173c8f489431fba1fbc89a911b27e9425e3fb853b2f22425aae7cb1524c62cc284bc5cf0c3a14ec3278947127a1fbc89a93f50fae2a2484b8a9ea7eb251c49e89451f722c5459887992dc64fd43f952d3962e2cac59f87d70f32316227ed74d079218742e784212f1e4b4c0c295cf03be47a44a189451fba246c83b94ef017a033c2c6835102ee05b42a880f703f2168c0d48b2f094a13f2ae7c5d90c3a173c54a853b0fae193c4a18947123624f43fc86c723f25d6a969c4210c6e176430e85cf102a1fdc3f791352b9e437c0d187832f26077c8f489431fba4b4c0fd579398b21f5c54a578f8bb218dc30e85cf16561f5cbab8c590c9e1e0c4a290df20ee5d5454c574d8fee1fbc1eb87f70c3a5d34bc787ef0fee178c8cd81850c3a173c29d864f128a41dc98f853b0fde178c8cd9791830a2a7c9318a88af1f173c58b8ae1167e5d5c3cc978d8c9e5e2e83896bcae9b06cc2ec87ef0fee466c0c287e90ade18742e791c520ca2c1430e85cf153a14ec327974d128547162e78ae115321b3cbab81df0c9e0fe48e255ab965a56ac54d5789878a2cc2bc3c3c51665355e2bc8d56af0b4c145365783878a2a52bb8c3cf2ee15dbe2e7862123d2250c7ee92dd23aa2ce23fbc7f72edd5e061ff96868fef0f143fb977f966610848868b5f0b965de6bbc89752ef65ddabbed68716ad5dee36791d0aef30f1459988e322df45bcbbbc3cf15d15dd6b448b56a2df1f5c8b75773835a064c0ed47f7878a077c2e7862123d2250c7ee87f7079e4b74bb8d46915bd5dbe210976d0b962a6c550853b2892251c49e976f078a474454a576f879e5d7abb6d10d153d5dae39b83210ee15da60858b56aecf0fd459852b995de2b943e992b8aecb0f9c2c6574588c65d12bb0c09906a2119294cc6390aae))) (q (q (ReplayFast.packedGroup 6 0x4d5a964c78327414afe2a08547147d4ae635e874ea52f1b343b5528989e613bc2568562a49738a473382d31985488e2b987c8a43715348f7c4ad0a3146ce394883ea33f1e648ed5197a7e200928c4cfab1051240644c8900a2c720348abc715105144d638a8f36a25b03fc597511d8c8a455a87ec4390b15430607f92da894f129c91a50199f4a1b927dac349249d3a4e07f8dfa9cdb0d34b2d4e59869a576223ad0c108e938be2568549121a13c439b92889bf74b642d185009aaf1e443f8410583c6041263fc07308e524362568549265523ae0fe833b11a622ba454c85510ae1cdc1f8842103fa17b42fa864f25d213fa433c4a50ff703fc9734421915e3f744908943289d041607e933c80fb041403e80952e8908d63cc88a880fb23ac08285d100fa53642108b1f046a2d7c3cc886716661fec8ed48678792219a454d1811f7225dc3f9486780fa53644758421163e08d45af879915d21fecb5e4235820a01f4a6c842111d62c7c11a83c920322cca11ac7ef0bb223ac8cd819b084201f4a6c8ae9020a118c37689f913f648143668b1f046a219c5ab854d095a05bc9f88fb490cf01f4a6c8421020a1b3457484490a56219a11ac0e70b1a093411a834b06a638ba3fdc9771f72460455045e79152193a210c4211aae31fc47581050ba201f436685e70a8215343fd81df0c42193c91189430b4a3f746fd47fb953e2a54544861b0f325cfa2f3c6cd0bce1fec7dd92230fae2cc23fdc5d10c822a7c54a97011539179e2e88641162a2c6cb808b1c8843355c63f88eb020a108403e86390c8217649028e59033615043fd89b1135e179c2a684ad27e2009406f8e6c8ff701f408285d1084223ac6ab864118fe39640c285410c4246cc32745e78ba2190454a8a9d03521f5c36684490ff624344a385e70c9939b6087816e9cb348142ec86390fde46547bf90e10b16068c3c184170a8239b431089af1cb255c4b9c4e6d8ba2193c90e89469cb3174454a8a9d0fae1b3422493930bce24326abc3c918ff5d140824af998fe396413a8e9291d701f4a6c88eb078a5dfa475c3c50842443408285d111d6077c31091e9128a251c83b893d1212451c2e884630fde0f3c37686cd0ff21fcc2d087d7166215046ab846e91d70f14210910d020a2a7c30d864d128e24f41e788ea90cf0d1cba747f78a565d422bfc6cd2b3d108eba98998820b01f4a6c81050afe025c2ab87f715f2108c58f8b3316be1e642e591db12ee3ee48c0886688472be43fb807d0afe155c04b810529b21fbc2e7886707ae077c31091e9128625147ee90772eaa178c04b9135232a068c211849e95f31fdc082807d29b22be458f8b5f0f32465c5504af98afe025c2f181b303b606141e487f700fa155c08285cf15f2077c31091e9128625147ee907729de02f40b780f703f21694a348ae71f762b6257cca89153e042453647f780fa0414a6c87f716be172c03e94d9078a5de459947f78fee077c2bf8097078a01f42ab87ef0b9e18848f48943128a3f7483b8af9030a53bc05e816f01ee07e42d281a92ee12be604b85e32ee6155cac683cf2b7e076c8ca81a3093e12640fc966d085e03dcb9480248fef15fc04b85e3078a108403e8557020a5364320976d152a2a8430d81a90fee06141e787d70b96159c536975f2ef624344bb84471f724b523fbc5cb135e536455080970bc60f1454a97730aae56341e795bf232a29b424c977b085e25fc01290d1274e4d4c2978a9c8aff1fdc2bf49198a5e2cf2433c5e30c822a2454a8a9f15421e640d487d70b96186c95f8867030a1b1c92547f7820a2cfc03e94d916820f1458b8fbb1531041603e94d908421fbc2ec81050fee025cac6855721ba10ac8f7878309324a6422a89f913b627b44d785cf0fae14bc31093928fef04142bfc07d29b22d0459585cf223a2a62082c5d900fa1fbc1e497130792599a03ec4210afe04142e8807d169a18cc2ef956d0cba2d4c28f85530fa62d24224873f2be62be203ec10500fa108448c87f70c66177cab6865d2bbe147c2a990fd22c639b287ec7f70bbe0414210956d0c66197428f8553123201f489690fd231249141e78b1aa3130f3c592512d8d9a44b4922973716a944b6aef85d10c822d9459c8b5d0ace5b9248cc10500fa10843fb86330bbe55b432e851f0aa6246427e8e6dadd62d9248cc919248a0f1458d4919878a2c923fbc10500fa15fc3fb8b1f16be13f63cc892c820b01f4210864109fa18cc2ef956d0dde19745a38b3b167e154c59e8a9903be041459581a908065a1a082c62307922b8436783c915c21cfc28f810512c6467a082c80f2d0501f62bf84210c6e176403e8919020a2d34596956d0e6a2d4c28f855308065bcc5a4891f13361124ad04105923201f42108e6d2ada1cd428f8553243618ac8c4897512ee25f485689111216041492290f5165d041648d95df0ba228445068b5d225a1b3422484a502094626ab695df221544b63208b39225a2d7287ec5d10c822b7c0d492b89cdb15fc48c807d0842176431b8aa11666077c29b96f3115a259c3eb85d10d9a1fe44ba88e303520ffc10083ab063a0cd4b45491980fa108431b84fd2ada1bbc39a8b4716762cac28f855308064fac59e407d884215fc2ec863700fa24645a6956d0e6a2d4c28f85530fa65bcc5a4891f13364a5a48cc07d0792) (ReplayFast.packedGroup 6 0x3ca479887631e694ece0af8149041d392672493b527663a8a724ce2d1c920b3471256438f22403c7049642b02341a48d4580f854644029aec4490a5a03fc9ae51a98c4e46a2c06c5332bf5602e2f287dd035e192410d91430bfa180430185c325f23ffc107580984365f72aaac2092aa9601e0eb81c70b8522d601694fd116a3122c02c2f328cd40868109650b0071a3c16d94e0b0031cfc299880b249e258cbffc91b215a485c2d08844ae1f18c4b8751578c5a455a66bc5cf19ad5ff629d8652a78711249e157f791da5fda7d5cfab28915fee40783f7136b0d744da90f4abfb0784afe57f997f2594474757f7901a57f28c7c80d1f2944462e79110a0cf086c2ef81bb0c861fa420392c723325b94833860f0cba170c284918eafeb01a413553858fae4e12bf9cbdd20c923d640688f4afe320341ae88f4afdf5dbc4a157ed85a23ae2bf5d0d112b15fa601f96d2afcf03840748024afcb1f7442d57e38d72400a3d0c6910f415f86260846908495f7e242843cafbb177c33150238dda1a6490683850ef61b9c9d185d50f9125be163872e8f4315e4814896f0f4137ae9d286ec8b6316c41dd8e389b5f0dc41ba8dae87b337ac1ec8dc4a0430eec8104e4b8ce21ba271cd02304da019c2e14d7f8026002c04e4d639afe358c72583751c7135febee8d7f06e6362abeec37706e23c12bedc03912015f660bc8190afaf201424786ec86c71dd41b1423b8d260ddc01b823aaf4300bcbd08076afab1a2c11d57d3a88650fc24c57d18c2a085abe7c21d279d5f3610f9142810f178c8168025010e1262961c40325855f2e0a897c983ca083abe3c7130c5a202c83f90eb1239219e48d8fdd03be219aad6c5532b595f160d882190222083a93dc0970bc618d4215917d0aae014424c8195205a037c93d484b8a4a212a420c2d120651e7e0bc85790eea0644420879e920306444808428af870eb41b357c184ea09fc73d57bf9aba0dc46f457bda5ae1592bddce4d1b1a0dc478357b998ee11ac79157b78bc217742b257b589661472bd9c0150036047abd8c75f0eca3dc2bd7c009002a0684adf55c18a4a5702bd6c367219e05fc0ed57abac76415abd4c73f2edd49ae0ef926b0ca55e9e25294b2af4b077c9a857a38fae239abd0d54304715e7e184883f10320b129c8c5cf27215e7612c8e80aacf077cab346ef843a1bbaa3fd31b28fe04fabcdc68908d60004bccd4db08495e5e2e786cd0c9a41c43f85795932243449a957939dca3a3c13d827904e63d2463e8e532f230104bc7c69d04a55e162ba856f03415dfebbf8ef50eba3bbabbfc7610ebe3d7abbec7d3101e0feca5855f78bb2066cafb565d8ef60da2ab5c1af113e083c0ba81e500fd52e60f1956a91c318a406388e127050e861d0965ca95f0154014812900ed50c605982c4926346040c68931114e07aa65dd4af197506e6a1894b90372085a8b5c5d922d55de60a280a9004a48f4b355775856e3aaabb9d39717cd5dc62e78654aedf246c85692948e7718b483b909d139e1cec85b576d913a261c4e7900f0e77061439d541d8bb218d4a0e90e0aed7096419e575f802609aabadc7cb2af21f12ba9c3972c355d4614094e0ae9f028406a54afae9e52bc16a8ce6ae9f0b6c16b8cd29977392465d94aeae9b41843285747902a4322ba2c703057d489e913818eab2b0f9caca47fb92363f743fd502f8a9240ba98dc61d0a7a194a8dbc63d0c3a4c6a8bfc4a50a4e040427f91b722fd5cfe31b8815106d5ce62b785730f955cde20596e4ae531b8caf4c09b2bd15c4e29e92fd26855c063f4885ca52b140427f85a125295bae3f482c50e062152ad6c1152b5a08742ff86030a2e16fc10741ff83fe07f42d185a50bea17dc281912310995b960d7821b04295b8e0148685098e5b662358424accf0d9c1b480150ce609ba98ed31d21e9599609392bf0a8a2d02847c597211d596e37d9038a70b173c9c2564da5ba42d4b8d56418c4247a2b06c3cd13b558162049206abff1b7436b90e692730ff45ae478d8d221e3449c55fb92363f747494421915e108449085950a0157e630f86529bf703fc7ee891b24820fc442d87371bf517b692089430bd957ce00b801d02353ebe3da85d71f5d57b629295ecab5b0874ad653a18b8e4e8226bc4d72c814e562e49394a2ef05148bb55bf8bc656faae7c7052c9953762e88af6a64b174499252458a4a491297bc53325ed530631394c0a8c315bca304abf8c6e2afa3aac75529b917be29685eea733172c9cc53218ba24c82458c5c9116156ae30f8960ab431b5c403559f8b422132ab8c4af0e0d42e630f90b92e0953be3d890dc8b3f10142cf484783c642b47ee880f108d521e35f905e9f3306a47cc459f9fba53bc2cf45ed81fe14c4a4386550bda17a42ca81fd255258d2a77c0fd2bf1521e29886532482250a454c10b1151430e368959e8b3f42b47ee84050b3e430a65dc2d91975513e3ce96a0a84b01cc3688c84a7eb42d432953eb81fe048469b53a78d3e1f2a690c80b1051325e64b81351a414e5e2ba857306d54e4e22d8516a6b3042c57249198a8224627ccc7d91f314d5e2eb90e0a63b4c744cf52c98b8e4b2299ec40529ad490648d8fdd01fe07fc0fe85a324814b9e7ee8104a3e7173c8f952db8d761fb296cc5512c094b5602396d8a5a712c405d52cb8ae2)) (q (ReplayFast.packedGroup 6 0x629e973889ca05340a498d58a5833a163ac4dd2e712854e663cc87d7273162460ce87b8b11f60e452258638a4a1c4c4058d210e7e5ffc4c357dd921e133aba6c54f2fb917e62fc93caae27261c9e556e3835e102c10852958e7e4a5407f81feadb318c42a58660ad6f17e4414553583be618c8ac54fd880e58b2a3bc55330dd50e637a96b7259d4f96a1b93aaa68b082409052f1a0165d3203dc5c9083e1484224807a9b8b077c07e8dc4a47f063491f52cb83be4c7c83481faa2c315d49f250538fc2170a814cfad238d23be3ec880f22c223bc426501b853a549a7fbc39d28ed37be40b901b278d0dee3cc837a9bcb1874b8945e78c42077c2f34dcfad0e14942d187cc9b8f00bcb6c4dc58692031c7ef4dc383f2250c6e0c5990c9d36ee2ab84f09b671f74bf2934510ad36862e18d4f9ffe085a684cc4b100d328e323952f2ca2183497c4ca1876a54ba618c04d087d239647283a4965307440e185c2962309a4a9787e724312c2e83d92dc811b09a4a9682670cea00240464b07803e008c0f492ca95bb45840f088f3114a46a256dd45b28ee20e2480c62b25e123ee47d8529162123ee5858523160d23663a2917e91830dfc1b4487389be48b23cfc69b25791c6611380a500aa217a1cdc5790d1a05e43cf87191201097e15b825e84db056c078425f9b8a2ca46e3839b1942368438482c7071e21cc12f829f1b75097e6e7838f0d1a118c1269005049e0024006804b0082328c333866b0d3a353c61884c71b9615e468488fb1182236412f8dcf15b609f46d9826d07460ebca9a8dc295b72b6c86e8adc9a1300e48144b299942368402782c70d52414c12a439b994236846e0829f07352c9e31a916a873737046508da10e120b1c1cd8dcb301e55646f2439b994236841638b27009609341cd8dc4964f34246188ca11b420b1c7f38dc708d61c246a794fd1bde328c26396e311f623047fb800d071e51dc1278dcf0cd615e4593825f86ea370c1b583a3075e36cc02b86af04fa097a593cb29164e18d4a1c54fd808e0934829c38f1b8937066508da10e120b1cc48988f008e37147fb8ca11b4236ee6e082a70eca372a684cca11b421c2416380411b7662446e0988f1b8a414c1478db3063a34240a28af4a0a70b1c0208ff7871e09326ddcca11b420b1c020870928ce0a846dd8de5871e37ba6ddc15b1afe03aa6acc297220532c6054905299430b446e84873858e51dc9d686a727564ce41388027009e01046509891314a603c1458cb11b9a35646fb989b1c0236ec11380a308261abc02b807910e6230442f94fd02f20e8c7fb8de499630b4c6e38dcb1b6611acb718caf80ae32ae482887b00f1328613882c7311e32c46558c17301e0a2c3468caf194211ac02b807910ea23f438b84249bdf37bc65358a5987a0b4c6184e1b8082386ac51c043130962866e882cf1b61627e33c87cab13b0e5c14f945a87b30f646f0589b9c0211ac6fb58998bb2434a6f7cdef05a63712c4bd893196662566ef82cb1ba1624e16380f0b123624416c82d31b8162466e682cb1bb5623e6528cb1059a328ac46c21f00f9622e10d92ccb11318840f080c5239e194a94ac8b3134222bc49080ff0e7e4a52883d86d1f2e441a9adc5db0a9e4d6c995588780c6047aa1cc04f2871621696386152565620e92d85c2afdf11242968500a9ab5fbc9a952c99f724b22766c5cf0a523b34a6a891b1242250c4ce864f0bd64a12766c5cf0fa617cc2f48ecc91af235c4925779a1e2460a9e9c05b007a5de21b2c81706c94de69bc94528b4f18ec97293d30b4d47fe8ff8828ad6718bc2e996b28f731ee49ab5881802603b2c3fc6310a9613b2c2ac6e330a961f60f08936b0f7251483b987983c2471ac3bc6370c2d61d61ea8358b0e745344af58378f6260dac38c21f210d61be10f97dcb0db03f4958586ba28e46bac34c3fb133244c4afe5867a7461ba2be5c1af0432227cbe5807eb0cb17f42e152f183be031c29392f0b0c7219c44e5861820a41a49c1481187c220441ed585f927a4deac2ec69b100d616e33386b30f96201ac2cc5e120c9615e30986030aae10bc07284ecb0ab178424f585389be510ac28c50b0ea12c1634e8b0487431a9c1d050bb8fba42ec7e856d98d125b62c27c7130ed961362dc85ad0b7e16cc9d182af09021ba2c25c2ad0dd13a567598e85065234c270ccebf06523a5257cd84b1c3209f457c584b84660a0c57c58499a8634ec2358c26b08f32247b6846b1eb1611636987d32721610e74b83351a8130760178c1cb0831a5c395583f8c6a10ac275583d9e723ae4c1dc32b1d1160e63128791226560de99692ccb06b0d14bb55833868e1d0c19e5831a76260be183858cb05b56645094f919fca1bec7c849298d9e24a2055c0ab01d960ae15581dab05315cc1b65827855a1bb2438c1af041d17be080887084031f5c0d483f50ba203fc0f185ef040160961a48a48b04716341a5834d146502d605a811eb04332940948c32b03f3fac06c581d88d653a2abac6472ae93ef60d88fbcaa7b0b6c347953c9c470b4c711538b8cce4e2ac0dd5dd16da2d843ce8b20a573170c7df92b8b03306cc0d78408b02f15143668ee8b02b5d14a358854b0271ad49d18fcd0886175c376504d8dd21b9c3f0904ca76b1a8426e855d259a10f27c0d3b51f023c943ab8f26a76b) (ReplayFast.packedGroup 6 0x27be2b884190bb255d22f6c5d90c6e162a08ecb97023a280c4f785ed13f6285c50989a90a625dc44a190ad2541285e5cb89a9142e272c4f7811d140617b44fd85cf0a6249bc3278947121245ec4f3893d0ae210642f195752ef6277a2f6c5ed0c9204745018b8f035e086c2ef95db2ada26c43e78a0b31ba27dc70ec79126f6453c8074b8f972e2e3c4d445ed972e26a450b89cb023a280c4f789c301fe17b44fd8e1d269e284a70ec5df140615c420c957525fa277c50598dd0fae52e44fb985f115917b62b884190a62173c2f68e1d07fa0fd44a38a1313be2424aba917b0bc6279a5cbc11d172e27eca2489ee972f04744f78b970a5e49bc5018a13273b1f4c40785cf2c152e5e08e8a030b9e285c4e589ef0a5e2e5c937864f128e24f4bbd89df043219ec33a874f31092e5e50189cb0d9e14bc32385cf0ae2106432a95851362251c4f3862112121124ad4846f13be55d42ec89f72ae647945058815172d4cee3c889f69c3b49bc3274a179c3a27bc08e8a17135251244fd852f273a4cec5054e1d93de047450b89a9289219ec50189fb0b9e025420b867514261d2c70e873f2ce2611c4f3539d9406173c30f864f128a42748a583cf13ad4cee4f7811d142e26a4a2489fb0a5e280c99d939d0b5e50d490c539d883215c4aba89df0fae4e72a24ca0329b227ac2ef821f30de4f3c9668e750a3e279c4fb95b314154a8640792a0a73b49bc9c852e1aade4eb4ac851dd83c64b8270ec9ef023a38744fd852f0cf6280c33a8a130e96203c39f928f1eca267c2ab90d1289227aa50bc11d171e285c50185710832177caba89b113be1f5c99d92fd1416637440689f70f2218b42e591b9904e42748ee4a17971e27bc299811d140627ec4d88a1723724cee36386cd2b12279a8dcc9df0fae18849c84a1793de14cc093867b0ae2106400f8675003255d42f1811f0e9e285a5c7c9ef0a6604745018a13101e1cfc947899f21a22e3cbb889fa971f27bc08e8a0314261cfc407928f133624244ce892112d246e44f389990cf619d43a581270c7a004400f89b103c23e7c4f580ed094a031c3158b8f126946e629985d10d9a11248dc52fd8c8e2054319918b160d49be31089b09f0f101c81d81bb2fa12e5e31c8b0696f7171c937459d81fe203c299959e8b37173429485e6823b27bc2cd811d0b3a26a45bd89c3035e60b44fd8531136e4c725bdc9fb0a620fd42f6411d8b3a17942cd89ef003e00644d489df2aee636c4e1811d04422e5a50bc743142d26e697e8afc936f2dec4db862d0c4e26e25bdc61f2c69169e17f816c8b3b166c4f7841713f6167450594c713ee159c2e3861b16f6279c73b958d0a3e27ac25294b326a660b45098943128e068c0d99207102a0f4c471891b0b4e277c1f889d70b423e1a5bdc9fb082e167450594c713ee186c99d8fdd215a4e745bd89c2a73b1794c6d81af13be43d4c16533b93f614a4a7689f6a36f185441b4b7ba5ba4cec4ef81b3305916764fd859d13d656344f385cd0a5246dc4e1861f25fa2dea8dbc61f101a17949ce4b7ba5ba0f344ef459d93f6187c25289b103c246dc5bd82192c46270c4a18fdd15f64b742ce89df15fa54ecabb51b7901a27ec2c991b72e252dee291861f101a17945bd89c3273b636c0d789df305a0fdc9ce4b7b894a187cb1189431fba2bec96e8b7b170f55dc4ef459b93de18f42cd89a929b2087cc3889eb1416129438989b1101a07845c390a913ed4d564eb908b14252e1e31485672d6d166e008801f0b36270c0d7821b136260b40f0880f26aa2e1c4f553558b36270c10d86432aee277c0d7982d07ee177431891f50cba279c28f873f089228544ce892126a9166e321957713be07dc07f94b90b36282c3199275160e147c40488152b3e284a2cdc6432aee277c07f94b9115e248445581e3101a63944f584a50a4e18a42cd58e5901a190cabb89df01fe52e42b884190c6214ccacf982d0b82601c7e858e38e7e0fdc3ec884cab3f22cc4d088af12421cfc1fe959f0a015b563ee96d4970f049c31e84b9094a18ac8e380c701da22745c38936ac6b188430d89aca70f06bcacc459b8c7a24d42cd9634a4fb4e1c7024a178ac649f250ac80f29ad26e620b8a17298e28524d6c4170022008c00f8019135a531c4dc58e1880e481a8efd37b0f22477c4bb58df8bb2162ac6ec62f2b154de63e99378b14b1764c52507983c2188483c579185525e42c6dc7e10c9206ecaed58d98c1a181c2e158d79bbe09ec6df4c838c06320ac6ac74316b93fde1798ff6b1a718dc86958d182c203c2abec0cf2af9633e34c904cb19b0b841a958cb8bba201ac64c449083e3e6ac63c2092cd5631616f8e1aaf2b0a94ba9534b8c3e5e549a558898a8e6222255c449089612aac61c89d238d355e2e486cd1aad46e697b91b8982f04ac60b54178152505ca015453873a586a4c4d2590f222622857c80f250a42bca295401a802094ac5fc7d70d9e62fac60cec51eda0cc46a258bf8a5e4e425eccbd92ef562f608a8750b17718e488e49b5901e26d2a6ac52f0e7e5352c5cc20f0c26438a580c0c71601371629f8dc4b16f154c7af58b58f6220eac59c5df1ce93e3640a8f8cb163127c24d842f205950a6224852b0e7e50a494743658f560d92ac1c80f2b0562be31997ccb15b3e5cc3658ab8a0e1d42c54c00b04a9))))) (q (q (q (ReplayFast.packedGroup 6 0x2da430091431036362a9b9c81515a1368640a8da115a148fe34d869921a545462e685410bcd3bfe7ee89432c81368640a88093136368459b881b0c024dd45b183cd16da4dcc8234da187ea2c2e585910e909f655c42788510e6e626c40d88150c2a1834300864716d207843108eff15a206bc9058217043203dc525923f16da173c8a88b630bb2411c6d085c3030a2d6c22381ef0a625bd4280523f902a282c503884f1036207430686010c8e17942e186bd1ffe144c34195ff256a2d6c4038b630a621e0c91f4effb1362054cab8b6907d6214440d8eff079a205440d81e10c022db42e7915116c6411c0e68df2b2af2144c4d881b102a18041f5913f22862b4477f83cd1b1707348238b63031a362a77fc369166e0d741fa8efe9b43185430696131b41362e3e383eb3036362ac4dc81516452586c4d8960b2ab0fe46e249618c422582ca9c2191be564ee2048f1a882318343238f1b3276081c104841091370f24800436382f200c444d83628823104479c8d3732a30cd47444411a0c21042ca7c207081165363e38f3ab29746948075935b26a3a12ca4c07f03b5651e35e8460b28b141c23050478bb2411aca1c1af04360842ca0c063282964fe9838e88a34318b4404860120ee42740f791a1104d5d6e80086a72eb564ae40093a31ac608acc95593d80965e3ac9dc8511e353a1e19483311d0d64e60eb81cd079a411a6f0c3cd06d1354e6f08d5306ea37c2684c5d70fba185430086470d7a3422755c335065634a4a188eaa96172c2c4795937903a3c6c1da88511d123ce4c1e8335058a02cc69b593585063852c14c57530514a7e2a584ad253e47b2c99c20902aa0882befc13501b5521634d97de871f52141c759318c1615bc2fe92ed1fe61214278592f851a3282c96c2c728d564ae34e8682b2530b9ca3559278d7e09ac009875296ff0a3ca95438f871e2dfac92c2a72f1d648e2b78575277d64860219748b23f05ac32d591d8ae615bc34c88010f91646e37a874eb22f01540978076ae6b0a54a9353099066645a21fc60b0ade17f4984843eac5300f42b8857501525cd2713c5a92c51333e76d8cd305a63a8a65bccb705aa0b641658e26996f32dc65f82c9199d32de16682d7196d64660ef880b220d645e34f9738b213199c334874caaab006400f811a8a1308247ce8209081208240a99555321208842ef8509228206ccc6c9910a25f17248974b7596ea14fc29d8a5296eb293c2a38b74b213644c10481532aaa191411099090bbe196c2ff8601322a21542899806b22b16f4429851499e364546788f53098a3d5a287c6450b66143c30b5915b22a3d8c2618cfeb22b13042638cf6b2270824207591188125a8c207590fa29e0882822c74d20be4112c86c6990f91642eaa18078b21318342da85fd02a6082411085df10aa450432d5907a0ca1b92c82c46313093e767ce8408b20718c431994cab20300a409b8076a0631f9481858ff88ce4b42c7ec61f2311617617d8356a5e710f4979985cb1973f0c97d56e78f225b9aac7c34d2b1d109e2358426b10f02a40a5850b310d1e8601c87a08b6317042d8553d806654f2bcdc02f2f3549ae310926a91c314f447055ef869257ba968c03b25a154260149508b05b0b9cc1658c78166631a03dc62300f523be1fb88eeb02b1fa4c0a57e18d1a5f82420c68f10815d4616a975096f718745bd44298d2a10a280ac2eb2029614e3ee98caaf2b1bd486c48c1875a230260ec06d1839553e0a5985284c30a6caa741bd837a098274cce9902395226a44811cad770104bca557b85ea55eaa41c303290502e605c96ba9f5f18d47d751e1a3c20472860c53321815a0e31e9682abe31494af855ef820257ba388c5250e212afe2ec8abe9cb314fc72c4e6d8a7e39b2b58c1012d61467e2e5919eae2f1734b8b426181120982214c03b085163ee42291232fdd63e60e982b2a0d341a48e354a38ee2528c9a958f7a6e24b72208c41104de402e033900a937318844dc547f8a7a51fac7ac1df2e4163ce0d7808b042563c60d492cab1df00f457a58ed854e5d4a968c69525a208e2c75cf6b1cce0a0c64358e980960e5412658e78d1e3122c72d8e52772600ac72c033098a04b406a58db870e06047f14e6b86e20dd473550fd8c6a43f2932d2651df9627e2af865f0ac560b61c7982cb0bf19a4c4f4d9d9b3a35aac16c24f049a19a49c74ddd8d1e539a6edcddd1bb61d6c3af8e009bb7376c3ab8dd8afa333dc7b182db1cbd5c4e0a88a2cad6f38346ff87591c1559c65688acb0f222b3aab2d72d0c6247d4ab251918cd64642ab3c6212acd58d644e91a8ac17189c061818b03d954ee33d866d2a75576e2d79218ab1f031409f434b8d9e0d2c3b85589aade0e64ac85429923e266ca14553bab1e54ecac452958a664a52ad9c1df03f9548620187d92a424672acfc64f25d2485aac9d2e926a556362e692fcab17178424e52b182164ac2abcc6352af1562620b841b0ab218c42764dc38c42077c29880ff084257ec6e155858bc6105c20c84970932026cac95573830a1e0ca1a553b81ce1cb2a76d08d105152e63c891b8a893178caba54358c5a273c9a7c8a7132642da97ed44725d24c3a2fcc80d0c7a12942fc526f9cce33fc1678ec6a2f708749e6514f8bbe4a725cbd08d1a412e3e75c8ee1059a3cda50bc6352b15) (q (ReplayFast.packedGroup 6 0x164631b8590a07f0afc15e866931513a9e9f290d285930b2416a8cd09c4765e471b4ccb8dea40fa65ccea719720b6c7114cb999720b44665597ba7461baacbccea9059e3372cbbcef905b63372a31c00b28c5330e6618e37059638a2418c8311f2165bec14996ea163078c85892dcb2eb1a9c99c59739fca413c15e5971808209322fdc5fb0c0e20dacb7d8db0c2d65b60628930b2d70cfc09d812f192d380619f946f05ae0b5467f4df79c0237dc2338dfca0e341c4bb855dbabb639d2cb4c6310cc1659e830952aa2ff1d0c8bf5965820257b2c21d8431ec9526600d9498a7cf185430193e6903f18d432481e701c212c4cac86170e521c8440f50178ce6405a8d9c6392365658e2e791daa20f203c88348f583c223d2cb0c7dd0822215acafc61110a21472caec5570e5213ba944c7290c724a22834d0692339656e3c198f6adab1044b6a59598c6a47dacabc5e323f165362a8874e8bef14fc38985f6b297184c30180e50a9a0454276804302dd432e25690ca9b83221c4468fdd129237040fc5939a54a461c3b54ea7996e38c475382cf19b14a6e06388a5122e4a6c8e358e58d9a15143b848ff8d1a342c47f871a9f0b0b6cc7246e18dc23e12c9bc3f307f22b0ac9ac72309e529e646a8a78ad2718dcb4953958ef62302928c62d24a13ec6ac891172079343e7d89394823f016c2858151023d342e34680350849047e059811e984330846408d0f025e375a610cd0b026604ec6104d0b986604c46854c399bae30e409a8cacb2571a2c1418c48b137015c13a8076aa83199caa057f78f461e02badc63909e15bee0a49402abff175c22155938c6a4472a40c6332b6950262eb85c2a0271acc37a874d10a62144a79869b2812083480995eb0162185c4b894a12995502634d8fcd0b861b942eb84432dae57ac1058970a7d718d48f6538d8d3a0a8c37453738b86404e0309012a69f1a7415186e6a56b151c6ff51ff8c7213b28f5c5e1093146d641e863901d9458e14894ea8bef17d42fb91ff099d44b6a1f8c76a1bf0784b8e47c18f82437a85ec1e10c5a5bec80750a39e36520478348e586ba2392835cee1208f34dc7d5c31d1d1123961f9825911c93e5607384f09b4f078483581049aa7073c49f4d09abea403a585c3f3231d226e29d8fab2795213e8b197f7130d20263768f328f6b0c6470644119012104444d85e50fba20541f58b0b109e078440d881d0c1a18043238d092c1a0f341b48b3313be428c59887b50d063e54c6c83d5300e070c6a989d71b4d3e563ee86b708ae201c59587830b9a42e2684d0470821275e1d0975a9013104444d881507d62c2c4278809109e226c20889d70bca180432d851f1fa244fc3ee881507d62c2c0f0881b103a183432383f1079a5f941b483f32c1a2b0c4ef9807039a071cc9585071a122cbc5988dfb2c69202640489d78c025f3489f8a31214a23ce1e68a3c9013078440d89d71156202447988ed114a261c4e791c7225a3e541d183691e0d3e56300913f0bca3e52404c5e50c02196c28f913f03c22024887960d217a22741e687dd0c1a180432389df158607ec92081a30b322cbc2e191eb08b62cc43da90e6a25b0dd480750bd9012443c300913f0bca07848e38f95879a2b0c59695b328f644b24ebc1e10c5a202483b9131213a652c7ca44119136179458581e10c02104489f97cd079a2b0451d8b1525ba06a44559077238e2c647cf947b162e477458d4411913620541f58df3217a275c20483f10bca1f742084c55b26a31524ebc89b102a0fac58f8df313a6275c2f287dd0c2a183430086472fca1cdc8da8219035e085c51d85c301ee144c22386bd1ffe2c6c87392b50a622c74ac98500a36b20541f590bd162a502456050bd879a226a851c5c723d5411e40d83a306d220541f590bc9e0b5f148da489b901220544278b0b21463c1440d8601208e1764b2b889a9e0b606c7828b21224a2c7a782cf0524be171c2e58b669e0b2d7c8af8b609137180440488151036213c58583eb21463c140f0862d208e06140f79077128a4dcc9a7878321a664e43c1889b27194d3e4278b0b102a18b40f086011036411c0c2934f03dd3c161b493eb30361f1c78295ff224a2c7cb7ac35d166557fe590835d16694fae1b481e10c5a411c0c281ef20ee25149b990bd1666457c59a537396425c6c58f50a3902a0fac585884f03c218b440d8601227e450c85190bf208e06140f788a713264dcc8a58acf214a2cd29b9c601102a206cc9c50bfb0366532851c6010bbe196c28f97cd03c218b451d90a31632471c38980c72bcd428e30097cd147644fc56085df0cb6152c9f58b1a8f6b175c3da4f0388ae601a3dad23f0f6a201a755c3271b7d36868c4864e96172a244278b0b15461e4c40a83eb103618046d09657208e65326d0c815109e0fac5858da115122a8c3c985d93299368654488151b420d7454a81b30fd20fac3068647079240841e083f1326d37860c290be9b430fac7834b0b9616206c6f04b0b951220541f583cd1615362e0e68d62961742f454a48f186ba428a427c815154a626c40a83eb1616213c40d881d101253f41b48b3706ba3c0c6c583f11f2a3aac47890f10749362ec4d8815109e2c2c40d81af0c2a180410897e51b152c2e427989b26e6368440a88092fca0f341f88b0b166d368640a8da13136) (ReplayFast.packedGroup 6 0x20344f88a450692419c59883f313ea2d2c29f80c72796412c4c38991131e0614476888f12d202d41f0924f00da0cc409e49f58c6247d432e8b3f0a3e152c36685ef16a927c640681e10c5a5364ad68b4b16aa149419ed6832795030eaf0988d148a077c5b1862d13ea27c440683f9020a61846d388ab115e030c05f90772262427446983e1201e0d8c15c878f067957865b18b5f339e1c2a72cce592bc25a928bfc34922fd46b63b7896312ca246c84e91ad09fd353e2f8840703761fa42aa8659207653f430a8d4f31b166fe30e97098a764e727dac99d12d23ed22fac62b2e4217d4b5256d18bc6025cb6855e78d8e655aa1ed43d061153b6b848174a647434498d504b83c218ac38995e703e52336407862b20961c4ca7648c7819e1c5c15b834305ba231c46688ed122e4c8ccdf59cf8b9e226ac40c0093101672e2028dc4afbb031c31584a510ce5f72c61c3ff1b895a0642398c2926b26644ce893512425a02b41c9870e865a0ace3c7dd336b52fc95d58fb81e233b2c56c34928ff031ca3f4fb58e823ed2c34c51d2f3b17fc308883aae570784b955377a38e4ddc44e53118b3a4c42296c0ff089214b43e6577590163682b4ad86d1f2e5a52bb3d8ad24655be61fe92a1ac12211c8d38999113a261c8988362a31b1b3439f918d254120ae8ab96f910555d8e2959296a327464c0a15647930e455a882c73f31f542be0f0862d109d38bea35974525f136863169157229a5c824cac80f30d2248a472c6cd0bdf11241a485ee912f1514b23473d9fc63cea387c61f101a3682385c361153d119604b84648be366b49634361912e0d842f8894b079a673a2f8cb6507f618841e690ae86c3225c5a58361166206bc310858d3112291410c910532fe0d0c2f88b1d07a62d842e797628be30adc1b7835d07d25dd47518eb106ce055cbe44361912e2d2c59881e10c4227c44fa88e5148a4e044a18945119e23b483b909d0be22d8c0f881ef101a20a406180bf0e1e1c2c19ec80d07e60d248c7910f06c20d7cbec88931276217c39e825d01f60cf22f8c8e5148a2cc44ca87292ece38bc5b044518be2204c91a81ab08a224ca717c6212b522b9c31c9381129225a44a3893d128a41dc0f081f1017a38bc1e78b1ca1631e0cbcb4e2f86921f5c2a390b122162d547178b3eaecf205452283d322ea2c74b2e834906ba61d476948e5966226540f086212ece2d8c40688e516c2173c9c28b1d220a5d8e3278947127a5decbb151058a8214bc59f910516a923961e983d5163a2394573576784321ca4b3d8b550a5e5d9c5b085cf0fae193c4a3893d2ef62b9cbb0910b167d5d9e40a83d307aa2c448ba8b1d15ce59741ae979c932b27dc4f981af0c42671c5b2880f211643d43ec8b1d133e52c48688b3f270229140738219113e407404b85570332064c4ca816ea70318849c0536f8f06476a858c35d07e6173c29881010c9e250c47188ed123644641d283db0b460cac2804897912e0f345a58b6112b2251c49e89431fba173c56583f93369225e59899cb112e2b2c5b192dd101a4dbc8ab48979662674c1b781e10c422b2c5b1976725ba06a440688ab1fba4b2c85890772262250c0f8918f0ca600c405197d90a8e225ace9cacb163a42945b159cbb3962cc4b028acb335e2d82ce7c3c5339d6746300861109d9673e58e8b6327822d82ce6c3d30821672e56599c9a3aa2d92ce3c3f716c94fd62a393f525b932e615b8cb8b38b0784b9059c387f267064a1894511da41dc84e8362a15f2d948578b60b37f0fccafe59bd8bd6194acddc3d33373104497c59b782164bbacdad5b315fa03dc08585a516aa1fe47d286cd167d66ce70899b185865142cd7d3f712b11ce60748738b35b185481d59ab928a5902cd4c7dd10b9472606f91c8b34f137c18853f7a7ee250a98ec547263926d61fe81e3136966960ef986cb2af025ccab51998436466489f436383c2463c316900f139e4e0c8d28362afff5374a1452f19e5e391c16d8ce48fdb4bc483087ecae8317443669740a65318bc2e99329247e3ec2855c80b29da42aa264c73f101618a438984a52ffe243c4c384c8942b0ff450a59a38ba6508cb778fb08a1f1d0cadb40b58bbe086c0d781da80cb01942d986170a1e02d2771cee304123492cd0d56f09be48a2ccfd3b1060e2b52bc7c0472f1d667663b8e4d05063ccaccdcced1e6e0b4c75c5999a0fa20e2ccbd98528b166563eb9390afd317640e797e89da30ddc76859939c1e0ddc6ae53abac3e4eac41c58d7b1ae3812cc8cee1199b333475c598fb31e3a3c18a8e6eb31f0c4c18d8ebab31b0ca47104d27b31a3aa469383291cf5663669b998b862e3ae2cc4c4190836145408e555d854e55629c7c0ad05863f1c41e512fa71e094275acb090d052c4e311912e961f2544ba2883c961318dc40b87a9107523ee47d8b13161e14d45844ccf803a5572666c2cb19d92f565ea8bcd05962e32166cccf059a33341658ce6999b3ad4166c2d9059a3332cc3cdd11bbe0c5c68959858036003407958778ade61daaf2c6730fd65792ba1d7431bbd660e00780210341660600a800903413ece0c686271f6646026e6c537083e133265cc25f1b9932de65b8cb8b2f30784cbc597f857a5694cbec0b7041d65e63e9880f056e0fec21191cab153173c32753e58bb218dc91293e531a5))) (q (q (ReplayFast.packedGroup 6 0x26647dc9181259a2d8a847c3cd34b242cc10d83fb211e4b345b050b3843669541f890b3227d6966d1a83cd16dd68d65b8821b346a26444979181259a2d92d2bda51163e2ccc8458b6ab4ab1e4c8995a51b4a2694e5618ad321162b02d28c40b1b4d693ebc88c76b49b1c4c5a751338c5a44cad25c0c715c569260db9612b27f3ce4c9f8d3691bb1e0c3c8916b018521ae43588dcb01b3b4c1b88e36a387603429991c2b48f15e40615a45823a045474c439b88ee170a01cc03907355bc604596f0b48741dcce2546181e218d4a305a41aca239ead1fd01d032a40b2d1ec399203968ee4c2831086ff0dfc91e55d18ade592cae885c2b4733a041898eacb46f48fc37342b990260ae41f056cf817a1b1ccac96ceb46b18b48a55a33a1c23fd2d18c80b22ad68be0679a2cb457096cd155a2d8e2e0b72d15c1ab075568a6313862b1695689e283874ea53f642494f52798a564632618d279186202d28a6c715229a3232472c53311c94cd69998555266a62c2d12c7c707d63ceabb3d767227d688e2e9947b02396886309932aa58b4b14ab75a1f895a471495358f3843263caa9ac5272a69618e3149862916b09d445a59358c7264d2caec0e732b9109e34484269f0b02847c2592b82ae4f8a2d8c5b70b61219e2938866b1eb00b4c954d0b898e342abfbc7db2fed63be0a298eeac070e2cb0158c7829a631ac4ec2f731395f8601797e0aea31a2cba850fd8bb243f2439c04910e560860ab91408f1b104c3c644ab882a12aac09c66730255fe65fd97f8aacb1564ab250239002408abc9c2712f250236116808c9bdf37bc41c4af980da2be2646c62d31e9305e6469821025e305ad0ec39322d5686e816849eb4333de4411439fa2fa0e7c86e5a17825630a2d0acd37063a3b82238c6cd0ba211c2d09d23f2cdd6846b799428a5c348949705a0f81ee0cead06c391072640f2d05c18517693a4e455891d1d2568262e990f88e771cec4555a0788c2681600981e8b4071d0c62d5a01a47a6522cffc5d9033a45acca4838524795c8e27b81012e45471632287eb238967f6a029437061565260d78219113e6522cfdc3c533bd3dfe0d782191efd66ae75483271cf5640e129830eb0cf0454b465835876e619a47ac62d11e95a7610f969caf671f742ee94bf32054c7ea6391af0f62175c2b786470fba4becb9f880707aa070c7e690c6a4bb29148148360a1fb066c87e50eb8ed649744b285f321d54b2e98f92cb20ee1664cd5424b84960c2a7c7d7b31f1d3ea620e8fa8a7c31d14c1a52e98a464ba49f0571d8866163a2fbc0c70bee5c72938c60303ba49c2974d2e90ca567e6027849ab3ef0ca475c59f586523a22cf9c517023956563949594aae745f4ab990dca94b1c84a524ffb9ff61cb2cf8d7670cb943ce30190f296f71e0c5bd4d0f818e343acf7c5fd0c1613cacf6c60f042d61b629c807328f9343e68781eaa64f18e49935193a3266712bb7c5332b1e1cfcbb78886a1b718e486d5811b02261b294fc631253d67ae2a59248afeb170c83097f4a4a3063492859e986b2377acf3c3d307d55c562ac9714a11f189c3ce908f26c1679634b8d58b3c7063484259e1835e086444f820f0c06079441d883700fe0bec0b652518f3a4942cefc41120756776c5391c69b9f215c1f88dceb3b70404ac759d987ce4fa2a78c72729e1675e10d8df2a2eb1ef439191748f9b042c224852b0f9966de29599b6b3ab1c4caf859d38c62152c8f6540f822a503c87159cf880e06ec10a59bfa4321c7c89557dd8a4e5f726bfc03d1afe03b28dad1b5061d65f63a993f932f960d60809834b2cb074c6f9570586125e3c1864651802a06b4328509fa13e5c1297ec67325f9650e12c8e7ab0f7439c97c5861a0c2400abd7c60f041d5d9e301820eadcb420c30693a2ad0705a4277514da29a2092af0c10129a555ae1e89083290350cc37454698bc2201a97ec6790e9d49163949174a467045490d5113822a444a8c1c6d10ee1419e3a1959ca097129408587cd0b464aaa6e7c10b1b9d369e89f86033285350e10d85df080e42cc96398852dca46c43078fff2ae9030e0618b60926b1294292862b0e8218fc0f08923101e24d269cc631227d27d61e48358911f177ca3d470b8c62353c32e413d84b2460cbbd406b822201aa061c0c3027a2d943e9870b0bbe18cc4478a451a7227d45a583fb2466225c4ce8b3f12425204cb28b549a73086c56589f183be263e2029766911f177ca6c821f23622d2c32e8b3f0aa649145aa470b827a2d945af99bf0e1504f6061813d0bbe55b410d821f159629140ef888f32aa2d2a447cacb148a03f494e8633102a1554a3d8b3f1f1a2d5409086cd0e8614b46a187e910a664dc69c413d81862d7c385813d111e29142e7987b288d223e0d7870b0b9e511c4a3893d1286246c29d881513ee27cc10c888f16621f5c463977b0b1a2b9c1a8898f16aa0454ab5855122122cfa4c7c351012a08640d7870b288e250c48d89f713e61d0caf692fd01ee2cfc107816d079e5ebc0f295d4911f101c95982150e6e03dc08a93e116a904f656585cf288e250c7ee91e7166214ec31083f9137216941e4946915cd030eaf080c3159606bc10d813d16ca44fcc0486030c62650c1078b4b07e203dcae08b552b5a153c5228897167d04f6af080c31596086c2ef8b6303c2) (ReplayFast.packedGroup 6 0x177c87f82c707de4b8487e85811c9a031467684e501d63cdc05697ec8b0368445254143903e021c163888916061604843927530e2086c28f8a3115822b2c0628627031a07ac44e88a11146246c495888d122a25a41a68143105603c45638cdd0e2e3734ad7835b158a5ca4564482b8aaa152c5628ac90b92112439f857d08d64bda2c0cb03058e0fbc4158ac115a22b2c316880b26c21e744af818d0b2e17244c38991158a42b449788450b021cdc20e873f15925ad4b948fa3121a024404b997106b649dc3988cba90570b1c1f785dd10560f34a6c94892b5a1cc46f88fef019e333c6734fef96a22c645a58b49165a202c846895e90570b1c1f7882b1f5f03c4834873119ce37c638a871716a120ae10d85dd0c625c3c32e851f079a20aa6d0c0f120d233b2581d837058e0fbc5818ad1101642a4163821f14620314c7d8ad10c5e15bc32182c71f5e3682581c62f04363f42415c21b035e2c0c942880d10561cfc58d908b165d2c0e5258a4310162c0cb234da18e2a36840ee8ffb1e6d2226043881f1be22224c59821b043e2b045678a3132da2b2a6f8c889058e0fbcc0d87c71fde37c2667cccf330a665cca45069818a033c5204fef84362b045678ad12b362b2a444c8892599323665d93b12dde3fba50aca4914865ffc51f48898bbe0b1c10d821f159e28c4062888931f626d616383e8911328c47cf947b158a2b241a69278903f021c40f89b516d51fee0ef80ff2b1e221c44487fb20ee17a4b9049b583be26d46468a15306e49d4c388b650a3e293431381f1114622341a04a15991a26d459281df16e218b450a8b65031a07cc4538993289d28565b8862f142a3f42646c0c5019e2934a6c8b52942b087c5268c8d114e264cb508783265926d659282c716de623452680c5136a0fa49e28b390366177c5b7988d03be51745b2862f0ade284c507864334262d1c8b996dd21ee518467649b5964a62345268b710f26453240fcb2516d62b4c10d881f210e6964d28481f95a6462cd1a8b6e810f26d40438b1f16d641a440f8b5f03be58d240fca15235e06145b5881f220f077c2019129113a4612834c087136a2d9c5b587d30b1a285458f90692cfe25acac192130c562d34b3d9768a0d3021c5b58a4726da2d9a50acb1f16d228545b38b6b2402207a7ccc847130d2856b2a8b6a936b021c50a89b48807100c7cc4a158b1a41a41e69347220e41fc50a90ed0bbe077cb4d8e74a0ff2c84c468a3a942b18ccb76987314922d3c8d8969d16862d6483f9123142961ce0ef988d1482582440783fd0c56266489883df242758244cd893d133241dc0ef9213234a4a8ab76d4d914921f4cb04899b127a442c7cf8a3ea20f077c883569b843e517452456818ade6862834d34720d25a048d38b14ad03077cc1b908b166258d64239634a0d341a458a8b2103525a6a834d3472dda5a0406181df28ba46a48348b34addb422cbb5568183be0ff494a98e32dda61cc8459681165961ce394908b16562cbc2aa91caa68f4d1c1e68b6f03be6234526987333ba2d4ac39d8731f3e2d1ac39cb6f311a29342ef947b11ca2d729a3cb2503be2ce4c39983716ca4d1c8d4587396722c949e28b6e936b26d40435069a25222724dac9b516462c948349695a4020f3458a5069964a2c8c0ef8b21311a5a5451d49b5936a0f34834586d83be4b0c8838a4ab07f0d3cc3650c1a1822912961c21f215141a64da906925862db4c468a4b307e672c5a8583f96da177ca3d8f9f16b623945a252c3b422606cd12459f8b3e2272876cb61311a2912834c3cd0bbe2dc43168b6f311a29342fb8b5328f63e7cd2b8b5c936b61cc4da85dd20d24b0c876983e936b61cc4da9284b423211cbb649b587fa69544da8b34b0e72dc48528b38b07f480451e94d9043e4f3ca3b8b2d16565f1c597506983be43b459b840320d24a545a8947b16b54b0e59b8a4b29b2087c9e7947716a22d149618b5aaed72cd4c468a3ca1db077c31690ed0bbe16742fb8b2f28f62cb2860c79d30e646a22cec59d0e7e4b7c86085a5124226749525655880a6952ab8c3171a6d50a68458b32a31b147c2e985550a9646328e5c4ad307d463651f9a111485423e744831d06260c7c69b8eb919ef4fe479c47e58a9e11547d397d319ed132629284c8810f021c847918d0fca207e1e68b328fcb2dac8458b1e837b0d1cbb54087a11e46342c68b1f159a2d9c0f0808728ba2d7a043cb1f0c6e17642b78b6b21162ccc40781e116ce1f4c0d7864913f627e41fd91cb1332266c898893d07c20ad48858b4122e60144b6e90f7010e2d3449a8b572c261f94b2a8683106e12cc3c198772d7a079c0f28ae9004a04640de4087a2e643dc31b80510ade1ca4922917d08561ea40ca881f0d06021cab885490ea14636d2d918b079a694a239c6cd0ba215143e99105285211248c68909025e11cad09c56f0c86118c3669a131e65696e319918b15a62b3c3e981e1239626644cd9077127a442c56291b11462471c7cf8ac6afff1f4c36697feb4af23945a3495f8f3a257a942d2851645638e8458b34a50b422c59b50b39586422c569508da11a638a847da57211e2da458f8b6b07f669541e68b66a11f423c5608b23164a0fec10d83cd164244cc966981aa11f423c5688ad307f669541e68acea11f086cd2c83cd211e2db440783fb250a)) (q (ReplayFast.packedGroup 6 0x3cb40518d3734ae3ae270dc6a305ee386ad30c0a134b5697e16f928ab4bb5d4445e8883204e1d7c69b8f3902a24f8a997c0350272130c99780dab4b704b4d0843bf97ea2fdc1958e89065e0a54801952d1e360efc8305a59b256540cb4a581f806a607c2125a578926047c7999a538eae3ce2d28c28510ee1d7c03b99171e72015c69b90e91d11693e2318c77026a5da479b841d093668d6bba8e071d715dd61898e89062e1ae414890031a6d5da601a82d9098e342c7f580daaa2733b47708135006a3934708827f04725e8445e80052a25574e17b963518ee10742318f2d0936689c151980f0d2258ccae987b31e75412651b864b20923cccc7a88bd11065b9c69b992b29c637cc79c8eb90a125dd2824d635146e192c5fa8bf70d2e354475c976901a2220445c94e704e209d474490490d7216c43ff93a4aed3049c09485611a6e142c8219768b44f04dc26194e8b1c7393463b8035098e342c16d92d1120a667413a88851d125b9c8218d36aa67054404e46eb9c9a1a5401a82392ea208f413882731e663a2434b95330d721bac1d78801273d532667680351dc228dc3258e4d1c22689c45e8883204e34dcc7194c91e59638e09c98e301b5689e11c975104e209cc7998e890d2e440ad12c1671be554061479500a3f71acc15491fa83eb33b40148ee1026a3934708827f0d2a07d406d42619e5a00a409a8a370c960b6426380db11023fa46e3875b1e663ce42ae850b1a6e0c741908e8904c23c6ad0cc00532011cf66c68e4d074e08ec1b7873d2f75293e29d8a4eb423119cd085a1382d21592d08c4c30d1253a2c0ec685098e6072b1ac0a3014258d475c59b5b0da3cb2cd0c64b0aca3cb409b84c5149f150452759978d424af2cc2c46d08d23ccc3cf8f22b2e30c5ccb6cd37327f051c6f9593b82ca37cac7dc3251e71638e26284c31e6e628c79158d182b237cac63c72f0df65142c59c1611be561ce1988f38b0db05ac6f9586399d63ae2c1dd8c706463c6ac08c0bd1e6e0c44263969aafdb13142638f2d090e3c8abbac32f1e355dbe17b999caed360ec79c576798ee3934cce82750d2e3564744572984ee3ccab6bc4c52dad5c8679c811f1a6d5be675c82a1052a0c3c744943f2ddb0ca469b56e7814204a406856d7826e2892b50c3af273d5a6e7fa8f22ad2b67d469b567f869228c2b2ac2a105464d82b23cb3304b22ba2b1ad4e31a6d58b62858fcaabeb0d1c57455af8a1237caacdcb4d16be107c5a05583948e0d3c574553981da02b4cc554cd863e3a2251bca3733ae2a82a5ccaa707ee2a52a27ce8928530cd479c538382022a729b6c3f315294d86bdc8f32a68f18ccb0b532d85ca461297bc34914414b8679c8ab58e822ad2961c1af2ecd1c0e381943096ef53345bb853716f14a1629b8a56a5070c6475c5213a42603f40858a42a42728c40808ac8a31b0adc2c64de1827204cc09d8de0a30b0cc475c514d84f609cc13c8f33349e3932896ca6114be107c53251298a1234da891c3311a6d2ad63a18ab4a20f0b3c67650edaa063a22860c313062e0c64c9f50bf8df6573c827d04f058928de51b90bea0bb417430b50bf881e3c6c854c3fb154d28de51b88151542177c319929d215220f2855ca2101fe2a72854cbf521565a8caba86bd215142aec9b993aa023424c9034fefabde298a51bca3715413e766738b68946f28dc10f8fee946f37cc5528a9b144228dc3898f37202258ec2ef8bf50a7e3cb432b8f9d1e3664dcaba962d21531bd4d134f9d8e263cdc7ce92bb0d3e5bbc79d908d95461e4454f4ab3b0c62aca83fc7912be940463ee85dd33693fbe9e792cd15362a9454f8a990e26107c79b96d71e4528de52e8a9b154a28dc5534faf8c5234827d1cac70e262b427ccc2971d113a9e1fe8b709c132d4c1fe8ac69bc334dc8968cec9b431d045174d89ab9e4042675c3191e71339e3898b4c999f1f4c40594b8998b18ac3168b50991b2db403e8ad0960754e45634a379f324f2a50ad383217a285444e8791108e2b3a50acb612df22b2a4daca31018e2b1a4afc2c7107e3f1c7244889858e0d5a422c2c725c2174c3179229259a43e40b0816b103d20ae13c8e20903f0b1c64645eba44a3a9a2cfc7830b03061489343ef84b23312075c40525064ac2043c0eb163e207c04383ef079a50a21f7d97916cd050e70496e681d7207c04382c7028603ac2c0908724ea0fbcc6898710b3d0fbe93a851f0bba43e42a5983707de28ec58d80ff2edd0fbe1f78a45031a441c47943ef87de1fec1e68b2e8b0303ac2c086332f9a0b1c078859fa0d20fa4676458181d61604a6c81df0186189c2f5907f018a167c0f845eb818618cc0ef85eb0bbe030c0ef91f52e1e197428f8a1528ba1fec5ac45ebb0225a6a2c0da0901d616045248633231a453a2c0c5d31cea03144da8ced1bc266821f7c1df2252100c44e85eb2e4103ae16380eb0b021cc46f8882b07de5a5459143ef858e0fbc1e6884516c62d440c680cf1b12665c6734845b452077c4058829215626444528b31165a0634a2a482b858e0fbc96182c71f5d1606a6c80eb03be16044158a3b2182292a415c1df10565dd4591482b83be5dd4c088b628b036844c3640eb858e0fbc0758127311a536410f907f16da2d3c96680cf30361f1c8768ceb332e28da075c2c707de368416383ef217e) (ReplayFast.packedGroup 6 0x9fc016812b10e633b470895131e461214799975134a222f44409a6a90e73b84726827f005a052c69b991710ea22dc4398f3331ea1d7c1639a8128a121ce7708e4d04fe21ccd3f8f23058e08e2260c4c11e5a1c6651b87190a8228da39ecf2d18ee661451b87198a762aa2260c48f18ee3b84726802d025613046768e110e323ccc50d97508e3304ac24784c11c2233b463b8ee11c9a09fc0168697143608e47918985222e003439e44c1824e31dc7708e4d04fe665c0a58f231a6e01542608f332f726a0c16397a089833b84d3f82f13315123e63b8ee11c9a28dc325848f19da384409a8a250e32118ca898f23098214ec79644c188c612142604719946e28943258a230a6a1594796448f9dc231dc0958a3701e20b1c24784630e323cb46f0853b14491c667268ee10c96631c260cf3334f263d2247cee118ee28dcb188f2d1bc26614511412bb2ca3cdc2478f2d34ea31dc38c902508c6123c79684c119da3cdcb6b812b0d3a0a8c4d18f2320021d6479c83d3200d268e3469a27014234dc43ec1531be51c6679b84c119da123c79684c5146e1504554448fb2ca04acc3694df098233b463b802902563cdcb4d8463091e34dc09489a3144a131c79196f904e23f9c80082c705be0e541c096e71d723634783887d02f21c62b7cc029295e21d443f87172dcd123e79b848f1e6604ac51b864b34cd5a6e51b96318c961592247d4df18ee04ac2608ced1e6e28dc5fa8bf70546668423e848f1be6601c0e387ff1609537e2608ced18ee04ac79b8a37204a61b4cd05025825613046768f3708c66994c718f2282573cdc770812b14e31d9c7964261863a34da095c12b04c2689463b42618a3e04ac09384c119da3cdc77082d914e2098423197691e46121479982851aff1e7cd378d3684c313046768f3704c25a6a538cced00523cdc77082d91c9a09fcc018a1b917a220cb738d370f3f05546f9412b9dc213046768f3702563cb46f084c5144904ae3cf8c771dc213046768f37146e192c50d831129be3c8c095856494371e7c63b84c119da3cdc77082d9146e192c53f97ed0ac91e7e2608ced1e6e3b8416c81352dae289450e8f2d098e604479184850a631d9479944c19e6e28dc3cf853102c605240ad8f2d1a6e31dc50d94ab05ea55ec75c8f3308da0ca4744828b1fce3c8c24d84c11551286e7269025058e0b4475c80ad1fc21d6479c45318f3e3cdc51b864b01e20b8c17a8eb91c9a54e4a1f803d2df203b46bf80af2c623cb450d85311e6609dc87698728a633cb451b94ad09023c8c28b84c1155a14c45124a1b943614f4538553981e20bd472682c70c9631dc812802d1e5a16c46ee88bd10f254e469b80550aca118c03c553981e20b8c75c992b1e720cac7449043351d1e7e3cf98d10f3e50fc69b803d2a723b823cfcee10f3e52ac0238eb932e262cad45d1632c3962ced4680ec8f3f31dc7708f371c9a00b413f82d71bba22f44818879351662cc770879f08c665b6c8b996cb51731dc79b8ee11c9a0b5c13f8ddd117a21e4481802d146e192c0788309015a03b40248f232fc23cb4d458f3927c6159469b8463322d6a2e18f83251d1234dcd459a8f8eae3ccad45c29b2fc561cec398d36ac3b0c4c74440ef9dc200f40ae9a8b2c3a03bc75c9a8d815255c2d45c64b02ba0bc475c83191e724f8cab85a898d2e3cb49679a878ec23ce2d42c27f2f420154cb65a839c9a31dc02a8ee104fe3c8cbdc97a128a21d7cd40d0631e7169fe34b872f259e1becd3ed1851e7169ee1da8f1ab4f309fc01688bd10f2645c3af8d3727c63ce2d3bd65b1a6d631e7268ee10d2e69dc16398c6b4ef21cc79186950c961594231827f005a539c45e8879322e34dc9f18f3906320b0c75c595f877a170ab18c03d02b658c475c995f1e666964d29595f8926684aa9fc03d02ba54fac67c4c125a1293e2a38a4eafaf1d8c796479f9dc23cdc79697e11e461e7c95ec7691e6525ce4b9861732be1d322d8ce4d18ee2fd45fb8271333a09d474485610aca1ae4beb85b108aa69dc2e150259c9a31dc5fa8bf70a3e633c7918049257a09c4cce82750f3e122423c8e892b861ae42d8902534ef0ef4b2852bd8a3e31dc0168ddd117a21e42a392bd0d3669d63b18f32a57b012463b92bd088a118c2ea807700a6015402b8d371d12410c85096fab19f39343478c77005a2fd45fb846909825f84968890304e2667413a88bd1d1208f435c85b12aa609ac1d78069319e4e7ad39c317062634dc744828f29d569c6068853d01b16866014888310f268640685a6f80525b9cb539916b13739346768c7700521a8420b846334da626c09b8f2d209212143458f32b4db39341678d511d71626e67696351c9a00a40688881117221dcc7a8f3334da34dc821989b1d1169b66a88eb91c9a33b4a57833104e209d479c8e89200e1acc967822d194236cc8225a6598ee00a42318e4d05b66994770813504fe377445e888334d721e40689a69800a01dad32ce4d05b631dc0148a370c96699479684851e6663d445e88832dce34dcd33d92b34a5699672682db0d1e31dc0148bf517ee04dc262875901b63ce444088b9189209c4cce82750d36401c3598e890b621ffc7e65a639d72698c69b815119d74f8c6755a63863a0c6474495011e71695ebba8eb88257118cbf6868d05b25da4997981f0256)))) (q (q (ReplayFast.packedGroup 6 0x55641488e890477418c0fac3131d7104ae770853101e60ba475c80ef01ce3b843ad8f3914423b840798c77025e6a2c69b40f398ee3b8407784b917ea2fdc726802d04fe03cc0958ced1c2207d409a8f2301b6105c350888111725d44a7383a71e661a4c79d826d04763ce437a97950d6620b41df8eb906263a24860822d199640c483e94d11f9a5a621dfcbf525161d54823423b863208ec75c426d86de105c770812b09a20c1c394823b1e721acca78877b2f76200482c423b864a3f5c69b412b9dc2393413f802d097213942748f2d1e461a5423492d1084a0b1ca28890510f6645cd3b40f398ee3b84726827f005a03bc25c8f3705ae639c45e888301e65f7c67640f39dc23cdc5388ee11e6e31dc3ad8f3901e604ac69b831720c63ae2095cee12516621c07ad61d1d7103ce07784b91dc23cdc72682d7005a09fcc73875b1e7222f448184df1e46371c79986b310f20c24b168d37025e548a077c12b01e603bc70d80ef025603cc11d8ced2c6a393407a8f2d0e320efc1368f3309160b3c75c94e31a6e04b4d2d8f230d424b3c79c851b09f264ec513448b877e03d47968a370a7629fa136c0f51e5a1c642318e4d01de04ac079823b19da58d434b94ad1aa23c8c75c82cf04d90efe07a8f2d0e32118c726812b01e603bc11d8ced006658d451b8bf517ee0b1c1729a711d72220445c826d1e4652b42458f330d16538413882771d12540c79c83311a6e400c0e4906084db1a54261981e81eb393409580f301de08ec676833f146e192c28f81693426158423f826d0e6203d45128a1d059e3ae4a718d510d3e45cc5229353129225a4aec873730d103d6077812b1c9a09b439880f3146e192cd0984871e4608ec67680f5059e032475c8d510d3e45cc79d8b4b1be615e40e58d8c81eb09b40798a370c9603bc0959a13092211fc0b485610a3e0cfc3848a7f01ea1cdc3b7932312d903d63988f39077e1474bda85ff0c2203d439743bfa9c60efc75c426d81e628dc32580ef0256684c24882e51d72696479c83bf224508ee17e826c81df3b8411d8f3301de123e3b48f2c81df03cc077804102561a8c77086d5259e09442478f388dab03cc077812b1dc228dc32582eb34c51306128848f851e533211dc73301df3b8407980ef1e5a08ec6768e11091e3c8ca5692bc891f39340198de101e604ac34a84c3265e036c231888111721baa11dcee101e650fc69b812b0586662a077ce4d1dc203cc0958a370c9603bc6768e11006608ec2499a5d1e6508ee51b80f3025603bcc5194c91e4508de75c983b1be503ce0958c77046e03cc35182f7259e3ce411d8ced09823cb4cc488732ba63c8c9768fe70baa0a8c145849f1d12115c195848f0df63ae2260c12b046e03cc35182f72c661cbc37b852330da1302291d2ed223e4892260c237025603cc35182f7259e28dc32584c12c6655042138f3925ae16bc90c85231b4204ac11b80f3047633b435182f7259e3ce406487411561148e11b80f302561a8c17b92cf1e721d04543442790420a8c9c6980f269e09447f3846306de1fbc3d9804b1e463cec3d08d8c84771a8c17b92cf2956011ca418eb919620a2c7438d3681e708dc63b812b146e393411d8f2d01e633b4b1a85231e66109c231989b1e461a54d13452398ee08ec79680f319da04dc11b812b2c6a3934d0884891e461a84d3644278d2e35646a88a4f1d123ae41958f3920aa0d4486340f3847608dc09582fd01e2052469b84270a46126c02486a101e64b3c0569a7c8a4734dc796812b146e415479c851b09f214ec55644278e7a08ee63b8e4d005a08dc095847919da1304231989b1e461a5482482c7059e69b49e38eb90d3e1a5ca718f3b1e66667469b94af10ea21ec45b88fd11ee5f5411d842706de1e649cf8d8d0daa32f41d786af1d11130611b8a370c9661b42b24489805a545cc7a447982c60bf4078423798ee04ac51b8ee1046e11e467684c11e5a21cc4d18f3309360a1420b92ed0baa428424f84570a46123c24486fb1999148e4398463026a00a40958523110221dc00049a389823cb4770812b13464154d4349a398ee08dc23c8ced09823cb44398ee102561a8c11582eb349e3ae4791841725da0c6479c86b329962c247c448739fea3c8c26184691551130663b8ee108f233b411b812b0982118c3998f33050a21cc70399911afd21ce63b8ee1046e11e4676813509821ccc799828508c604ac4398a1d12a23332439c12b146e192c16382eb34de3ae46758d368e6704acd1a8ee0898331dc770847919da04d4014812b046e1a8c7fa84c11e665ee4d2888810a464b3c3af8f388a470b1c17580d101463ae2260cee1025628dc3258e070aba3ae418c8f39218e142c1489694891f1a8c1158eb50e65122653f8523150111e6770823729563ae40958303008e49dcab842379dc231dc5fa8bf71c9a09fc24781270982118c4398f2d046e33b4708951334323c8c45e975129c20e9c799869306de122423c8f3b1f825eec90685c30766597211bcc77091e130443984631c9a3b8411b8f33093601244d182c7245651424d1c27f005a286cc7a423790e63b8409599b108c6393413f802d17ea2fdcd4489a31e46105c50d94e7046e1a4c1b78f3b1f825eec118877b2046200436d8f892845286e45e887932d9268e0939a8490e7118c0938ee11c9a) (q (ReplayFast.packedGroup 6 0x3cdc25c82db0066600c45e8883044a036c06c8eb901423f2c69b850b27d63cb42778137298631da0c4c03b03111ac611b8eb92dda08dc75c84f99be614241938f1a846f1c044a6412b823e1acc00080ef17ea2fdc14b952f04d601a4033904d0cd264243a787e9095a5394bfa85e51bd5047e0008f39023e04ac74483351a6e538cc1e412b846e3ccc000811f0256386c17b80ef09720a2ca418fe719da3c8cbdc96350d1253a4214c12706a904ae08f8f39000203bc726812b046e3ccc2148d3729c613e2214d44f1e7208dc7998e4d0256047c077842909f33ae41678ced09ca1d747964429823e255c000423d9e6603bc25c8c77333a04a436a846d2f7213747964237823e000411b983d0002047c11b8e891e72538c29842379e72410c69b8957230904ae726811f01de12e40958f330d1608f475c84291d1209dc11b8ced044a4ee4a7042378972139427482371e5910a608f842918ee3ce40008295066234dc1979a7b2a5910a607784b931ea22f44418903044a371c214423d9c9a04ac27c811f1e720004a718d37047a6542214cf2309d233b211ece4d1e661a2c07784b917ea2fdc16188db19da004c04f803301b2220445c8c4904e26674135826704471b041dd81d92fe904ae1118eb9307a00040958f388447000408f8f3929c634dc358973532a106267f488b90446104c34a842910c608f40c481cf1b191ac608f8e4d09f20004a718d371e7231dc358827512ae3a22358cad5066a3e6227cc11f1e72000407784b9058e0bf41728ced1d72089444088b9066260f469b90431e661a2cc7a94e118ee09c4136423bb1d20e0427c8d8c823f3ce479b811f351d0896019902a823f3cdc08f80011e7203bc25c823b05461a743788fed05be3a2412891011fce0894358804b1e463634209868d072e0e0479d84f99e0e40343ba935e823f000479c8f37023e31dcb9a8e890a621306157826d829e0d6208fcf39023e33b4260826d1d1113060008335066634dc245d5af1e3509b6726800117ea2fdc82182970d7234dc1359553014204a403480672a7a413434c96a0823f3ce4000811f04773ae4c1e812ba086448a08fc00105c6047c744833504d9047e00080f3a0860a5c69b9553076a0cdc78d40019dc2047c24580f3000204ac351804105d64a2c260412bb4e63ae208fc0f333663934770812b1e660a0408f8f2d01e603bc25c823a8917047c79c8f2d0ec23b8211dc23b19da13a411bd8ff1e45047e07980011dc203bc272823700821a8c08f82c7199a09441478e89091613e2298c3351a6d047e0798237000203bc2728ced09ba3c8c2708ee10972122c79c83bf1e661a2408f8eb90146607c23195011d120c7469b81510a16158c89f9140823f000411b848b1e7203cc35180411dc20bac08f84c184a234dc1478faa891703cc11b86a30002010477083191d720bac260423781e603bc2728ced09ba3c8c01a80011dc212e47268e110d2a08dc44088b91fd2524c3754237846e3ce407980ef09ca384467684dd1e4600d40008ee10972409c06c8d370146047c75c423781e603bc2728e111c9a33b426e8f23006a000477084b909163ccc11b9750891703cc07784e51c2233b426e8f23006a000477084b909261bac11bc8bd1106409c06c8d37014608da079cee11e6e03cc298429db1de34da079c29d01e60004bc882a90d3a01040778bf517ee122c27794c3091a1ba4376981303821ee2245cee1000203cc154869d0082124c2458e8904c2016ca99448b8926440a1dfc49323f50a7677080f3000255241748eb90552549cb0e423b827200cc81b975081e73b840798a711e6d04ae770823b211d03ce79b8ee11c9a03cc676812b1d1208ec298412b80663b8416b800104e6639c45e8883062604aa11dd01b000104ae813875b2e423ae2079cf371dc20004298805d9e6e3b8402e8e890eb63ce40fa811f04c1017602e829d2a7d000677080ef097231dc079812b00020b1c1df8f2d0276122c6768ccd0df608ec799828508da1b5481c8d368dab00a405094af2d4e034a11dcc7701de3b84079812b00020b1c1df8f2d0916333411d8e890a370c7c27ccf3925160982245c13b097213a4a418f2304e25574bcd8f32877f0b1c07784b909ba13947918ced199a00bc09a83bf1e724a2c69b80a101a622047f48dc71e6613e47d543bf8ebe3ccca66823b8d720a44baf88da800304ac0798c771dc203bc25c848b1e5a04ec11d8ced0052036c4408877077e3ccc142846d00010efe0798ee1077e695a27cc6b30dea458c14890c709233e943a743bf825603bc0798ee118ee122c11d849105d64a2c1df44919dc23ce49418f391dc231dc796813b05d6596c69b817123de13e451c423b98ee122c79680ef09d20c0ca418f2308d208ec24d8a7c84770a44744831f04763ce2245c0ef097213742728f2319da00bc09a80db11023fa46e38f3309223a2418f8f390916695a248c4dd1e4608ac25c86b90522431482b84630a92109408e86912eea3cec75c86fb0f4e52a2095c0f318ee3b8407784b91e6e04ac676802905b204d406d888110ee146c75c849114e11a4ebaf82c48a375dd429844918eb63ce42458f33050a4fe4a848d3689171accb1683bf9a6e3eac359869d24120a447d286e884db569469b412b9e6e03cc770812b0a623b8479b875b1e72) (ReplayFast.packedGroup 6 0x1dcc8b8f39027634dc359962d1e59125613982791c9a31dc34e96bb2cbe28e46c68f3b0dda123424a8f230b1e691a554d17704c128e61e9914c946f0ba40fa4a1b858e0b6416b8ced2ab2393247ec0412c352026ae6807e8dab292c0398b448a6314c47448ced146e1b541ac8f3711fa39340938ae914360b1c16f8eb901460ca469b814f02ae31dc796802910121314aa588749437163450d871515d923f60199803117a21e4574880918ee053c0b48d371f0a3cb2404c12700ae01dc2a099b48dab28dc2988ced1d123cdc51c8359101231dc36a81692fae3cca404c029024e2ba45758809150221d443f88fd1a163c8c7f382c705be3ae4051832901aa34dc29d81571e5928e651b853119da3a2479b8e4d300622f443c8359024e2bac4048a391503015c14e480988c61b344044a379d1228dc13a827d1c9a3ccc34e8df306b2054c69b83351e721cbccfb4a39b27631da36ac69d0daa28e2538d8071be528e6c62983c946f659463b4a35944a20f2513c5d70bc23fca436c60110d9289630092b69447180c98a4a1d835e085a50dc8390f662b6a298ca1b046e3a2479c853105c60d5250dc3591d123ae40a496ec8a63052429849b380ce41324d1c69d2011255e0ad803d136523de35987510e9a642437f927f201122de2a28b7490ef21dc78f846d18dd21de233846918e51ffe3ff8f2e8eeb1dd479347a78f4e3152439cd33192a0b6c68a4863ae8a21523ffce4705a23aca3d3c7a704ee09f462247a79c8e31cc13a8e848f4315bca0447759d620b4472241d58e024b020e2c1d5038a170a3aac7011f964b64162473d8aa65202399c3810f01110605c904e8477110411d471994da0d1451046eb8ce6616a36ac69d200d17b6324988289eb496c10b4491b02a13d2220c13b026a338a213cd151a520dc468240dbb3d616b4a3d40d7808e013c279400381ae000c06d43278b6a183442a429d805201da136c21b258508f62f6949a8477306c09c8c80844b2fcc5f685791741047e08f8c45050a391a08fc28104fe31ca077c4630abd034e231844080b3049c08d40018002047c02c86f5044a386c17b86a318ee1cb411e8f3301a609c413e82511d120024a7f40d38002047c02c822505ee1a8c37a872d047a3ccc70d8c7701de12e411d8ced2c6a00a41368e8900ae0a7426e8f2d026e11b406996a700ed0a7607784b90002047c02c822505ee386c35186f50e5a08f4799823b19da58d479197b90d1253a40938356847b1acc213423b9c3631dc25c84e92af6520c7918f33051659540178dc7195e3a22112c11f000201640778bf517ee39341128271047231dca818e8904ee3ccc34b984d218e569c24a87ff039307242e142399c9a1bd40368275333a5d9c74486b320861242112ce4d00b2047c00080ef097208ec63b823d1d720a746768033059e089444088b9189208e43458f231e660abc24690c6853b540c74496ed05fa63ba11ec0592b46000211dc00100da08ec744823d1d720ca427c8d36847b016408f800101de2fd45fb822f05ca538c16188db1fca34dc676801f016e08f434b86b3254e5e5211dc06d023e016400080ef0d7e646c256823b29ca0a4c135423b8002016408f86bf323603bc27290e90a9233b469b99e50479016679b80591e665f5c000823b18ee0a7413883268d8367dc69b423b853a09c411d8001023e0164799827d1d1253ac7f6992f1a6e3ae4214c32d1e350a7611d80011e6e0164799829d18ee5f5c150832782d20d6214ecf3700b23cccbeb829d1d12000408f823b064e34dc1948eb905be51aa193c001023e03bc79b80591e6606246768029047612e45fa8bf730426144d2f8eb90e3222047f48dc7064e3c8c78d84d309b6082c4288616853b03bc000811f1e6e0164799818919da08ec25c828b29d654bc7f68d371d720294094981d0daa3c8c23690011e5a0f1c366986d146908ee02c8f33023e0004726823b333a09dc876423b81de000408f8f3700b23ccc0c48ced00660b6c25c9803117a220c11280d91d72027c3a941898d0a12e411b8eb9044e1bcc0c48e4d008e0bd414e82712aae09347f38f3b1e46104c2148c772a063a24357823a885309f4744992f0702428a14ec1891c9a0bd411b8eb9085231dca818e8906520a72214c1891c9a0bd402384b904da3a2411b8eb9065232c469b426d80da1afc145826b1fce014c79197b91b8e00bc482887b085201da0c4c2371d720b440958c772a063a2411b8eb9065234dc02d96fb0a165f5a095c4b931ea22f44818dc71e461d8c26f8f2c80b33cdc08f800101de1acc0958e890d6233b43608059271a1ccc000811f04e21a743978eb90d664e34231934f01de12e45fa8bf700521c6444087ff1fd2342c1948f231a6e0c9c8008fcd1e360f1c106840880b31b041388001023e04ac74486b11c9a09d463b80591d720c3c1948d37029e0d5202cc12b1d121b04726827518ee03bc000811f0d6233b40198f3705b609c435984b91f9609b469b8fa500b2028437480d90d3622040c48f228d8303bc000811f02563a243588ced0d663cdc3608e4d0d3a0a8c9c6872f1d721bac399cc77077e123427746eb81de12e402b80290dd6220438c472f85be1c04897471981460b4c06c46eb88c63fa443b8d0b32023c8c2428f2c8d8303bc000811f02563a243588ced0d66))) (q (q (ReplayFast.packedGroup 6 0x3ccc726802d0586291c1ab82c705fa63d467688bd2c6a220c06a853b1e5a43a479c832f09150a460fa805d04f2538c744983d05223cb463b805704f209c40fa805d06363ccc236887d148e0d5c29d82c705fa33b4b1a802901aa5a9c14e431b80ba1bd4a718eb904e22fd434b82a30d66332c726874f0a26144416189a9134e291c1ab912b21ce150429d82c710ae4b448098f2285870d440a491070b190a460fa805d04f2538c75c800102ae291c310829106563ce2148c1570a3e03dc19f87090e6e142cc95835714861ca48d68a4a84f307d413c82931d1109e669b8ccd03eb31dc02e8ee103ea09e40938135025e04ecc118ced1a6e3cb417894fb30c509e60fa8ee1052209e474494eb1e720b0c3af8f3285870a440fa82792fc63a2213cc29103ea3b8463b827914660b0c79987690f3e3cb2161c1f518ee3b8413c89c715d2272c148805d0d2e0b0c796831f0a7614bc79c8ae315ca1bd435995a7095a1a0c5b990ef0626332c273881b1d710b0e3cf8a32852307d47708d3720d60a44799875f1e72649ccc5429183ea017434b906b17ea2fdc13041f59dc207d479692bd0586017418d82911fae3b8475c9831062a0cb478d431b80ba07d41618ee117ee2fd4744831f1e721acc1898eb91f96144c2888ccb06363c6cc8a8a7083eb0b0c02e81f521d23ce4770832316e907d61618ee100ba3a2419982b3195e07d2199ce8900ba0b0c5568ee085873b8467b8f33091e3b8469b98fb20d633dc7998ee118ee34dc1388bf500ba0ccca439209058612442828ced058e0bac0148e4d06425d4478d88bd076a2b6c44188792476138451c94af001215444c297b899ef685414d8e8899d704c40948f2d19da11e6272847899a70174c80807719da00b4a418e4c955b2ab437a850b2581333602e95a333ed32c634b92cf0d664064c8d48779e323ca41978eb08ad71fa42b5478190ee1e02657c2eb2cb531be37a905098bf0eeccaf412b9f1204aa62ac6fb05d61a8c8974c1b9a3a0b3c68a45318a62306a622c5ad0b7a52fa5bbc6f50d666534863481b8ae6206c56d885696e71bd435990c70e9e144c8f54adb8c8e214455449b38fba51a24b9c17f06cd1e067928c7108d63c72360d0f70f023e22358cb7316ed14c662f82cf1889146e0208252836b06d4be444f98832106ccf9443f801a0d9a0e0c48d00861ba421f81c1302508ee11d8c6319a604dc76b44298f4637ba095d49d1f1603c2079c725337d0176079805d051a0174095992700ba03cc0958f39085234dc8018671286110a67f683251dc10efe38093da81e7393479b80f31dc20b5c095858d062202b43a980f31c9a3cdc77082d70b1a0c4402e8f3906460c9478d8d37065b13e46f940f39c9a03cc79b812b065a08dc67682db00ba0a5463b82710b1a0d449fc86b11a6d0cb602e82971e66694c79b40f380ba04acc9380f284470b6c67640f39e7201740958f3701e61d5c3a08f3315de5494aa980132dd503ce02e8f3917ee2fd4079999d2a56088ca94412b9e6e2fdc5fa805d02560cb477087651e660a4428d432d82563cdc5fb8bf500ba0a2c28d8f330ec63cb4145986d06b104ae75c8f371c9a0b4409583090b1904ae726805d08520a5463b8eb91e6e0b4414b8f3331ea22f443c87571e721afc3b18f2d005a09c45fa858d061e0d4409598872a7234dc52380fb065a3c6c1df8df289f3051c27c451b8d3a0986130955288533ae402e851b29d634dc65084288a373ae479c8df3065e0cc48948f1a89f3018c1049658823f047c7168c6305063b6224ac3fb16d50b062988c3484c31ae4a928069136508f6ba9804f074208f20c4c2c7058103d607a8ee080bb3a2479b81891dc2017467682d90b1a1254186405db2ca09840c48ee11d120174159897305d2146a0c4c05d0556017463b829f031233b41308f331e6e01741388e4d05b616341a8830f0d6234dc9fc9a528313098479b8f331d121d5c3b18f391e5a08dc0c4992b0d810ccecc58ee084c33a2479b83331dc213e467682d90b1a0c3418f8f390d661d9c13044f986663b84744831d1a6e13e44b9993f156125ce0fa8ee089f33cdc7448ee1063a34dc72682d70b1a0c249fc8aac86673a2479b805d04e20a8c1578e4d18ee015c27c8ced05b6600c2c688bd06a20c3c43c86b11a6e2b6c79689731e720ccc5bacf1b326637ca56dc1373202150452346b1b00622f443c888305b600b47c28a391e5913e674486b1029213e475c82e306ad13e674484f90d6334dc3589428956302b417493669553185c05b87529473028409494af01aa118c25c8564946f20549f44a1b88c615924b9c6b32c5901d601680751bb914c665381291a190efea798221040a01e423185630aca141428384e312e50176298805d077e3cca24ac31d063e33dc69b43bf9e6e1d94770405d8a623a247708f37146e31dc02e87670eb63cb41df8f3880bb28dc63b8f371dc2286c000849515aa39341888a3900ba3cb251cca1b1552118c24698cf1e4528de0008ee1092a3cdc51c87671e5a0c7c79c89a308c612147918a3719da04d454094db1a1528de50d8495146e2b5251ccf371dc2286c000849515aa39341848a391bba118c45e8903063e3ce435990090d363c8cbf082619e5a58b41304aad863e3ce251cc0571dc23cdc7268309005a377445e8879063e) (ReplayFast.packedGroup 6 0x77c5ae91c70a9e22844518b47121224ac48a818b16ca112e886808683171b342e880c70c56107c68791ab16263734265818b030e112c22687950f0e1c342534641954e03fc5a990df16e114162828641221a177c73a86330fa6049c325808711f245944b5859921563decb5f86cd1531190628286410f9922ee5608931159521365a58b19132e2b1a3e6c5df1cea18cc3e9812701fe192c0438a9b153e2a2447c879912d6211c85589272d7e2c4c54c46418a0a03fc1f3858d0bbe4a7428f918b0c8268a43e6884d339668a4581929b133e4a1c1e28882909b153cce58d048f9b38246578d288c830f14649450581fe141491486410fa6192c0438a9b154a2a2440586290f2641b44c390ad25221f3454c85d10d9a46e23e6c54f15691906d0685048a2322ecbec450581fe14443e68641018e141450a87fb81fe09b410d82c3287e32ca320cb510c822d2a3e6caa5153e19064078cd28a23192c0438aa504722a7a282c7d319d62a9207fcf9f0c625f3489f85df28f603fc51f8a431462484c6d040ff8a0a14442ef947b0c6244fc07f8b590c8258142ef947b01fe1444cf38b588c83177ca3d80ff0a220f345ac40ff81fe1414318913f079a5814cf380ff8a2218c489f8f9f16862b3c07f8da08a0b190428885df28f618c489f97cd0a0a28c45218a4d14921cfc407952111e5141632085110c62177ca3d913f0a0a2d745ac8ac933ce60dc5aa8627079a2cbc8ce8add115623a458d45058c6244fc2ef865b0a3e1444320864b0f9a14143fd858d33ce0f9c04345058c6244fc28886410f9a2b4c39f880f33ce60dc5658627079a141456187d911de2134560899911d3565483b99c50b191f365b79311159d19062ef947b0c625f347cf864115322a748558da08c8318c489f8a5c8a23177ca3d86312f9a3e7c28889391a1a077c5b988150f9a23a451f8a4314764f1432048e98f9a24e45b988150a2234340ef87ef0c62177ca3d913f1f3e190c4748b1b278a517459780c303661fa4b51856f1fa61af43a7865108c268147df48e99f3e18c42ef865b0a3e205407f8da101fe077c58b88e928ba2cac59f81b30fd2581c2238fd28f9b24e45b988150a2234340ef87ef0c62177ca3d97cd1f3e0f9c886858d0186159c2e58b77147e290c22481230c8328f43f487cc824719040d487d702464b725bbc1df018a629c0f54b7387d6343428886312f9a2dcc52588dd16ed2dce68689390a2218c42ef947b1f3e35645ad8b73078a2cba6acc8e50bbe196c28f8b450c5a23745b990b7165635644c34d0d8bbe18c489f8f9f158a51ec56497cd11ca28c249cc5110c96021c288864b1f3e18c4be6913f0bbe51ec6d181df1272290c52687d301d524e6288864b1f3e18c4be6913f0bbe51ec6d181df0fde196c28f893907ce163406281eb113a228c446958f01fe211c5ae49399a1a23746d28b5d127244ca6d2c80d0c5a077c6d285d10d9a46e480785a524d2261a686cd0d16e136965a3859d1689368e5188ac515922b4c239808724f2202c1a6976515a1144631885df2f9a28847cf8a9928f614426d0d9b725524cfa6bfc39330a535663f48dfa9a0b2b2456586231a0934ce92c9257166934a65a99287169d34365258b4516b63a9c40781e301fe1cfc88285a526b9342e5a990f516593416252873f1cb133de40783e099d707849bb4cd38522263449e83c52bbe4dea19ec5250c5a20340f0833c87cb292c3f783cf07ca2bb4367834f23322cdc1ac9529294d33360629192995f690c4cc4a61958a2b2cb998a60986f30dc5634ca9878a403c4c38fdd217a32a496e80c7165932a65188b731479324e52e91a7152932362e8915a986f2b14567973315952bee8e484ee897b12f457d4c1595d601f455e41eb83d607c2284c80d237107ae0f586270a112ddec7b8b75878a28f246ec7ef11b92dce3f792dd31ee3f743c8976d01852b6e83f8290955b36bc6f383771b4929c6334940694731d04c6a49cb986637641418da2920737546548135186d108e407842291071414a9b8b3890fb0ff4518450587fa14123cfd88d14b9189696c9a488b630f141e78791201e34244c686cf127a5cbc56f451191ca2a72284da0b018514161fb8ac289230b0c567448f8e866322245c911213a474a199c7131f5d0cbe29997a8865b0d5cc4b432392ce1dca0a1c07d191a2b145658ac71016050c1484139826604e460a431b826e324a17ed88f14950b0e1c880b485231894b4b4279967e2d1c5a18b45047318943c885cb22cd07d6016828308da5514c7a405d83ea0174000887d06b1017600081f506a631dc11c8f2d04f23ccc23681f51a6e0a4402a800100ba0b1c17b8e4d333a63d4aa18cd284f307d4000827906a50a7629d8a4084f3017434b8d3717ee2fd41728eb904c267d211ccc7703ea34dc148800100ba08e413c835b2ede28ca11ccc7703ea017469b8291000208e479c8279265a0d6a13cd86d03e908e600081f518ee01745bb835b14660bdc11c85b0800307d463b805d04f2049c1488d37053a00047969665026e126c67684e92885000614e8f3303ea017463b8279052234dca718eb9024e000423c8ced018a031c2c68df305ee14247268f1b31ea22f44818dc71e4613749f1832f1e710a7615681f4852333ac02e427983ea31dc02e827929c63ae414882970516)) (q (ReplayFast.packedGroup 6 0x190c3f491492d4655d41f88737088e141c35e855f24261d3c23b8fbf2ade07740c284930c5607bc44e8fdd123656cc90b8ac8892729045639607169112462ef80f10c8609b431997cd028607ac20880ff0c824a740c59681163228ec06388310a9e3e341f78cfa8317147c061849103be0d04a2e884d13a2275451d91c710622284451854f121224ac48a818b162d124656789b511750fbeb548b2087cb2cac3668b3484db0fac0f5c26d0c660f94be681ea87cb0f9c0a188150c6603fc49c41eb84da0f9c2c68143102a07ac07880ff169e29241a0853f159e40ec4638b3484db07ac07880ff04da087ca3b823930de4b3428f83d3198a2d3c5b69a4d16b22d0c06184a50892107c2e489070da20f3c575426d83d603c407f826d07a60d060ef8b4f33ba2922161c5b1238d09b61e981eb01e2050c07f8b4f14922b3c24880c7043617c413683cf2a5260941ac8b35287e0fbc57541eb81e21fbc1f280f10586077c3f780ff0c4e177c249863307ce4a74be6858d0a3e41a40f588a3111a245425e87171b9a133c25286232d7e0d0451f46238682290a25ed3d71481124e161988d09260b0c07886230f22172c078862705861c4c412898713222294497857b0c4e159c0ef84bd03e1188e0ef99dd149516c6451888d27ad124e07882c303ee03fc5a88791311a32a2161c7ef01e20b0c1f2da0d01850b0e3f7814301fe15dc1f282c30472087cab68c3715a10b0e16188e930110f96078862701fe0f9456389c1137a28c429f85b10c660f9c2c699c51142228c484892b122a062cb528ac5094a124a2d8cac70c4e17dc56843e581e2050c8c582c3301216c41f2452d878a2cb2264d2dd165d0fb616383ec89275afc564444db22248da1cecd071a560dc468c432d8cce4eba078c0f1315e0e72078c14301e20cb41ce918b089a0e8cb6a8aa2889b0cb43cf8aa2873b03c41f5432d944203c41f586330fde050c20880ff15362a2429f918b229e29740f193c5152a1fa4b51914101fa412c54e96bf0a0e3e3454c86cd1736344432c957484971fa429641c58f322a7a078c14301e255b4078832d03ee24c40a18aa503c6071455187b7217507169668a9f0c46159cb9985f9141903c610f81c507ce163419681f701fe03c41258357081264dc226424b82860f9c2c688150c66605497b8357073a050c40a96a3302a163407f92cf0d46388a0e2c21f07a60cb40fb85df038a050c07f824b092618bc0ce916b31ba5b4c3e087ad078a003c7e184092899124e55281c512622a645519733153d092e19681f7038a03fc2af8a51024242ac6a041c587a60cb40fb85db1262050c07f864309925afc7d3935b08aa153c3a385fd0c5e57acbe995f32b865614b35809b038a02cc1ac912b2d56092c24944c9865a2a9449892f72156675454e449381fe1324510432d828623e424986330cc20cb42a98e750b5220541f386432bb651b42c680ff287232e2196c8f9092639d42d48143102a0f9c32186332bb651b407f832d0b190e761ce8836892723e43fd8493248e154c9e781431afe1f747e886012ad62152249c0ff0ff617740a188f9248e35fc3ee8fd10c022154ce38737259a521430c8931142229a450c8713092644b47ab44938e26491c28f86c72e9a124c3718a6314b612941a7984f12c6259448d891127be133c0948c3c9423050cc0581431afe4bdc37199e88ff723e449887fb279e4b345518aa5153e5ccc54c47fb91f24b3449887fb14ca29a45338a192e66297cba68fee941b2a64ba68a9c8ff7283497b92cd126203fc6ef87fb186261746fc84c71c15283697b82c31bbe026c1ac49979ba225ae6df83131bbd24e66bf92fb0f66415441b493181fe2a6a1cec39d196d23ce0f1909491df2034c3e48e982a209b2418cb1b12022b0211cc55b30dd050e0a1864b0472021a226c6330c862fe46778ee505b20b2c7a588311d75050e5538143089a462c1e68c9291631f84205479f879a2a52264c58d0e6237c4b5644a7b42e307a226c3eb04730f4c0a1c143089a2924c5784a70286113452480ff169e2dbc5b6821f28ee4f3c5ac97c71685050e22681430c6608e4be68a4c8473192c253808702860f9c2644143828608e407f8b5316e21e7c5b2821f279e5ccc5a3479f8c96129cd068086899365e42c641438472129c0a184c9043e1c3696680c28993202c3258cd3010d050e11c81430f9a2d8a0a1c4a7140e282c11c864b010e03fc2bb821f30de4f3c0a197cb058508e632584a7010e113407f8a4d1482292c3e98239148a48a431784c90666290c4c6854f127a28fc2e886cd11ba1fc211cc2391495129e07f844d094e28acc578aaf15721c3455d44a7889a129c3cf8a208f9b087c96644a7894e19068c583ea894f129c22680ff14562aec557864116da1c36a3b8ab28c83129c22698af1455129e22684a70c5e1c32253c641094e113407f8a2130de62342ad8a608c83129c22686410c661c36be68a208c8328b4282d88d15a1129ed0684a7089a60246d3826d05860fc40a8988f145d129e226918b301209b4b8982c2889b03fc32585df089a2d3c55180c7094e462c94e8acf1202077c5ac91c70a9e228c5a189150a0a112c5b045059b9a22c438b97651641129e5a78b6d21be2a8a226c5df01fe192c2828b53154e2834508864123164a74569851f1202) (ReplayFast.packedGroup 6 0x2a741c88a9b019268b21c8c8150c9218e41c8820517ba44721c9c1012e750e465eb99731d490d0601880c1221a2a7c30d85c7019628842a3864f128642b44918aa6845346341a08dd0819700c4060910d153e186c2e391e912863f74065822914b9032e01883d3221a03041f3858d078a03fc1c840c180620f9c2c6839303c2443406080cb07a6030c7be8943128a3f7483b92dd2e5614b2065cac7159614ecabe40c18062443425c83611efa250c7ee83e503c20e4c06083c5326e07f407b810b1f4a1322060c36f00620f9c2c683d3221a12e41b08f7d12863f7447681e10c42251483b81f1019603040f7818707ca105496e894712120e4c1e299371656150436685c70c420e7a20ad2dd13fa280415b83f9267e57f41ed810710d50f961e98393159e0e4c31083cf157a56a41e28ac2873f2bf4a5b85a508de15e4bcb439387260784018910d0c420f9c2c6925d1efa251483b99c5073e20541e98a49207628f4ad483cf14650e7e7be8943215a248c52643938062443407f828703c218848f4894520ee07c41e78031043206bc1f3858d06a665fcc4a4391953e2a8c54c861b06861b342bf825d0e2e2a7454d8115095a0e4219dc33b11ae14021c8c3430d9a19342bf894712921c5c4b491d70e6e14642a68b2d0fae53721bfca3d20522cb217ec2c705922544700997728dd0b2671182c9198509b666882db1c5106ae3a296c729ad00c601880f103562da2018c03101e206ac5b581ab04da0dfc1e980f115420ff417e8b670aee4a821bfc0f115990cce301915484db06ac01883d301e2248c1fd8999213a0ccc1bf83910432291c5b38b4d112e09b21c8c3c5343a102c301920a86ff03c417ecaa116be26245b341ab806206ac5b882fd03560d7e56891d515490bf601881ab16e206ac552862107a62db417e8a4b0a8e4e7217ecb6d01fe5df45a24279978619320dcd1bf159d06ae1e283d3006206ac44181b91a66267c83d9111166a2a8c8ce8ace83732dbc59c964d15a506ae01881ab0c3e2a5459c8b3513b6277c2e7827901fe06e41f28ccf018509e62e7880d06be47943c1849083570f3c40680310c3e0e441fb87d921ea52c44cc899f213a434483693cb06fe1e0c17e80ff0432279c0d582788723187c5b795a915dd0dfe30f864f26a6173c5b0837f15450bf62a392bf149229041cf82fc85730d1c12e4031878a00c2053c90d0e862d5a018c0f1014e00c41e98b66814f0f4c05342878b8e5462053c0a700622db459a8acf03c60fd455192cb25ba4d44c7b818511562d843c1909d0bb243849e58b4e814f0f141e980310c8e03c45b38b6d15460dfc5b083cf166a2bac12c83470b8e226c2b383f3101a078430f863b13fa3df485c8943128a251c3cd878b11da23bc83b890907c20ae405389cf030a15e41438b430bc640741ac8bdd34810dfe0788b670c3e280c4ff85d9033a06e452485f727022d3c4a2936921c10d7e30f909e850f150436884ab08dd09762978743294500c6078803116d209741438a46858723144c04287878a03c45508b330fae0f3cb238ae9068a477c5af828716820e7c86f8b4c850f4c14369807312fa230c143425d806203c45b480f104ba5e1c56692dd115a43c48b7425d81e227ec4fc83c503722cccb988b5e81ff0e4480e403181fe2a940188ad1335e096a018c0ff0062096e1e28b36806303fc12d8a4b07e61f5c55281e10c42281450485cf23d240a44a18945128e2d4447188ed20ee24f415c81ef03e2061401880bf07262d8c0c383cf15da476c8e89a2b0f0e1e54365923484b703fc55281e10c42173c8f48945128e41dc49e81ef030a40741e78b45260a2bb20d5c1af0bb206740dc98a50116438480e944a81ff06ac07f8a5d2e36250c7ee8229a5ba5e0a07fc1ab2e3603fc8f299c1078a64da07fc61f0fde2034b26912501fe0b0c7d141ab8fde06ac40685cf21021e0c846916b0c6a226c54d41b98bb206741bf99488357173cb8d912523ca250c4a2878311da41dc84e81ab06c60fc4bc490770c3e1764938920b04320f1424841ab8c76187cb8d8943082a251483b89cf03c207c401888ed224a1e3c3c28783101a03fc8f285cf06de0e8c3eb81b907e208a48c783e106be5f6437980a3112624ec42f86ad04ba114c02981ab092506e630f81e120ee07c431d81b906c2497425f821907e62ecc47741b9874618ec30f841520ee273c0f081f1006223b440685d9234249c40dc83f3057208a48c783e106be5f640518899000e199412d81ab08a62f14499449384de2f1c4994415882a15a447743938bb20e4c8704491952a28f459888e1033a17648708b2c868351accbf85c110c50b0e3c18b272ce109b61cf8b4083d71754b8e418b8c5217e20a1d71b23ca670a07fd1892e3503c60a181eb01e21904cb08409079a03c6136863301e2050c0f5841101fe177c32097cd253a147c0c58491092612f426783410b92077c06382c28b934f1451e44cf8bbe03c4321826d0c665f340a181eb082203fc320929d03165a0456789b5099e2b242a78f8d158a1b3467d44cf81e207ac32080ff028609b431997cd0bbe4a74ab6818b136a28c425e862b03c2471c45181cd122a3ea4ab744bd81fe050c07881eb082209b432086332f9a177c94e818b092612445a78b2d278a2b1a249c56f0bbe4a7428f86332f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c4a29077106244ec8d7483183c2188414387ad0f83678c92e47ad964a50bc58a479f92462c922d3c621257e194c4a2907703c2192c22781f124ba02f40c68a3b338a40a42c692891631140632583eb09ff659402e442d913a41dc8568945085a4c6c6854493a87a0c42227c62103de426492e442d949a43d451e425d835e188410c889f0f3e10b440a849313fe280c2278b3504ba2c841ae83d704e213fc5a1901d0bc6061486787fb16b21d0c2808b610ade63cc0459a3f0bda214c78a45018b8e0d741f9852f0c9e250c4a288e311da246c46f8fb9074a0f6c1bc857d06520adcaf692d089ff02541ae83f30432188432685411286252447188ed123625a41d2910f07b6095c1958329062617cc15a82b70ee213fc2c686c716b20d4408a82b30b4e349a12ec493085a1e7c40a844f166a280c4ff81af0432227c310910d16c20f3c575825904ba1ce4280901d012e06640c9878d804a40b4035450195d62d0c37686d11b71097610c81af0b5a178c5a183470da21c5c12e873716b2045492a444f940627f44ff8219035e188420383c52566085410998f316421cdc07b8115004e2d845ac85c7031a14bc3278943128a246c7dc94d30a024f7c9d0857d09521124227878c89271e7c21686210bca1f741e998e107aa4bec98f8ca30f5a654c1f484932c1a271c4f9998304b25252249c6210bca1f741e998e1043206bc1ea92fb263e328c3d687372b32049c32487c1203a025c0c290cf09260d74418449389260b1cbb98e8118da1b2c83280571f121d3c78986692cbe390413a807490631f7444f8adf16620d1c2e38831041e0454597852f04ba193c3638945259226ca418c6490c1e07942e19065205a111c59798570a5e567c59647c18e6e06bc324862100fe170cbb9835d0f8101fe0d78219113e1af47ff820f03ca01fcca49459330265140b747c195be2cac1a387168f5b1cdc0d78649162a2b6458e8259068e2f242e186bd0e2e2c5c80e809720ca317458d874f04ba19a4141965f1c411c5e32685410da24352216c42d141e27fcb06908b07a6274a216c79f0c4210b45b7880f0e2e2cd4422908b0fb20fdc59094b100622d0cd1e90f28e2f10b45b78a03035e086444f81e10c420fec3a089231332267c83b90d10c9a2d0c80e83c90bc6025c0c283c515d607cc05e87ad07720ed438b820f2f8a03dc08a96f116b253545b047178c92180c30781e50416419438b816f0ea24e9462d47ad842a62f47a6442d8f3e06bc10c889f0c9218842f283d507a60f343d687c1108a180c30781e506ce01fcca48717085a422c1ae8aef18da390413a90211d0110b631083d3079a21140f2861306ce124c3d681af0432227c03f860f0bca192459c883116561b2c871842d165e200436e94b3264e1294596484584325b8a216c64923f22cbca5984a3094a2cb42ab849f3162126c2d9845703ca10b495348319672188413c47c1962a2c9487a87d907ee203c4cf94b121a22c5c3e08b1b0ff70454c5c47c1a96614bc2529353163253bc58e47ada6aa277a3cfc3eb32a51e6e37685e316091e2e2e3942e894306bc25047858eae3bb239cc6492a5a5ebcb28471787424004025945e8943083cae584a08d971f7c90146658ade564a2c9c40703761fa48a2821524f63ffa0c5c18b0b26226a328c639222616cc88e464180625d2a07dc34928fe14f407d80f910c201e231ec9eb22b226a2311ca0f13d25c244ff45f99fea68ea2fbc25908023a3a29ec53d28f917be0788f3280730dd401c45c989f250422c8c127116d15a601880868a5b03c442244cf80621ce2064c7bb0191132614a8956897f44349f244bd8062447a1f4c03107d10fae01883ea895713a4ccb4493902e5fda248c0312611114e018980488a303c4ba3443b8062401220ac03117ed0f9e31e845087cb18bccd1439f8aea19421c3c38732dd0e3e1c7945a872703c478d439188024f821a6c61d25d10d062a285ee80cb16e403242dd898e23fa15fc0f11dc10af601887292c2a6762114c54923d9048e8c4864c81ff45b40de40c181e22a82018c0f1018200c455040c58c723f944a882bc814f12b42a693f1223a079c0f2994b004900c601880c101e20f9c2c680a7148e0d340628b4d056e0d02062c03107ce163406080f1221a2d7c31380a7148e671445188cb111a048c31c858d148e0d3406282b705ba1c2407f8b570a66676a07fc4ad0a923e948bc91ec814f048c078803101820f9c2c680ff159a029c5a6972b113a3f7496e9786814f030401880f1024603fc56681e107ce163415b834307f208a44758737014d08a607b810b1f4a2d5a091c0c1006203c48868b5f0c4e0f9c2c68b410246291c1a69665199a01ccbbb412381e200c4060822907a62d9c5a086cd221a2d7c2e5856707ce163415b834306822d3431c82bf159a0fe41ab8b57095a15341e28b3325ba048c457844711a6492428b8737341d0d5e0858da0857f06bc10c997f1f1a372a15ec2bf057a556c05b84f30cd2002cc3b844286835cacd1788cb114508a6078803101820f9c2c6899516d5032e2e0981910ad032621d8590818300c4060910d153e186c2e380cb1442151c32789431fba03240828a5c819300c40608341221a2a7c30d85c7019628842a3864f128a23244a188cf07ce16341a68357231a08a41e2936d0726) (q (ReplayFast.packedGroup 6 0x1bc03f80a7203a06140d782190ff6025c2f185cf0c420424297864f24c6250c4a28947162a246c7dc893d0fae15f43fc841d0d8e127424d84470aae1d0c9728b1882132c6c1bd8b2e814f06bc10c87fb023a025c80e889f0bc6173c3f786490c420f24053864f128a3ee408480c30ade022c0ca96dd20421e34115867d2cda271c4f6874f340504268c08ad916361b3c15c40a7a03a06140d782190ff61fbc29d852f163627b45a48ae524f60424061407f80e6173c310807f257e193c4a29077227a01cc3f781eb0186176403f80a703161b3431085cf257e193c4a38909127a192c9928565243a0fac79641eb80e601fc053818b0c42173c95f864f128e24f44a28fb900de46041438b148317188403985cf257e193c4a3893d128a42747dc907700de1fbc58b8b2b229646048ed8b4501861e0c2c090cc814f0f24039806f0fde0f5c03987ef00de1bb4b74818b0c42173c03f92bf0c9e251c05380c30bb218dcb7980730fde1bb4b74818b0c42173c03f92bf0c9e251c49e894520ee078457096bd034f167c0f7418b87d63cca053c6210b9e4afc0f5864e80ff01bc03985cf0fde07840d786210c96086444f818b014e097404a807f018617640458637240a3dfc0c2837f0c9e250c4a2894711c623b483b88df127a5bcc4f089e513ce278c58b8b2b004a63cc8ed87890f2e0d743eb805307e207cc1bc83a907be0e941ed87f90066069c40986af014648d21bfc51f12325d5c2a084ad13ce278c8cb407f80e601bc05385cf0c4215dc03f864f128a251c7dc893d23022c5458b82878fae442a03fc51f12325d5c2a08115095a146488989e713c616b403f425d8fde0f5a053c3c90c9601cc037818b0fde06bc31086ed2dd2029c0c2825d018617640ca828706fe5d5c1cd84070fd255fc8a298f2873706bc10c808b0bb2227c324864b348a188c7af98f3004a0ee4ae8437f8bb215bc10c967b06fe53f42c9957486ff1d4451c8f6c850f0fa4143425d8c4207ac3268b1702122b82053d6e90432173c3f781af0c92188412e80c30ade176404591270c6e5a4c3c196d30b161fcc20b897f21a2193c326891913c6687c30a80a684bb5ba43f786ed0c4207ac3268b17031a365a0f5c943128a25248568fb912d2460456c8b1712462c941a3970729f9062e3f783eb00ba02540c540fb934e14bc14e83e3148604647d2406f80e61fbc1bf910d01860e6c0f584630062173c0f08621079e0f1428098892702151c2c68945129e41dc448960b00de1b3c56f89c5139225e43eb8aef2e0620543c191b315c603e69bf818701f501be9c0894520ee582c4a48969128e24f42a385cf0ff21fccaef87d70faa1f443c18795102a27644ee8adf04ba24a41a784ff165a1dcc037937f28fe1bc40c380f92469140651995a9147905061a48101028113fe4ac894f1122251c49e85cf2ef60d3c29e8b2c87c7147c2a3852f053a56145218025022e3e921bfc1eb0062192c1bf809b00b90dfe1cd81eb08c601cc2e787ef03c20dfc0c2819d0186590c5258aed31124e042a3834f0d9e260c930894912d21404494437f873607ac03985cf0fde078431083c507c6030c8be829d0c9e251c49e84ff2ef60dfa27fcaed11362b8a14ec54705390f8e31091e515da56a459b439b83d600c403987ef035e086480e87fb079e06140ce819903260f141cc80c32c860f8c1cd442d8e721e321f1c1af04321fec08e8097113e178c1f186c70d9e271c8168025093e1274be285572e92429a1f1c1af04321fec08e8097113e178c39c878d138e0ae44f6439b8c422bb45ad98bf166d0a1e2c6835306863b6212ec639236620fcc11930083d701cc01883cf0fde062e37696e91e6501ce0f081af0c921884325825d00e629244ff8a0331124e042a3858d128a41dc84e818b03d62c8420899e3219a40a45b08185169e15bc2ec90e10c6a45f43c1858b201e10dc5b6966f0e521ea481d8b352cba0d747878f131e22158c3ab8fc31e2907ae018864b09fd062e12e807314924e044a190ad12462dba039c25d03c2188421687dd07a601cc143818b03d606140f79077128a4e02143c3d3079a17940f0931f07aa328c3e0835914762c5456c8349328507ae03983d3079a1f740f081af0c42192c1f5818b20520a1c92e917d2c26504c58c8b51165a20341ae98892702151c2c68943128a3c04476907706d259741f181f10cd6589c1ea81eb056a02f4c81428787a61f74039818b07d617940d786490b8e678c591854721721e0c1ea8ad9069e0d645e98edf07363b5a0c5c1e1035e28ec52599e324ba55ccb098a410316290a039c3d3079a078431092bf0ca6251483b8287228e01ca143c3d308221f742f292fb263e1cdc1438621257e194c4a48969128a3ee483b81e103de169c92e841d25e606342bd863914761e0c1a491d880e7188495f8653128623b42f287ad07aa07848148621257e194c4a2907703de0fac4a38909213a192c0398831201e2d145a88aed0b9a55e436886d5284d20c63c193570b1e2c642b28ff506ee3912039c6210ca6251483b81e103de251c484909d050e49740c68b23162e2b6485b86d100e64aba3d6ca3b147a292c1ae8b0a8a031dcc37882dc885b09740f0862107a614041e688310f5a46bca778185085a07ba3d6c1e10c42113c92e85c7031a1eb2418c621257e) (ReplayFast.packedGroup 6 0x18dc0644535a41e0b121bcc35b1dd23bc43ac8ef286b70d6c3b1875d1ded0d6e3c28eea860f3d6c3b087671ed1098e3af87691ec102e68868637017203261e4863a81731ca401f81b30bb218dc2b780b905e2098cc4c80c92441098e05c87290fd619dc33a803f0366176431b856f105a098c7bc96dd0b865b4c22f81952baa3dda131c2f117be2f44a798319181d064660785b904c6301c1408af081731ca418380b90e5206cc2ec86370ade449cc4c837901935b74303883a817300fc31b882d17ee17642b781b3238a02e43f586770cea5b742e186172da6117c05b9152807f176431b803f0322032494e805c81930d6c0c8819b224e1ea406486370022003c357856f0bb206cc31b95f700a243f48e2855d043e157a259caf919010d6e0c8863703660f242ec9437280a57dc87e84b30b1a087c1ad881e8967003c00890fd0336032489381910a6a46bc31b80510ade06cc2ec83c90ff665eca1b9405007e00348868fe3096514d63d48637102a1fa442a8fc3287220f2259d7bb14f212cc5358a8f15262a345488a8b0c3a14d4c2244b3b33a33b40678ae283230fa40cd9127106620bc07880c9235e18dc028856f036617641e487fb32f61ea401f94372bee43f40138011001a003c005910d1fc60644d0081e930ee204c34186ff09661c14cfe816b0d623d8c7b287571ebd0646078856f32f6088481d81910a23113c5364191858e15dcc7585111cca365c0c88f108a230b1c2b78577106230b46368c4f06e21444b924831850609f48108e208ff7066c89387830c6e0f248d785d9286e501402890fd004e0034886857717ee20cc3fd82c71fc620ae5e08ba9181a2fa40c8c1790d1e0dc49ff81908ff71fec32286470c86235447d8a7f150a2a1c541861d0fa65c0a409c671238a12da3fdcbc12a9a2e523eac25f1bed0e2e65d905b1c9104860908d48834f0e2c0d347d19b62382c16d8cb28f8318d4c4c47ad868e460a3cfc84729751e5e42389268f2b5294188478d8c4255a23c4c34721851e1e2a88c648efb150494b45918b22293c9428a528de303f40808a628dab18dcb4246cb8c1a181c9d190f68d93151477746afa1ee508231dc5d9200250dcb0d98988c47172c3cc818d29810f7e1ef8c808bf315248e545a79f6a248a2cfc5d30e6a434c28f96ae894f5b7c253812f026a326a2cbcd890589164e3b18ed88af330445ff8579174d022604496248b034dc4082457d8bc21b2a2bdc74121f6461c952456784b243d42008bd92ef2266a07dc4010e8203ea280c7d71c3913fe30690f70d7a17b2254c71f1f1243bcad0413da1e204f221fc43f2801113e0378086885b151cb8143e781e237ca1f1c6130c0613b418184ea87bf3a5c13e8f5e87b74644c8641ed939607b461782851b550e9628b851908b6417a1bcc04d0bf10ae61bc82b92f8220aa1cdc45708b6157a1c4c5cf266e5fac4bf437f9dca31f409a8cee86f30ae4627827318b90ae663497c11c6d0a7626e99a684ff1df4b22422984d2099c339801506d507ce0ef88e723ce165c77f41ed93960a0413f8c3a83d7555474c41a7871268cc2c741998a764fdcafc4193904a1e0c0c2858f083a122a0c3d0d523d104261a7871681ff063498640fb81fe43d207cc1af04323c1205fc55d02ed029e1e68b2080ff025c80e85e3035e086444f83cf0332064c1e2842c80e711742e188530a3901be03985cf0fde0784310807f014e042405f80fb0c9e25144a39077213a24f4037914b01f2061c81490cd165a2d440c291a323b5061e0f0807300fe029c08480bf0c42173c3f780fb0c9e251483b8947127a01bc84e914b147a292c0d391da81f318848a3917c80df188403985cf0fde01fc05380bf01f6193c4a3893d128a41dc084806f03c228ec58a98890fae5dec2c68ad9013603e458c88e126fe2c8c0c291270f06316207cc9d30bc607848be842b21ba43f4ab98185032a1e0c59181ed0fe21ca4b6740bf8212029c03f846300de01cc2e787ef03c2030c0f5938133c625144a3894f13aa274458a9077127a2244bbd960b017e03e458c40bf80fe01bc03987ef0186029c08481eb33c62c54cf191e5164618e4c44858d0e5207849c0894520ee582c3eb8947127a27444ea89430a8e159c2e786210c761fd49c887870f2a1b2422781f1030e02f405f81f304522c6a0f9c8e307ce24dc25483f3345648d20f5ca3b06f628f2084c3c90c4201cc2e787ef00fe029c08480c301f6193c4a3893d128a427483b81e103d607cc8a59147057240a4571829d16a10ae65198a4b053b468cb5e41f383d6188403985cf0fde01fc0538109018603ec3278947127a01bc0f08a3b15b22c6436788e126fe2c8c0c296c3224d07ae31080730b9e1fbc03f80a70212030c07d864f128a41dc89d917c81f7151c14e917d21fa065407d410980de01cc08493810a8e678c4a1894912d207ac39b892907922b620f5d0ad29fa1e7a084c0a700de678c51d40a780fe01bc03985cf0fde07840d786490c42086444f901d012e1fec0c2811d014e0f5c08480c30316193c4a2894720ee24f40f597030ff21e0c36390dd03e602f415c943b13d20d44a2a858c857340740ca81af0432022c3fd811d012e227cb78878d02220a4c0b6425d87d601720f5c0970f9e1f5cb2589db2de1062e29d852f13da49ec5a4410980e6))) (q (q (ReplayFast.packedGroup 6 0x2e1a0ccc023033227ec50989b1141601bc8df89c28333008c08e86452aee4e1c4fd89eb1362282c4e1819913bd008e00c811d0cf619b4078855324ea13e4cc4872b248e051c0a993f90599006600c86ff0d1e179408e86452aee19ec33689a91362282c01180f12e1e27ac3958af2804726c431689fb00de1ab200cc6ff210e04743229577136e1ab437f908713f626dc410811d0c8a55dc0088023003e00649c3806f13561e144dd46ff8dfe086c4fd878b80de26c23c2c78b13591bfe08e841b0cf6106400f86750032046c28e874d038e5662166c2cd061b0c342c646c3823a105c20d987e8d6338ac71a83751ac11a3e358811d0c8a55dc008867b0832007c33a80ed03d61d34cf589fb00de1a3a358c11d0c8a55dc0088419003e00649c3811b01da3f3c4db86ad935227ec4e193f513bd1a3e0088023003e00644db89bb134a4c744d5467789ca43fa187c30f28e61632304c81531691436bdf8db08993173cac34423a54607ea1fec3fd08464a1a0ffd33d1f2e07fa259c7d72211098e19f8263060d07a602f823104560f341e2967d13a60fac9cf405f8ade1764aba87e9036600fc02f9145080e191c40a8021003a07a4c3b867d0a1a48620c5c18b086f2d342928b56873f0fe4566405f93de00fc40a86370ade1764aba87e90c8e40ec90c84371f7e1d1c02f839f340d017e40a87e9243227bc2b785d92aea00fc21b874720760f34264805f15422a8c52e8a9d0b9e14bc454405f902a18dc3f4921913de15bc2ec9575007e10dc37a88370f06191c7df81dd0e8e215c1f8903b079a13240d983c9346e5fd4304805f16ce2ba45ab96bd02164b8c4ba405fa21a18dc31d85d9259606142c5805f08ee466cc87818b2ace12cc9ac4609959a2b245678abd0c4214bc2e7978c886f1d3c22a84368993205431b80f1107a2c247ed9331243110de2ec8fdb0d062c243d483e9248a2afa1c5c6370f7648fc21b86aa832318dcb4840c993f202ee03789ae81732c5c5928b1b2ffe2c8201fc56f0bb206cc01f96dd0c0e02e433886370176032441d82fb0b11032605d803f106615bc2ec81b317ee5b7205dc56f0bb206cc01f96dd0c0e02e43568637104220f42fd8c0d08c60e8c2bb83e9058e0be417082f3172a2f445e086f300661a3c16e8c010b0e0f2441583af075a2f2c5fd88b52a1a2e0c13b848d180d00fe05c83c906b20f2488685d9017203248d78191007e18dcb6980bb0fd606cc1c5883d31b21fec436419182be056c8cd40c98176443431b81b30cee19d401f85d90ade06542648191019113263f595750d7a48620c8c0b903220e2e3948352832318dcbe685d90ade06cc8e2910d0aba1ac460181b30ade17643f585c308be41840ca95e5081e5fa41c540c9907a320c30380f920c2103caf240bb879a1bb431b81b301721fac01f85d90ade02ec35e85c30322032489388330f0906462ec80c92da502ee3f581b30bb215bc0c884c90b861b1405d8609075e060a264c5d90c6e1bfc3f59219221a18ec0d9856f238a1b0c51c8e691eda09dc750426581be12c4bad4191a21a06cc0ca80bb0b72117c36181cf07160644417881e832306540d980b90fd6199c01f85d90c6e62640c8911681771bfc3f5910d0c6e18ec0d986770cea02e401f85d90ade170c3628265004a182430288130992053cc6680ba90272f04603828317051bfe3f581b3007e176431b856f0dfe20bc40996d31062170c5788c0e906306540d9910d08be1b0c0e7838b103f6444af248138fd61bfc41981b30cee19d405c803f0bb215bc3c285c308be204c0ca8587004a4724cac4813836615bc2ec87eb017219dc33a92190dfe20cc3c285c308be00fc3fd96b70432057cbad8a23096200940c183ad2a163d248b48f4c8ff705a40b591948f0b18145db816b02be5d6a37fc637036602e43f58667007e17648939899032a445c06481918cee19d431b856f0b86117c01291c903220bec1f44191896220dcbad861502ae02ec17083e8817317642b781b3238a1fac33b86750cce00fc886863701720f2431d81912dba4e8c2e186bd08be1bfc8939899039a06540e79117004a1e148e494ed02da1374059830b07d11e16c4f8705aefe3bec7b687691ec91bfe0d9856f0bb21fac0c885c30d7a4e8c05c88330dfe3bec77a87571df11bfe0d9856f0bb21fac0c885c30d7a02e49d188332f623dac3ad8f6c871719dc33a8219113e5bc218fc93f03a65d0a0c8d10d0c6e0f2431d80b90d5a0e8c1c5883303221bfc3598bdf17960c7c60746ff981a2f7c5e08bcb180e1a1416b88b5170611c60e98bb683231afc35c8bdf03222f021c5d127019307345db40b9836617642b780b920c20ed4a988bea81732fdc1e483cd017212fc3f5803f0366176431b856f2dba4e8c2e1844708be03243c1838b0dfe32ec46a8ad5127e01b40e7858b083a2a1453e97191faa11c237fc38b01720f341e4856f0bb206ccb6e93a3097e18dc9c78e4915ae2b547328ef504e63a721c5c03f01720f242b785d903665b749d187eb0b86117c06486770cea18dc416838b09563de48a9858a871700fc05c83c90ade17640d996dd27461fac2e1845f019220b425f86370ade3e44c1840c9897e199c31b9127313206540e79117127e2b5406484e912a2667a064c6770cea32ec8e4838a817302e433893dd221a) (ReplayFast.packedGroup 6 0xb1caa44939858e4a2a49bc2c71fc124ce163946692630b1ca2d492b858e569248cc2c7275924561639038920f0b1c83148ff858e3f9a47dc2c71fc923be163895291d70b1c7e346838d061632390c7210b191c7e38f858c86030c042c643038606163217bc2f70b190906120858c849309242c64255858e095217dc2fb0b190bce179858c860b0c142c642ff85fe1632174c2e90b190bb6176858c85eb0bd42c642f985f21632178c2f10b1903a6074858c85df0bbc2c642eb85d61632173c2e70b190b7e16f858c85cb0b942c642e385c61632170c2e10b190aee15d858c81c303842c6423f847e1632127c2c7049d09461638250849b0b1c1264353858e0d4a1aac2c706a91cc6163873086230c442c6430b86161632393c7270b191c96392858c8487090c2c6472d858e1cb21f4c2c707d10d461a8858c81bb03742c640e381c61632474d1b30b191ca6394858c8b13619432d44a9922613320f5d2290c5e174c07891af0f62531c58488e703d620e4026881909ba261425485888d5f1abc2c648e781e231443dd959091c30f4c04340e781ce163246fc4870169235e1ae8a1e8cff3f9ca2d94710cfd2356072821287fb078c1fe45f78e020b42046c08d0bed004600891f08d97004436546d580221b52357c0110d5d12a600884a889ff004427f48cf8022680207cc01101f1232e00897e691930044a2244a18022128203fc01100fd189600886248d830044360412b802204aa463c011289917b600885ec89eb004427a48c5802261ea461c0112de122ee0089334916f0044ca448b5802267fa458c01133c122a600894f081e7004407948a580224722451c0113331228600890ee91370044c7948998022632a040c0110101224e0088db290d70044985486580225b22431c01124b5218600893d290bf004494c484d802257520dbc011036d20c600892f490570044953481f8022506a109c0110425202600893328ff700447e147eb802243da3e1c01120f9065e00881968f1700446254787802244aa3c2c01113151bfe0088f8a8d0700447c442d180221a0a012c011004909b6937924b05a209b2372cc710eba31ca337c66f2e7913ae279816309d51a060ad96828cff2894ae4467b80222bea33ac011039e2022336c36f010d18f67f0830e8ae32cdc3898b2c89a3118c374442d92322d042958b56884f4afcb328a46882f2f3c5ee82cb17250f067558df4871333ec73282cf1d890a5ec14905c84c300449c5872d0cfa1bd4c3d42239c9a088c79b425f852e09820f9ca5903e614bc2998a5683e7296452a854716f107ae07890c883d300442be907c833f097c6fe40bb8fba22c2007c0bb13fe0f544e3960d001e26bc03781f3137d02ee00780bb137e067c503800f0b9e274c4d78fbb12b227cc4a2894720ee24f41c4878323b607a40f54389aeaa449a0f5c00f141e0e244d7419f93a6003c0f5819f141d07ae4d78fbb270a27cc0f4c1e913b5046e6e88db1059e32ca010c1b30781005e6d88de906e6383a007c4170d0208ac337823113f2274c07881eb135e008400789bf1b16005c319811b13b658340f487c88237077c1fa9211278a22ac4ff90770c1246a44f9401da7ce163200bc9af137e077c4d389d30d0208ac00e866f0462005c50387c50c5a6584b0683f1242222ac83b81ef0236061407e842683d727e44e9821f001d00864e9821b001f4b34078822b0042003c11881a103d6358a20dce6b1b39105e04389ae871b08bc11584d127621632184c3091c9216320f5c6810cde1f2c84387c88397004437a86bb21ee1a0c3bb883a8333199ca19411d8c024fea05cc011045e2192011d45b049a011c166401f871a595c3bf883e80332c7c31998710bbe087cab6865d2362154c05c40118332004420b80191362270c03789fb2ade086cab6819d089d00660fb80110cfe047420b80191362072c00f807d13ce008c86d89eb0c5614dc33f801f13ce1b340cc811d2d3a27bc4fd999513bd072e20d801103320474322881530ee077431b867f082e26a4c4c89ef0f06277c3eb81cb2ada27ec310842c803326c40fb801903d5072e0cc80110c6e19fc08e841704426264ab79a2303961e0c0c296b50c7a279cba088a0803319fc50987d30332004431b8417003e52244f389fb3132188485840118ae219fc00c867b0cea19b43958011003e1b944f38a0b222a27aa00fc19900321e1c08e40119352004400f857101da19b433d872b141627ac95689b08d87174ca3d45718032285c0ccc5710332282a2b8c57100324cec501467f8032280a2b8c019033219fc33687c307d63cea0ccc019140626c43618571033227ec4e18a1312b2211c4a146c3833252242b881ea8d5b0b1418745718f16462c4fd44f987e2215c20cc7e9326d06664d88815023a004420c84f913d618e42b891e10d86152c7e7872903322bd22b8c11d0c8a27ec0378b0689f327dc31380191406172c08e8571083213e434789fb0a7601bc32789c312863f7496e944913bd1a3e31996be89f3006450184170cea19b437291bb13cd0666330802382c2051c27c401980320474011854d033249d4a9d419980320474011854d331219ec33a84f90e9a03dc20c911313f626c44e195991cee068c4f3854124d5008e0cc802313f627ac4d8853b00de270c20b94c713ee171c08e86450bce)) (q (ReplayFast.packedGroup 6 0x192c11580e705be0bdc0728249024601720a2c10d143d048e0b48165029e288c50f837881cb035c179835105ee03d432590010d02017206bc0f50c96035c07283eb012a0172072c0d7048208ac0728219042503960d392fd01be035c11f8411048609041158853080e274c1b480e5022204341048025130215d491e8fff0bda160c1ea87c881cb037c06b823f0822274c4f982e701ce0c1a06bc0e701be048c31c8815034e1ca40a2885313e6274c072945311fa400400480d71376651c305830d043205b2186c4070c9208342e185e507ad051609181a70e52037c40a863901ce19240a28031200213cc305861324721f9c42b41458e52037c40a863901ce08ac18683a50289048e073822b07d6048c1868701058a002c00d81e701f1048e07a806f0e120864232834b14ee29bc30f880d02450d2e552861f0f122a6207ac0f507d6037c07a803108220fa4c9480e705e6274c1a58307943e086418341e9845607a21a5c0df01ea00c4208834b07d2274c35381a725fa40ec1b49207021a0834105820904560f542f286752cbe076a1a5c1a725fa037c07a8031082208ac3248219035e227c1f480e705e6274c23286a70f920c1c7ff856f0bb2226c42985c2860f08ac0da816d03d3020447e41458c921d4cae780130016079c30b85b70f0903d606f80f5102a45ec4f9949103d103d61a58145202a1bd4123874f05ee1afc07a4145a2f60c1c1d2820d041265f402e814f028a0b32183c0df22f63e1c183952f0d7e2dfc00043a5821a1d4c1d2814702a60b321d2c1110456235410993ef009e0b340ab867a8697037c2a684ad27e2069cad681151f0e59d4183cb33154228641f98306834f12b42a693f101be18e440a865103ce069a183d0af1a6e3a2418e964706a23b8206fc0df00de15a4183834b0a9a0454256911327e2438c2df845b074a1d3450f86f50dfa069c3018635041e3fcc27780e702be2e3a1a5c751060f45ec06f806f16d60c1c2b48f38860f1cdc39f923316ad037e06f873724662ad2123c6a31419037e553830722f6037c11584ff1542091c3a88a9d0a5e0d2c7b285cd0aae2a62123d17b1542153408a91ef095a438c1238a9901ce15041f68f2c8697187c405852f0696193a27fc603043206bc1078115243d0d2e4a190ad21522122183d17b01be0b1e50c8aa4848f1d44c84901722265c9c22d8a0d1151037e8bd80de832f1a3481940e58062065a06fc0df1542113c06f8aa10ad2039441c86a30e5207a602e81cb854a27da072c0df16d6039407389c113c903964ca8aa081bf01bc553880f01be18e411581cb13560b1c0f480e507d2272a0f4c06f21b6217c1ea8aa28397037c0378aa70c721ca407389bd153a14bc0e59001137613cc54c84a308920c1cadd94c71545072e45b806f01be072c4e989bd01ce1ca431c822b0482217c55187b103d20c1c7f990d6839726f407387290456205c40c8a250d5240041a8885f059a2a8c4178831144e228440340df80de2a9c018880f01be065e39480e7139e270441c40df80de0f4c55188b70c7208ac1a58245048e217c2a6811523de12b488993f10b5a16f406f94c509fd037e88985ad095a438c2a693f1006208ac06f81cb114a065c7f9485f8b9e2a9c55a8a9d251e14bc4ce899f124243449a9864f153e17a442f959d1531072e31c822b0a9a04548f784ad22264fc486581cb0b5a13fe27f81a6869718e447f8a6d0696436ca4190ca86972a9c55a8a9d251e14bc4ce8969069527063088639105a1efc2798dbb1fe522de31c88b70e52039c4de82e710721d444e795cf144a36ec7f987bf089e4b8245bc639139200c44e0461b89de13b435184af0e5915f62f288b683d3155c31c822b0c921ca44dd80e7137a282c13286a910da182c2578863114207a42be8fcd11d21d2c1798262860f0c1c5508aa7153a186ca59437990c6083a183ca9f00de2d7a131c37904c61d94183482b8ce212bc4154a2b91421e8250fc0df03ce4b4a50cc06f16d1285e5508aa315322a747668aa6834f19248b0822b004a229402784ec832f08ac0cb81a72479285666f8c9d06ea340a509cd7d1da60dd477e4a118fb61f7c3f58683107d19fe1e690ce858f0b1c33f463d858e18f2506c2c7203d098616382608cdf0b1c3374023858e008a2c6c2c728e106460c8858c94173e542c64a09858e4eea36ac6d50b191196232858c8f2b1e542c645eb858e17aa502d7150b190f8e1f1858c94074edc2c648cb91961632249c4930b190a7614e858c8c8319042c64a01858e38ba15ec2bd0b19031616380c493fb0b1c9c549fb858e32c2360c6c10b1910a6163842893ef0b1caa349f3946e16324f7c2c720a9148e163852293db0b1cb1044bf858e12fa4f5c2c728c1279ecfe858c916322c42c649e5b3b21632454c8a90b1927861638ffa93bf56542c640f381e616324eed1b50b192766b82858c93a749142c649cfa7d216324e5c2c72755133e267858c93930b1c58749c5858e55024e1c2c732e92706163903e937b59ec2c649bbb2ba16324dbc2c721b10e3e163838e936741142c648db858e236a4d8c2c731d126b616392ce93570b1c91249a9a39a16324d2c2c7301d262e163933893130b1cba24983af3e16324c0d7610b1925e6163961e92a30b1c4a84957858e4f1a4a9c2c72ca52136426858c9277) (ReplayFast.packedGroup 6 0x297e2a595b10e6a4a7a52dc7630eba3cd2017c46b1b8e00bc6554a598aea05ec4b84a5798363252528c0f10c66294252ac6331c4e4a72529c951332129464c4883c8047008cc184a4fa3ca670251bc06d191928be2ed947a945b1d447a64a1f8c3a5ff2415c66910550506299814094334f6c184438b8e460e2a40fc52b25dd08b6007881e80c708b403145f7845e17da304c6370c110ece65b830a84ff0ecc13f498387a6003a4afc2310ef60b4245dc5db1175206e4af89828e8b1f8c40d46eb8d761baa290c41f0a4107fe085874503fd0c4665d831094174e8c81a49f7810e2a9a4f2c27718ad27562e88a7a93a3021c51049cb810e2a62053c3c5014d0c6e1e28a3a827329745678acb046a2b02040c081190204e418d8c248277086c0d799f08103020409d49c98e5213ba4e0c06f14d9018e0548063004904e609c996b190126ee551806f16cd26066598e0b05b2377a09cd96b027117de35985f68a4314847a94919966601bc54a48fb948e01bc51048f391f613c20e0c69b038123be40a89d291db09c41ac48d78d3265ea12bcfdd128622bc49096230b2a490a0f4c3cd0bca0f543c183eb0f62200420492071106235c12b81e90062571c179979284af095cbfc48d7879a0fac20492071106074c0e7803107aa23f41e6965d000e378c6d483711aa907a60038a6d03d2424457348d580ae01d2434c16502b20c2a42fc85f0ec21d9c7b8485f9ec61d6c7b24315862a0fb2424c5e5100d1c660e983788dfb074481046b1948a28fc20f8a4088cb070c0e8906088b7116c13b8d7906e23b3a22dce7106e235b2226c8f3000d0c6e099812d1831020609880808277325c09d831a85f71024c9b82fa874b08844244373889e1c62182c6b106030c046ba83731af50c061b88ed085f7119422d42498aca164412442298dfa08a4182830105f6001c01880f1074a08642268411207620cc45b92f700de0d24523483380625972226c0070062113c97b844d116d1bf6182830107d6001c41983068d8339946cb83771edd1246a8b8c48863338a418c8d72874b08a41828301000e0bbc1bc431986ee3b2a177d20d0ef6636c460821084530c14177830105f603c411481d302460c6404a809b10be37fc37e85648633265c1d7952884530c1418082fb00620c6413882b9074a0ebc11443a5800e00c418396691066124481088030bb21f1a18cc30505de0c0417d8007074a187c46a88691ae60c5418c8313062e36446cd8d710d82341a46ac00705f60c04182861f05de38a418a831906260c5cb658e691c421b0468c4869800e0bec18083050c3e0bbc1b88ead062a0c6418983172d963c547408d2b0d830ed498343a5874a113641983ea874b0c14177830105f6001c01883a503ae22dc22683cd07aa1b0411491af21c2663cce3840c889b0bec180830505de113443448b79c6e35f41bb8efc90d3001c01883d7075a0ebccc799ab07d911361e4840908990e96182830107491b0600386c114da0634573485f81e2109a424caad1a9a356a182c305030a0bbc17d83c9039a212442f81e914da2af49658dd1062a377a42fc0310be21442424c1cd039e0c0417d96f683db07b4360c1e914da2af4a328ade860b07440e681c305de0bec1828491330e37445db8ddf32820c4c6df4305860a0faa328c00700622124bb9430583a207340e781c306020c1417d8031001e001c867885f0ca21b042058473042a113c9b6886906fe3c2c08a88d68d831c7c39280f30f0e170c35e86c090d31d4455a8e691e2a0dcc7ba485f800e00c4c148be710932efc1b98c1090230f046e847898a6e2d021dbc647075a0edc87296e511510d861b08b5e8dfb1ca41f5467b981e1d7c60346758c8a5bf2328cbe917820dcc609461fb01a35f22ddc8832d9913fe2d585bb03b5106e18381cd002d0c1e20d8e41060e3c5a239c883081a3d3c72983731e1511962328e5106ea38ea232c37706e23c2222dcd811aca0dcc6c7444d8062433cb2e8007283e220c1f6cf4f1ca60ddc6c843a5800e0de6cc98db08493092472e8e3d06ea359a124c2491e1a0dc46c9434b9cbe36541b88f0e861b397c7b383771b290c1e1bb8d8484930dcc1bb8d82848b14ec29f8a4683d303c457441a7834e2d5c2998a46834f151c2978a42834b14ec2978b4883272b342978ac8830f03c42164145b0522eac5cf8371175d048e2868006820f387c6af83751c25040e41083ea81eb065401240e58da23a72003c03101e2001c58f40dfa13a14ec3898192800f001c06f40cd88e62c5a003c03101ea2c9420883eb03ee113401883f9151203945908737000e44dcad9400780620fe4544862107d60fa40728b2103c6173c4e889d501fa042c083810314762c6c4de8b190a76511c4dc85e7128625144a481a511da41dc4b481f1019a001c4348811062e5a2c0c395e7162d03d601880f481cb00c406f80e5164a03d68ea8a8881cb037c0fb901107d5037e06f806f00622a2206fc0311581035e3c38856810365ac64b812919a901ae351872c8003035c07a864b01be08ac07286a30dea091c31c8815034e1d3c1f4992d0d7a1afc41d8145123223bc91e800100d602044fb406b845601ac023824506a66642035c86300d60092000c3e9126207a400040e581ae03d432583e9325a2e3c02e82a106a5035e06b82f301ea)))) (q (q (ReplayFast.packedGroup 6 0x198e544969d1476622c5608b2316321c4c33183ef07ca4ca47b546638046646459240cd964a2c8c4058b211f3e033232bc04133f118263bc822d0bbb00fc3e4412d9a2604b4659458d8f0e215222fc45f2b9515a62b48e8b04ea31e22b4c28313c9135626a8e4e8a0709f46cf44d59c2e09f4623446191fe13ba220c2210737270457443819cca388413e8c4e86db2bac57783fd15790b4e50a82d31ee63c4c1ba8d98864f3ab46b983751d95033e0678a4c804300841eb4225801e22844244081959e0fd459a404782c6624a011c023070261d2011c36d01e2008c112860125f211842ee87dd06da0c9cb5d82250c5e18c4976802304c2180497c86eb20de17f41c080f10c8e011c1668fcb07363e9c0408441149502060408657182d110652086b10e263c821cdc51301664dca023c225064e180497c906f0c620e040788047156203b4054992f1a4d0c9e01182250c020e6c97c4225804603c41128413004603c41128309062202b497c881d058908961b68397337217743ee82250cb63f4419381c70ce90ede32384112d010c9e1b683970046098497e8502844b008c1b680f1064e0e5c1124327864e008c1cdc0f108250986078934680470edc13085dd0ad2196c1c086770abe671c40a80f10046260c1b687a30fba52fc3579083073607acb17849d03a63f421dbc5dd0fba52fc1b6898328f6671c3d1889884c309842ee85690cb6008c0788647076e60bc22084d5339a1632220c6fb0c8e671c40a84408b1b2aa497c43b7876e15a630097b325f10ede1b6839701e20edc30487a50a070f544eb43b78bba196c1b6839700461f74a5f8381130603c41db99c7274e1c84339874f11890edeb5d880113e64bec3d1868325da157c35e849c84c30c9c2ee836d130615cc3ee94bf0ff6008c13099c70c1a41bc1c085fd1fa24d14078918b24262e62130c72907a65ce2011c5dd0fba52fc1b680f104c24bec3d989ad0cee25441ea802287031f342ee90f930e2671c1c0836d01e20edc10e95ad1fa2180497c92fd03321f2c230c3970827163450c43b7a126177487c9871338e0e041b680f120de658440e839714310e062ee90f90702671c843816b24e90e06078934730de154c0b58fd10c024be4966836d25fa06641e987ca86db260c2ee80f108a2614c1c090f9338e0edc1b6860125f2420c2098663279e1cf2209c21f07010efe252810b0a4a4aaa1c7c9210a050db61b683810bba647c7e8436db37603c44c198530702177422890f9338e0edc1c78309059a268c34e836d2f9e1edc449438fb0a61acc07889830702177422890f9338e0edc1df838f13450efe07885dd08a20e0487c99c7077d0ede15382ad0db21b7c188830927b223121c0d85308a2260c3ee85dd01e2191c1c08413076e0f4415386d90dbe0f2c462858d106215cc87283670762005400d84610ea651ec2b4458d8e021bd41844569b38e0c221dbc4130702614c36e84130702614c078881d0ad217743008fd1103a185430684130702614c228898301e2191c42883b70b1a1a421dbc647338e1a5c4f090c5076e653c9d146dd81e24be480490c7134619a450c46919432102434e98348b1b191c1038a1927461a744624569afca431c4d18a188827614c15683588703614c371835930a61b7436b8983118a0e3c2ee84511f3e671c078838105990e3e7e5875301663e821c0d85313061b8c36e83590dae23142ee84511f3e671c07893d906120f4c1b6d6772f1e614a16ec943143d089e8ea8a30819f033c07888fa819f21f4518880f019e1e3451040cf81e2210c2b48a2880e30a8c1a9403993860bd2013c027053e10eca418bf1004e0bd414f843b0b1a0e044d895570ade09347f98bf317c22e8401c8bec804f0a7c0138071019e0bcc7fb89ed000e15cc2ba836d305a25e44c582d3179d033e14f802700e215bc2ba8225277e033a112c60d0bfa1a9c38e40cf853e009c16e807192620bda013c29f0ade09347f9836f00620e541c0839705ba0bdc62a8bcf004e2fcc5f6822517162f845d08691019e05e4bed40278d460944013856f049a3fcc1138bed044a2e2c5f08ba1071e104c5558a73014605e4038922685bb17f42b7824d1fe6182c27982dc849b09342bccbf5006226ac17f822932620bcc2bc48378692292a2bccc0518161d945ee4417882e292a126ca670499105e1a78aec85bb15bc2bc8b4b18162e2c2638bec849b20dc02082dd0136093216ec417106e25cc1738bcf2d76648c23182dc92e720dcb5d8837008225cc04d963e92e718342fe883f0b5220dcbc8856f0b6a201c499483797ea16a42d9849d07d208a441b42dd8452001c2b9857507d60db4410897312f2262c37982dc906f647430685fd106e0faa4c5cb8517220dd45c44979974a30241ba8be492e72ff45d1837517c524cec0d8c10882f16cc2d484172af60bd4499849c882f16cc2d48417093a1a744c589728e3b20f4b9c44178b6616a4bc8849702ba105cc4982ff25aa2f3c115962917a60bfc18b8b98882f16cc2d48a6514ce105c2c6898b0d3a3e0a20bca6714ca08ac30585730b6617f42d484f312f224c4020849d134a202438e841694cf00c45fa42cb979e2e2c1658bd2882f405420b4a658c1617f44b984f304522fd2531d58300de4bda4b9c2ff17e90ec640285c3076225ca530c19d31bd) (q (ReplayFast.packedGroup 6 0x481c6508409119e0e840e7822518d60d7448c422581e20e6a0f4c0bb07d207a20f9c00701e20e9205dc3eb0176481c01883d503e64004a6383cd01e260b421f82d304520bcc2fd89cf044a0c341bac3f711050c360038f4f1e160dd46c8422587aa17940188185039a070cc919981241659cc4419793130e29b205dc03107aa07cc112993d01762122112c3d503e660b401883cd087e0b4c17980071426102c0f983cd07aa179407887dd25f6201c11289a285a710ec0038031126227b416942258812407453141f387d20f3432885e5000e00c407882290bf60ec41f6847d035e0c1c23983690efe19ac33c87db13a60894c259065274a40740f9830c88fb001c01881cd0cfe005a1f6c3cd2c0a0fb2239c5e50062199c33893a304490ec6003841b045217ec1e6865107aa1794003803101e20da43bf867f0cd619cc33c87db13a608941d88e390dd21154240847d05720c340d28ae887db0f342068883000e00c4239867f07d90fdea5c806f12320fdc5b549cf8c0646da4e1c517188a1fea4d8c2771cf125763d487bb05a1164e4ae87670b25257679287651dad244e97691f51fe50c160b68c1710bd09ee1628753277909ce38e82c4820f0c14139810704f6244a180cb7f200605b2139c301050209cc4ae49a580960eca4c6c00701e25bd2226d2dd07ea22ac7ee9131128666f4226498b81e22b3483c8ace83bb03c448c8007154e5fec0ee96e2930f00c4043844f000e220c96590b28f4b00c40788a9f16be113c3d24983831a030a4bcc06f153d071600381c50d8525ce00380f112e51e2629d878892e72a7c55092eb15291ede3db8aa292bb35bc73f83751d35249e00a94030369244e7318d6906ea38fa485c7511ec923ee3cc8a72912715bc91145278736591c037852690fb07840f18a5c8e8b20bc41a86990062003c0cd85b51f261e1a0cdd2190bee573c3a240f5833603d205fd679017d0ff65538aa307fa297213fc27f2631219e54a93c514b9217e113800686e700c41e4988506e51ede00380f1153e1edc55346c395461b0c5b0471d9ef21c741854851835e5c4240ecacd0a762b1a27ecaa315322a7c27e8a9a8f6f41cc55044c7806a1a34263895c8f671e9452e8aa72a1e2a7a3d2c00703c21e945658f7d1f5a46a23d2c00726ea67223cbcacf23aa2dba3c6c10315491de60818b6c827300c409c46c3800e03c44dd86c3159d149e12c8a94864f692c51941eb80462db40f59229064e2d8a0f5c02316da104455280f10c8607ac19385530a96153c5b18a4b16a22d14994862f0ba6031c366968119c907ae011841116462d6c0f58b630f8e606c0118b6d154a46044938fdd1f72147c2938ad103be1de452592411d264b7c1f887372e0206a459b4779804662345b645278bbe4604493891b0a3e03c41bd8bf3166e55d49598d4f088e1cdc90b8b5083d718bc89f802316da2d6c5528ad1311a292c0f58b510aaa0d5c5a243278b962c8c3cc925f154907ae29381ea85a70b4c193473d800e03c406181df26ea51745b3473b9d8a3db41958e9c8e3b02dc7ec403f8f761ea401f82d08dbf001c0788a9513762a849cc8a9e8dbb001c07880c313760dec48c46c3a6ea2d9a040c06f159e2cd404098f08d63217c77c8efb0eb23bba357c16d182e033a356c9cf0e522892348cf9f23c6152c9149312819b1ba486280cc8cc70014bd0406780d2019c82996508b6300b4c8594e68ad30d3c100446588ca117a26ac56909a9167654d8525153911d629985451679089e51e8227149602348528a30844f02345188a3d044e4f14524444b8dea1e1a113c201147a008c9038a4707e24c7c5228a21011a0634c788a30840308045238a4d14420234113420188960804522444b88ea28842ce8a3d011a112c518459d949a29240468a3114420f1451d8797230111d6510864b08ea28f41e3866d147511d60468a31234e2932225d36b149908063258a21089602343258a311442293452589d124022dd20ffc40503fd023647d8475149a2884100859d07460f3c519821b081602322cec475149a28845ba820088eb23ec8c588fb07df008c524824b849628f4525880d07de291c8af831a87df092c51e8a21149618b41f7988b14620f1451d914b0f26261c4c68fdd127a0fe49518afc87df092c51e8a21149629142e5880d21360c6a125ca4b0fae0fbc12591df14890fbe52388fb2c9a28c2125ca4b14424b3410d8a310e764b72100c843089d033633486ac80a3014458d862f019a46c451d8533151244fc7cf8ac1163207ae31580c72a6a219c0c2890f258903360288b1b001e2a24317913f2f9a03345608a3b004607ac0ef8b250b3a2c8a066cb21162e014458d800f1512174c3178007227e196cbe68ac11476157c0ef8201162a0fbc066841104950fbe31788e7161200fc3f586ff107901460078a892d3a28ecc458ac103be01440f58b210d862c6429f862b018e198c2d8956f224e10743c183ef2d662c5c2e8932113aa1fc4456891312ce111c2d1897d099607e448584a308e90fbe59086c707de1b3caf48ad88cc71f4c3eb8b2500be2c522d8d69d14762a243618b19018e622c560853f03be06142d8915880a3174ca3d8b232d3a28ec54485d30c5e190c58c853f018e1c4c331854f08aa01443488cf301da5f4c7d046918ade5bbc7fe94cb3441) (ReplayFast.packedGroup 6 0x540c710419b828a02dc05e870904da21a409380d5006636c20cbc145016e02f438483b302d2053c1368869024e33c40cd8035032e5d3c06a80a31a3d065e05b80bd0e1209b46e8888510de040c0cb419b828a02dc05e870907663af469e833106523d64a818e9081a3001c77e8ee7098e1e740684145828a114c0208031054a094c0e986672a5625aa0a2c0b703a63742083c2a50a35032e11480b7000e0df47d98233017a0c2a05bc107019602dc01e83e905ce0bb41708007006203c40a2819b05720f5c0d983af077a07ccbf186af0442075c0e681712cd20fb418393a511ad07ce08380cb07d20b84173819b057200c401e83d7076a051405b95052b8d066e0e98031020e00f41f483d701960b9c170819b075e5d0a0cdc1cf03a60fa42484145820e00f41f483eb05ce08a41708031001e001c0d7814507ae074c0e781d932fa14b40cd83ad119e0dcc30f419b835e192410a920b27de016c30789cf0172024446b4145820e032c01e83e905ce0b8401882b907ae0ebc1da83bd028a075c0e683ed087505160d7810732fa0854bf1852c820f02dc01e83e907d608a417682e10062003c078810707920fdc0a282b1033607cc067884502da102ca1889cf11364e220f9c40b06fd066e1f481450562041c05b80f107920fdc17682e10432033c253991306fd05161e480b707d2041c0d782e705da0b8429693f932fa0864c7c80cf0d7e58042534107820e02dc01e8031010e1e5c0838031016e021c31083e907d621f4173800728ba25643d2894520ee07bc0c29127079259742dd4107816e00f415a83fc819702dc01e82b506da02dc0188510816f00f41f482e705c200c4250819b019602dc0d799df060902de06580b70cce15a4335819b07d20fac25088150c8e00f417382e1000e00c40f98249127e0f5c0e981cf0fd24484ae788c1020e20d40a28aa883e7032c05b866b03360fa41f584a10e02205432382e704520b8401883c931f20acc1b481cf012a07cc41a814504e5032e05b866707d6128440a8753002615ac13740b789421d4c00980b729fe0f2491d40b787d620541f484a101961c0406b819b007a0b9c170803105f602dc2048305b2fa63e41eb40b780620fac25087532b9e205432380b730ee677c1e4824885f70bec01883e907d612843a995cf102a191c05b987728c6006c0cd82e705c2001c239810685f70fa41f584a10ea62054323803d05ce08a41708031106a224c38e4249807a001c55e8a6d03be2baca2e8ae683371284380824903360f2417d840901ad066e12483eb07d2066c25086b30ad200f4173803107ae1fa48908753075a518c0f986b30eaa1bb217dc66b07d212849fc82ed05c200c41e482b106d20c141f482e7079209240cd8007039a0bea124c3e907d620540cd89d30452273c01e82e709424fe438082ed0062003c00380f1035e677c1eb88b1041e07343a9801b08e6439440482488337128438083eb0062003c41a86990f0e066a2b4c4a10e020fac1f482290062003c4ae973e894300c41f588152d4600f41f483d70a5a0ac442a87e306d2216432382e7000e64442508307263208143a244a187d6205442c99112b9e00c4b51803d07ae14b414d82b110aa1f8c2de85c10c8e003c0e685690c6e61dcafb8195041612822b4c03107d20da401e82e7000e518c1629389002d14b61f4822905c210fa248c2e70245120628f853b0a5e2d3c9f58b58887f10fc7b68f6b0eb63bd2068c03512823fac068447d80661242239c0312b725f0c42b40d78062003c20880d688b7001c07888f116650dc66368371185911062dc86bd0f1510febd88ef90eae1d9477d443b83761924bfa43ed800e2f9c5df8371174d012e025992487bf0d1c53643b18e5220e21d2c6730cd61fac474407180e20bda169c2d312a229421c0c95128f10b4e078945084eb1bec396424d81e260c4126922902d6156c2a993b4849b174c07886430499093e2e9863301e2190c40a84bd0a5a17ac126c9eb111260c2112c3431dc105160038031028907a6018803d07ae0eb41a9800705e6106a05dd8590c1656f201ec0bb007a0f34419403d806202ec1ea803d11fa0e8416985e501e207a40d781db088202ec1ea803d0742179401888fd079a1ff440082d303d206bc0ed864907d61e8c41a86a7049e08a4a298ff7200210ec00780f104ea658497d8b111132081495c8225049a158a13ac0f1019e0fdc2b484a704123b92112c0f10cae13bc2c883de83db09d446a403d807a073416983d5000e03c411083590761079e0038409326e5b2a0eec0070702314c1d2837104ee365a01ec3d505a60d64091803d07d208a418580bb10020f341ea81cf03ba24fc11281e883bb0f544aa403d87d202ec40083cd07aa0be41f6803d03ba06140e781ec83bb0fb4091403d87da0f34018803d089e077201ec3ed07d20be416980bb10021ff41e683d50bca03c41f592fb2a5e298c1cd86490062003c003893f1aa600f4430923d08b621c45dc81e71f7a00921f6c3e905f20b4c1ea800701e2073411083b194c6187a1d2cc5306e235bc1418c2a85a70fac05d83d50bca00c400782d30742233c0f442d381760f34169840b10020f5407883a5039e07a411283f72b8d0e962f283cd05a600c40078007119e16ea169c0bb10020f341ea85e50062003c00380f125f6))) (q (q (ReplayFast.packedGroup 6 0x6140ef8959128e24f44a18fdd0062449c31b8783105e18ec8ed83c923aa2ce495184f903f5032e1f4808105fe08a407886c3159e2d9c3bc91d516de017c59a8481089902061f48229006203c406586c3159e2d9c3bc91d516de017cb9f80812cba06140f340cb800e032c363823507d200a4018800f018604bc0918351028a0354376927b026601f40e680d707d504be1f4802901e202f4073813300fa077c09781cd224e1e0c3f9897712fe41dc86881f112b218ac5a64133800e03c45668ac70c42173c40e9447332a4e444a28ac30fa6427456995e300be2b42097ccc5000e03c40ef81f120ee229c4a2899312b22da467387931049032e09783e9045202dc01483510766032c08d80e701c602f4003803101e20fac31b813300fa07340eb81610792449cb6990a12cba062c1a5413390fa03c45668ac70c42173c8e7944681970fa4014812f06a221f406580c2825f0fac08d80d51026051409781330ade176402f80312042541420784d482671b3c09c412f81aa0514014807d039a1cf406bc03100be449c04387830b9e5e2cb2040d5828a00a400380f115d230544ac8fbb0206173c0e6894715ce2bb4893893d00be1e0c99b8aee819f1f040d0406382d632e2014c031005203c41108063089e2a841f58031005203c41108063089e00f44dd87b7154e173c3e981cd224e1e0c3fa90a923e5018e1f580cf00c600a4078822107d20bcc08d80d5094e023206ac02901e2088406783e90062677c20895150412215c42c941f0b6a1aec1048203035e00f4018800f039a05140c18241119248e441a8637061a1b749b640cf87d20fac0318229019e00a407882210062677c01e811b000e035403789bb123226341bd8b5f2e7e597406b845a81ab00a407882210062677c01e8229019e0354b9f965d005203c4003822100c6046c48c835d11e2035e66f8c6d041204a40e6827281ab03c44b989ba819f07cc014c3eb00c632cc05b8dd1023630fc1f480291a2604a41948dbf0062033c208856b10bd00a641080b71ba2018c65980d705e6377c3da811b187e0bcc6ef81350452382c4108029016e374407880d50972131409740d58de6028c06a888510de0c4c38d8dbf0d0a458c70240d78452382c08d80b71ba2018c65981231b62035c7068133097221044ad88b9300609c4a7593d08267046c61f8063196603c4c958dff026e131452040d7865636fc82187571c09018e08d80b701e2035c03183e907d60be411488211ba230fc6d88ddf2dee382c6ee88bf10de0c5c4208d130eb61d9c25c8e0d025f4f8c6ff40d787d20bfa031c0f1044200c400383e905f2066c09999df039a0514031829b2cba187c97b80b700de2634d1c406383e603c411080310266677c0a281cd07d2035c074819b05f2046c00382b32cba081430f923d00de018c4c68273025e31b2102c3e905f203c411080310266677c0e6819b000e597497b861e83e703c4046822082670734067819b07d20be407882210236001c0998209272a187c139812f06e2313a099c0d7033603c41109515007a00c40998575247a07940f987c7105e62ec7c741f38ef600f40188635283a637c41784d9070d04ce0cd80f1044200c422780071fc642a4b6540d781e2088401e80310266035c22787b681af0fa4114819b006200f409987c7106a0be4a8a882f039a52647f183ed0e3a03b40eb962f271262040788221035e677c0a280d7040a185ca0a84b731f24e8c34c9457320d035e08d800701e2215c06b86e10d325ef42c8834a8267066c01885d9026607cc1db413381e208840e685d9293262040cd83e905f2033c09980a9104607ce41a83ea826700c4227803d03e604cc55141f38bb208a40d780b70062003c3c28a1d0c06279a099c031089e03c45508031089e046c09983c9076a0ae44e041338b9e1e0c0038031299e2a5c30f82730fea04cc838419b839a066c1f482f901e208840038031060e22dc0f981d70532092416499df054a033c2c7812f28863462164c007060e066ca4c803106cd0a9601e811b000e00c41e499df075e113c15c88fb14e9092614c800707d20be445b80b7063203c41108377062e09246834299800e0fa417c88b7016e0c640788221062e352c124c2090629066e0cd83ea83e7046c0038c4f185a0ddc645419b87d203c4110803113a6104422781cd007a449c3db419782b232e20a2c03103e5046e018803d032e0f5c08d81d3028a073c05b80071ba214341d783ad0781065e0e980b705560a644cb414580625c2a08dc11b03a632ca091c0b70592066a08dc1cf024602dc05e81970452051418582ab0492046c003803101e208846e8850d0ef6230401e8df507ae0ebc7554123839e09240e982ef028a048a139c39d000d09b63bb87c88493051400381cf0e31065e0a280b7017a0b2408d82ab06a9046e08d8145017a02dc0cb82c9059e05946d841f3807a0f5a0cbc11b032e051405e80b704520c2c0a78d4706623dc4a8183291d3d066e114830a8237065c0a280bd016e3b1c11482c902ca046a0cbc145017a02dc38483b3029e05a40cb819b1c52347c7608f850eb23b24a818e6f04ee3b1434d848d0d66612a0cdc145016e02f438483b304da05a4434819b098a37fa0cdc0a3028a02dc05e87090766053c0cd888510de07cc081884083e7346419883291cd2) (ReplayFast.packedGroup 6 0xd2e0038bb08633001cc174315800e2e62186c0071e490c2e0038ed8860b001c7394301800e3b5a17fc0071d050bee0038ce285f3001c65342f3800e3912177c0071a350bb60038e7c85cf001c6db42e1800e374a16cc00718c50b5e0038d308597001c68a42c9800e325215cc0071d6d0a960038d1c8533001c7594293800e33b213ec0071e6509ce0038f3a849f001c7834249800e34da11ec2d901ad08d616b80d680d7001c03590150dee1be45ea82cb0c2d08a64a8802e844b001c3f586ff22e1088e4dd86cd042b2d040378a98842701bc5ab4211895a4e4a102c1ad004907b6003983109ca0c22052c00717ed00be052802e83d3001ca3c41a1a21a00fc1eb40378cce19cc2ee402f800e1ca4017830f01ce0c2425c882100a6363406b8e4d108200dc0d041e7800e3c6a0d0c95b117223b4c73417d81ce0d62067c0071e71014e0038eb8805f001c102872903d20c3c184817d005e003c4658053010a0172029c00703d900be00788cb00a603a40d086390436198426f80cf0f5203a4bc28639043619842ec98370c9203840078863071647d4b3784df0e5209840f380e7039e27d4394826101c203a400788630c9212e43f68751081628e41088e8d18f63cf40178f468423113c9b64205873208120f4c0070e520c3c07381e906120d6407383c905260884204881083db1ca40f6830e840b001c1d841ed81ce0d64184402f84fa00ba0f4c1cd000e1ca431c81e90706007a0f4c0070e520c3c31c817d0cc2137c0f6881901d207a4102800f034200fc0674205800e1ca418780e706120f0c1ac41ed800e1ca418780e101d2039c4ee417d800e1ca418781ed02fa1a4441c417d839a05f20f4c72904c2001c20683d882fb001c394830f01ce249c0f6826102fa07a20f9ca8900de2c7a0f6c0070e520c3c073830906b20aac02ec00700b907a620783d883cf47d452f41dd891a530ca5687b90dd9074600399b2838b001c1c0419b87e624620c5c0071a4d061e0038ee08307001cb948e4c82eb001c7444145800e104a09cc0071c9904ce1938a6c825f001cceb4123800e1afcc43962d061d046e23183dc820711a42619799295d03c634c895e81af001c79b40d5800e0adc1a18ea312a23b6a068c0072c2e254412740cb800e22243198a532c2d03060039474817f001c5fa40b7800e3cb2052c00728a1022e0039134810f001c6f64081800e30d203ac007107101ce0038df2807b001c63b4031800e088a014c007333500860038224802312bc2754007823600a41f48011030a020410c800705fe0bcc98c8021203a00f4018840b0822215400080f1017d00f61f4800705fe0bcc014811b010208640b68011030a4c6401083f1022a03dc80e803d006203c4cef844f142d0086018800f05e60bfc0d78219007a08a41f5821304224fbc12089cf1fc608f401086730601001e01e808700ea00440c2808107d208a4014811b000e08640d7901d00e602941a89827028a0fac854808b05de5b2c1da81dd14d9029600881850052020410c80070c3e0bbc45b4073823600440c2802901020fa41148127000e00c4cef814506a23be430f966700e5021e00880810062021c0034075802202040188007007a01d4043c44f00de021c4c14075807a020401483e9067e048c06e8031001e038c43180e70022061408d80070432076c80e85d909f9004601e80c1002201d41e483de80eb00a404080110c920fa41148127023602dc01883c900ea3b1c5e78c611ae63aa437e82f31cde07b471440758052020400880c107d2049c08d807505f20bcc0528c2d203a32746b59827014612246cb40a5805202041f583e9045206ec1e4808b106a0bcc17c8649024e046c01881d1014a321c6058cff1cce028c2448f6b274668dc1ed40a583a200a41f48229010206ec1f583c901160be410c889f0062677c08d80cb042a083c0b783b90c1e0ed41f4802905e60be40408649024e046c05b8deb0b8662ac39d87570d0a352462d8d011cd2029423e40cb80520204018800f022204540ab80f5156a1d441ed8f650ec63db2045c219139e07a4108407580220f240148081018219241f48229024e046c0188d7d1df22f7437e86f300e60bfc80083a119ba028c068407398d239ec02b82b900ea38da008c011011602041f48029006208a40078145108a0d440bd840b113601ca045c081005208646ae401187d20204060811b005200c420883eb00221b7a039c0b7006251644d281a0802300c40d78219113e05141a88649045202dc00780f10ade5cfc44d85d9240a022c4618f7f01f20044232861302da05d44ae870700e6039c7e495d081830204003803101e2113c03799df166600f44dd837b16be021e040803133be0fa4014811b016e003c10c81af0bb24814045898d2f5a00447568d2b062e05141a88ed2810300f4043808114b9021e0408aa3018200c443e8087153e07143d98f7d0822250c4a384f91fba24f4211408787d2020455180070f1a219c01480c10b9e017c5538f7b12f6211c363861d12862a6cbb889bd27e6061a040c007006203c40658081010e2b340ef945d16be0fac02f968e8103032c2e78081000e00c40818959128a251c7dc893d230203545658ad10c6e262c0c291270c761e0c1e491db15850356065800712b225147dc91810102030c1f585cf212e)) (q (ReplayFast.packedGroup 6 0x192c54c80cb0cda0f4c58b40cb968607bc5a387d303e22cfc54c80cb1c3a2d12065c0cb158a462c10a41f1842a174c0f781f1167651ec254ca3908eb1d4406741f183e22d140f785a7168d07c610a84750f7e07c223ac8e72452174cc69807509ba3ec20f8c0cb158a07bc2278a9883df032c562821503de462c5a241ef81962b14068c21500462d0c54c862d23322cac3eb83f303c2213c70e8b3f01a2067458b87932fe103460d7862f043657dc39a85df016a40f42c5964f2d761e0c684829d30565ba2065c10501a22a645a2862d01962cfc07e81df042a22ac4579077213a24840f891c703de02f459d8185207a1e0c41388250be61c24ce98b3d08ea4d32068c21501962cfc2e9862f03ee049c4f198371686167c5a3907508a213f4068990f0d3e1ea407987290ff6157a065c21501962d0c0118b4709521f6425d40cb842a177c0658a99168a1e442c040cb8b3e2d1c54c81df024e08544f1863308a213f440a869f0e12032c59d86232fba2c5c59e87ab0ff65a8cc618b2a819718cc27e85910cee032a2cfc7d3095327c454c4215842a2b145a08a9909522d0c4ac8943108e2d1c31f859f16561fa44a290771fba4cfc0858b3d00be2cfc7dd8b1706ca20544f192190ff645d43de8b3b00ea5cac392463f842a2b145a08a9909522d0c2cf81431689167e5a08a99042a2b1425499af168512a62cf84a91655167e1d184bb879a2caa254c4a91fba085454c91e7158912a64a1889d1682085454c8ac50c423df40ef8b3f07a612a4c358b448953429458b43278ac602da09dc3f11b4d04ce368854518fd01ee099807b15d229b41cd8abd02762b7c1938aeb12b225147dc83f907ca2bb402f8ae723020f1456c43e5949e2562193c13b079a2b7a09dca6d00f60e6c55e81df15d218844e3911b07fe4d447ee8ae71286194c8f485cd15c2287c2a38ae324f628ca099c07b07362af4574951115dd01ee1f28a6d00f604cc51984a9027647d410d8abd03be64644c78aed0fa649d4575413b8952177c5368133146601ec571835906920c9cce5940b08aa2af4be9813a8953153c2aa832780f629b4572873f02660c9c519884306b20d243a8810119b6505c69243e594da01ec1f28aeb1086192c33683d315b10f963f78758826762bca6c8a6d15da01ec571813307ca087c9238ae715da202c31f8aeb2ac61f4c0f085cb097625dc3fa43e595da04cc10f8734826701ec536855b0aa62b84be38ae480f71d6c0998aef00462bacb7486ed07ca1f345708ae30a6e008c5758ae72e66107c576845109021e0c7a8807b0aa62b921f2ca6d02662b843ad8ae315de008c575832714660f94573973315da114413087830e1256021f2c75b14da0c9c577802307ca205425e805f07ad0f963178a6d02662b843ad8ae315de008c5758aed0e2612a41f280d689531c4c29b8a6111ba1074a5a84a8826704cc10f8a6d0eb62b8c5778a3321be2bb4130868f0e122b94bee918b157904ce536813315b2176c3ad8ae315de008c575907515da578c389899101ae245c497942323022b9c317970d064e167a099c75b15c62bbc0998aed0c660984b5f91b10e122b94b588a32826729b43ad8aef00462bac099862f11ba46c43b3413394da208457780232ac61d6c3ba9435217a0614099901d18291dd6536882115de008cab1875b043e1d9e19390bc8eb73e7c577802315d61d66b7486ed04f90196436806486e30dc432496510a4e0c123aac36906ee09ca15fcfe3094104d614982bf026a00f23a9d5cf05991d1654d806f16991cf60af80728e7708447fc91ee8e3b0884039471b812a017238cc22b045e00ba383c00f07a627fa37fc63d06a11bf625295e08de702f418846e983a208d2372c6691c95117e196845f01e908d60c3823502711b86c498030874b035c13e8757019d001e00383a48dbf001c3c046dd800e28d22c9c0070b251b560038a568d87001c3d346bf800e522a2b6c0070ad9033600380cc8d5b001c35646af800e21ca348c00714b514c600385308d0b001c3ff467f800e1dd200ec007003919e600391708caf001c9b04651800e284231ec0070c79007e003801e8c3f001c372438d800e0e320c8c0070321185e0038a088c1f001c9f645fb800e1b522f5c0070f2917760038a028927001c249429d800e0a722ddc00710ed16d6003979c8477001c11d4429800e10a208fc007023d0b0600382c08b23001c4f94523800e148a2b5c00721e515a600399908a5b001c4ec451b800e4bc2288c0073339143600388a289fb001cb0b44f9800e26ca275c00721450b3600382cc89ab001c64144c7800e26a2262c0071d2912de0038f808943001cbdd4491800e206a188c00706211206003966288e7001c6284465800e525a22dc0072919114e0039364889b001cc18443b800e331a211c0071c29104e0038bbc8817001c5c643fd800e2e2a1fbc00719c90fb60038e8487d7001c79543e9800e20ea1eec00719c10f6e0038d2c87b3001c75743c1800e3b521dec00717d90ee6003883e876b001c41e43b3800e34ba1d8c0071e510eb60038edc873b001c63a4399800e3cc21c5c00719d10e1e0038d348707001c5dd4381800e38921bfc0071c850c3e003830e8613001c184437d800e2f321b9c0071aed0dc60038bd286db001c5f74369800e36321b3c0071b0d) (ReplayFast.packedGroup 6 0x46c42d7821d01962b3c22481df0a565b020a0cb6713762b3c0a081f1166905060978b5913762b3c0858b67014e2a8c29787430282017c5b041418b8e3df493689430b464a32053c14116da2a8c12b8b6f0372192c33680a683732a8c5b389bb0371095e0a083a316da04bc5ac8aa304ae2d9c4dd8acf02160fe499f88ab1fba41dc898909d12863df41b14257825e2d640328a4929b20f246a18b4f349a01ec5678347021657c20a0cb35025e2d640328a49154627fc0a0821f0432095c5b34141966a04bc5ac806514922a8c4ff814116ce26ec12bcacf02160ffc8f38257169e5e945b0927b0b36032a0a0cb3516da04bc5ac8065149227fc39a94d916c22d3c1cd83eb159e01fc590852502810fae0978b591546077c0d49780873704bc5ac848f019505062bb836f0f3a1f1c1f5412f80ca29240a08553025e02da0a0cb67025e05045678aa30736171c2f38b3526a6251483b80a707c3189c2bb898321990e6e0978141159e01945248aa313fe2d841f080cb08522d9c0f886210ca62cd44a1841f073507c60328a4915460ffc0f8442980ca29241f080cb0aa248a45b0441f8aa2115404787e90c49023e2ea808f25250f865b0812f02822b3c0328a4915465a745b386210b9a193c2f38b3507c2017cce18b6c87c30194524969d16ce17340978aa30c42193c4a18141159e0e6e4238b6e825f04bc28f832780ca61bc524412f825e032c2a08b66825f147c0a08acf00ca29245518455064e2d9c29d8b4f121a04bc2f1809732ae250c24c86b31fba1a6c8f386e707922cd2193c51f00ca292491483272d7e18c4b6843278a3e019452491b10bb611540478499009e0124217843523f24b642ff86332656401ca6586ff062105060328a492b5a26ea032c06516ce151c03289bb159e2a8c5b38141064e01944dd812704420e6c5a785491bfd0e6e551806513762b3c0ef8b670c4203f46e080c727ad0c9e03289bb159e2d9c5518b590e86370a0a0c961019501960938aa3064e60941f0839b16b204043a1917f169e107c5b78751065e221c4b18141027e43ec3b7806d017a1b1c384806501965fbc492821b1166669456740658c62176c2aa849f1a7e288c032441f95460e6c5ac917f169e107c5678f9f008d107e551839b16b245fc5a78f9f06ae032a1cdcaa307362b3c4479955169d0f8629f8545169e0f5e7cf80ca8737086c193c39b064e2d621cdc39b2db22d3a1cdcaa3018e12e4093853f0736176cada854f08aa17fc65697d30a2d0e6e55180c7019612e49668cb316c24c5c9e44327864e5bfc5a74327a2fe2a8a097c9ff2702287c7be9717025e292218cd27b01950ac62568223a656032a107d1bd00f5082e02e807302ce02da0f8c9ff03be48447ee89432e2e287c9a8812f81962d3c93d8b6081cb14ac22486cd0ba266dc3fb8743123e246c484896308de5d8c20e87091409011e0978047036a07c40724047808e082c1ac805d02ca673c293952902e9039607281b504170f54111805d056209f20dac07b068e061a072c04701ca0d6402e8165036a082c7c383d68417003c0e7857c81cb0cfc1ea80e480a70adc4a8805283e31c6c046834907a20396111805d030e0abc13e40c58e121c4c32080e70e89011e0658047058e20340628115011a083c384842706920c640f880e507a6082c2b280b6863363f4ad5420f81ae031408a808d0692011c16387130e8a039410781f107a6082e55081e10c5a07cc20892b3335224640cd820b2fe219943ce8b5e841f011c16387130e8a0454213806f03e20f4c0f98411269666a454f820b0cc907c6111805d04fa13040c340e5818a142c08a80cd884e02da062c0f7008e0b1c40680cb085a084c3a1881f123a246c898909d1286258ca5e87ad15420e6c31681e1067a455c41487450e120c9c086835101ce17ac1668001056a1c0c959819b07c1011e8c58815019640ec023931f0c6e12f406681f30c1e24644dd835d0d9a3c42023d18b102a191c0f88047011a0d2407287450b220314444961081cb109c06584b9090215940728f5283e31fbc066918b102a191c06586cd03e219e439480c5056e3b120f8c0cb09021d147aa80e5ab36107c4bc40cd902a114cb624047902a462c4dd870725f21cdc0f88521022a1d1c3a487c30a1a011c06683031161033640a918b13764be439b81f10a421d1c3838749022a011c3e1856b0e8a1e2406693d91161033608a84b5019a02f40718863041e4ecc0b0942d1a820c5c76040cda316205481d80cb06320d4403d8b110a4e03340724047902a4be43a387490f8616d42868a01085225bc1a182b713861a8c754804703d107c640a864703e21642290c213019612043a2855d2b1a14845af45a796f601d2109c2131539167e2a296488abf0f5403d44b5822a037425a8fb6824743a409142ed86ba0bb2294c7430a521eb438b89630bd2246c83344bb87a201ea1fdc71301ad085611f830e83e30314000802e83df0f3c03d40d1879201ea065c2150c9603440658b4307a6272a065c1f1168a03445a381ef07f6032c51f82151532278cd2a9839162e2cfc31788b483e3085406598af147d07be0658a3f042a2b140f78b4530e262345a141ef81a22d1c54c8ac5019628fc10a94d9119a2cea068c0cb147e085410f80232ada2d0c5a280d1311a2b12065c1ef042a))))) (q (q (q (ReplayFast.packedGroup 6 0x23410182b716b614cc1b692b90b750ade3f48407011a176c0a0890d022e04642ba8573179e1d1c45d8025056e0d6426742ef954a0b8459b80470bb614fc8bf8b5b0282153c1b642e1824e0e8c02385db03d6086c0d783cf00f6105c39c835932850b6e2a780ca85a7087c01b42cf88aa153c25a42cb879a0192164c349006d0aee22c95ca8573323c18e8cb4854b1cc4018428b8eaa04e212fc5cf0c9e25147dc918106c22b2c6f28b3084a3178c065424d885231f203ec07d1039055e204885a8263173c2e58ab68257562c06540678bca019a081c3db1851021e1708081050a021a014c021111200a439e8020805300a4126810305960a2c1c0998d005204ac081815702620d9434b83830826097c0104157820600a41458157007a09341658129006e0944010410382060a2e4a88130820700841458157007a093401486d5025200dc167812b07b21a5460e80210206116c128c16b31410936098802129c6055c014888902a662820abc02102ae0b24444815305f1055e0108157046f049c4444157804200dc11b803d02560f74098802106ca0bec23480cb0d2e03dc1fe840b06a6097c371843b13f60cd41c54131807a04ac0148c1d0042035c0ab824d06ca5f44bf08469120a21ec12882a502621abc02a828b00ed0a968218353111210ec138812700ae01da128c0d72fc2241443d846905b604dc12886af20860d4c211827115010946346828b02050936014802104a2222211bc16b05f1055e1ee82db06fd00a61498021007a08dc014824d00e204ac0108365054a18fc0ab83da854b1a8c065888902ae155c1778d51135a0a941958386849b00f401486a3046e04ac0108129006e0aec169836502d609340658557135a0b9c19a8329057109360108037025609341b242d3805201c401042bb92a200a6014805c851709c41a94029825600a41b280210516032c2ad8888851700a4010888902560d94010824d82d61202014c029046e008434e82a306aa1cbc0ba80cf066a166c124423780420a2c1a94131826204dc164412b8c7e04ac010824d0092058c0af805d0e6a0aec11b869b242a1364ab2423781ae12dc11b867f0ec61a12126c12b006204ac06b824d1be2095602e8f9f34123fca128c16b0fa10936169805c82570954350825112de09344a8849d02560df40268433235e032c53880650d9a0e221bec63f04a2093431286231309095612686a104a2254c4e287eb0a4509461268951093a12fc017424d8c7e254424e812b0d42008439889fd09ae19bc506872d09ba10ac21c86f7019609541288677073a4e341be845b14b211b4126842c88db21ac28c439d8042094414f846c84a309440104255893a1cc421c84dd0d4228344a8812b00420954128c531073a0944151861e84ab1274398842b019610e426e86a10e5a28344fe863f12a204ac010867704aa4e343204255804211b412a828b0f720174b96806502a61b341cc83ed066a0b5a33bc0cb11fe1b94236c45b08da0e2224ec12b0d4212747f98443087a002c26e88db0c83032c010845b005e14c423689fd30960e2224ec49d09ba1cc431286230c7d0df6205837d059e104a255c7910185127625584e7093918fe444802089571cc4312849da45e0172095c4e909561cc44e2895712a61894311812a886f127406541a5834a10da313d1b101950c061a183008c4b18cc02e4623a36201722f9c63911d60ee2240d27d01010b6616c848106150f6e16b846b07b5166e0a980728b130e842bec3110d3e092a2b5c3111fae11320b6c16d182e00da25ec07d158d120623583c087df0c04185846707810d9624d848085771cd4489427b8bca60642e1424b862258f422642278aea17b2100c245034e232421341e388aa032a046c92b04f60aeca184037806e089c1f78200806f080412587e9011a28c451081df134e089c225845104c220541f8869f2d46453c28f803706ca1fec52181e30b465b0201bc2270402453c40a824b2d461144130869f0fd2008c44985df036600dc33a991a8497089c100802300ca02344d384bd04950c6e36386cd2bd2032a113c201063615ac11383d3147515ae1e6831b9442291c032856b0496017c5228fbb063515ae5238a21011a25644a18fdd1462077c88d8a3c8abb176c06541e383c64774b4380cb1f3e2902290d22f0195140e7d280ca848b09145a68547148113061e88064897b1024225c26108a21a7c890844b246d085e04b805c828f53f400099ad0376101c963821727f2054c0a3844c84a701045bf99670cce10541294427834e3e9421344b58c861622247c21b0cc1120636f80ca88a749cc28b442f828e03b2214cf3f08d23d12210c93f05670acc03d441fa91e0a0c28143eb806202fc4b8439b8b0e1f2a1c7c5e12bfd0c9e1e9806484af2a9c0378b6a83ff025c06541f18936032a0dcc5ff0c220ed20a0c7e903764192097c09b0195029e8fa80ca80cb2a8c0328a49025e2d640538141159e26ec2ad8559008e2d3c49a8b6e828304bc5ac8743025e2d640858aa303be029c28f8065149203ac5b3855b019666dc9ea891b166a258c1e487ad00f503ae0ef8621084207e42cc85a326fa193a053c12f16b22a8c0538b6f2abe0c9c4dd8acf03be042c0ff92b101d617cc45785a1071d029e053812f16b201945248aa3102a0504319929d0cc2) (q (ReplayFast.packedGroup 6 0x1aa4a508013009602a430383b48153057c115804f0d5215e49768ff52942443431d80132eba012c05980a909fa0b343d483c9235e02bc38092db015502be0af804f0d5215e49768ff52942004cbae804b31da10fa055cf0312b902a605580a9085d02ae00881c7221a18ec146975d31da012c8d7822b2b8a02ac00d85fb0baa40d40b080ec815744342ea8011004a213405580af2a2a61dc116845731b21aec21f40b382be013c2bc92ed1fea1aa4a50801300961754886863b04560044adf920503b60094146829f01620ba4aeb8851102102c616680b902d9012ebae87a9221a18ec11580110e3e0bdc181882d0d06202422b804b09fe56fc902931902da009414680b125021b12025c01105ee061cbae87a90456004434185d5221a18ec22b82eb051a071c06e80b30095037632387e70b8502ce10c82c880970f24206998e8027073497681951f82443402786a9294218ec7fa85d50456057c059801300960a3414f82bb3436553c1f481950baa004cd0d82bb0792185440a8703259a0dd407c80370ac2240c464840e81674bb4886804f0d52528431d8ff51f8215e4115815f002203d4146829f01660374a219441006d02ce0e183c9032a17540b680b301620fa430388150fd6282c966837501f200dc2b08903298a103a07cc3c901f21034408415f8086057c35492ed1fea5284886809b0c75057e021801102be3f04352924d088a026c88691af001e067c38f81a0833f004404b84930136025c1ac415f80ea64840e79126826f30cc61c8137194905261ee837f05aa0f02008c0110041050e0fd92d9034904b67af846b1ea5018e26f8444804f3dac643846b1ead0046444812d004e0044031819f0d7d018e096802700c504b60968e1b005104b6013801103d211e405b407d8b6e67b2013c98900fa25441da4011911200440e280cb0a3e14dc29581fb169249d401495ad00ca059425e40118a3e009c132814902be24dc00881430d22146a008c51f004e09940af85f3038a01f409684ef002225320afc1490a3e009c0e280cb005e072c15081d102be1f540e2812d00e9074601780cb00fa1b7c436812d0771072e01788ff0d020d920a4c51f004e09940a4802f054655ec230414980fa23ac1da40278e461c640e2851f00fa009c3f581cb02be052433082110859072e013851f33a208a470d8254804f074401386130286071428f91ff045204b67f987bf1355009e0e887190a3e072c32298bb2eb212b42ba8027114a04b48ff41cb838a074428f842d14aa12c4c4e81ca83a301f41f441cb91b600ba0e2c88906a602640144197953a14bc550412d905a0faa03ec5ff0c7218cc0e5851f03a204b40d281fb2b7a438c22a8153029e01f41a9985500c904b60e286370c7204b497681cb04ba065c16380cb05de119c1ee823d07810bbe185823d07ed0b1e31c81cb038a00a40e885ff0c66065c4c0814d2b7a06920cbc1c50c7204b401481d12956065a12ec12d046b24ec01441d18c6e18e409692ed0396147c319803703a2032c010835505420a8c24d41d18a8614e45a641c58c6618e409685ff03961a8c28f89ad034a4cac0fd412d839618cc31c85ff025a08d40e2825d02be074212ec1e905fa538c0d2825bab7a07ea0e2d893038908d60e586330c7217fc12d8234825b1ba40e5851f0c6618e42ff825d025a06940fd932b2b7a26b44f7814f08e6126a096c037312607a4a71812c84bb072c31986390bfe096e370851f034a07ec99595bd25b2052431e41fb81965d5c29b8b4c839707ec05e81cb006202dc010802902d20a841aa41cb816e07ec05e802904b61a8c0e5425b85fa05a4444419f82be067a0fdc2930c72624c014815d016d056e31b8639009215b20a1c15b005104ee54e91e7028502360468b7102762da4163835e82772a9409d864b011a238209dc25b006e02345528b7100ca1f4c09d89f115a104ee0468b71154a096c41b803703f62da4032825d16b634e45a8853f018e04ec06582e18bb61f9209dc53f02764ea212ec8d911ca0f5c5a8425b811a07ec5b4806516e21d04c468ad1043a56b490f41fb811a2dc40328aa500de18844bd8ad0811b2a940468b69058e188456881df04b62c8c0fd80cb0b9a47a44a189471fba242488d8b3705c201947dd8b630ade1764aba844704ba150451b42e1954a02341638ad116d218840fd80cb0b9a47a44a18fdd03be446c17741fb954a02341638ad116d2281c0fd82e100c907ee17d83f1154a096c591808d058e2b440ef8b6912b23eec4a18b631fba446c0fd81fd166e068c08587e92c262d6a17dcaa504b6104404682c715a2077c5b482fb00ca25644a18fdd223648c459b42fb954a281c0468b69058e2b44170c2e105df0f3459b42e183be18841ff911b27ea4d447ee803716c6250c93d82ee84b7096c1708aa5011a0b1c56881df16d20ffc88d93511fba2d8c4a1819d22fa0bbe50f8b5085c32a940468b69019615042e682c715a20f142f38b36811b023402382e083d7536401b408d811a00dc0f58a0700fe0b860118065011a141401b42b7a602674a046c2b7011a2b4455299551f3e2d4215bc08d15a22a94065995506ae2d444478b5a811b0b8459b804705de2d446a7808d1f4a2d6c299960e811b011c1778b5105c22cdc2ed870b1a9e18c450381eb03761fa420381270c8e) (ReplayFast.packedGroup 6 0x641d491a50fe5056e0338b4d00aa03948f381a11155019e072805507fe12e4076815b06c25e94033806501f202348f388ab24a20f4c58f417184b206f4c198737121a2d5a0adc0f9011a656c033806501f202343169357030a4d8a033c1df0fae479cbd188ad1fba01ec49e894312b2019c092d10b0195019e25c806706c203fe1bd83cf163d022600888ee80cf45f40ce93c5163d015656680670b9e015431080e50112147c3278947127a1c742ab84b3019502260728acd0c42015403380ff011200dc11092b481131f5c2e787ef137e025401480e706a205c44ac8947127a12cc3fc87f501961b1c93d85e323f20224b3881250e52099207fcacd2b5201ea033c055159a03b4072806500ce067c03d834704b203fc0ad952d05ce054c182415b8bca2b34323815b05fe0db4b28415b8a82140c0c940ff868e15342ab8ac90a52032a07cc0110b21019e076864700ca08841ea80372cfe039403d83591b6a2eb4033826680ab2b3431080ed0c8e03945638a1f129e224407c8037044259fc29e947f00da03dc02a807b06b256a46108db5175a0194bdb965080ab2b3407c967f158e287c4a78891006e14f403689b504422514488881d01da01540328dff0aca5edc37197bd083a13343848fa309fa056c6594055958e2b3407c967f006e51fc4da8221143e25244b4881d01da039402a80cb0aca63943668dd7195a0cc473682e31b9101561388acd2cfe2b1c50f894f112200dc29e947f00aa26d41108947127a25144889077103a188423183cf1582437ccb1825f0bea0234cca87830d0e1754c6985b10c6e004c1db8c9e81f32b345638a1f128e24f440e80ed01ca085c06580ff0e6e068c97d80f883472b1c5668a1f128a068684e93cb011903fe56380cb143e25244b480e50f5a03fc03d419f87aa019207fc0cb158e287c4a3893d07aa03e6259806481db03940768acd15a643d44cf90d101f2287c56340f9959a43d44cf90d1270200dc310864d019626fc25c927b1efa0d82076c0e501da4dac25c83ff03be2dac507862126a24fd48a88361063200da076d36b16d62d4c8f390b5143d03960768b3901ca2ccc48c80f915862cb442382dc81cb03b407f80e50c66067c0d186ef1585067e07f8f9f006e03fc0728b2d22fe1a3c59740ed81fe039400880ed0c66164459691b10d1e00dc8bf8b2e81db03fc0728b331232188456180b9165e115407c8b2d143e14ec4a28949122225a40cf80370aa2178c04b995709321b1c20e801301da03dcb4695bd0e6e128c3b8876b09960cfc38486f281db039448c8ac3166603e4596819f006e287c4a3893d0a76559c93583f10b32169490380ed00c9067e07e98ac81f32ccc48c8ac301722cbc07f80e5002226f47d2803701ee151c07c40ff81ca032c0cf8ac301fe00dc07e8545034203e459941a181fe00dc0d0819f1586039400889db0b22112c59683f11b8903fe07298af0342067c56181df019603940088b3301721734b8b8b2f1286251c4a489bd1fba24f44b48b2d01fe019407685a515fa07e419083372d1503fe98f83d3166203fc58a41a1833e2b0c0658b390342068c3cf8b328347049c59c840503be068c2ac8553165a2cbcb43810b0b4a212a0d1c0e524ea5daa0d0c19f15862ce420280cb01ca00dcce58897252a1e7c5968065165e2ccc2a59274833f03948c5891881cb02340728919033e0874ad68b2f034606849e68b2c8347039448c819f2b5a2cbc10e808d23ea0cf459641a18196011cbe38b38833f03940468037033e01940d081a3165a14fc0e280cb008e1b3459c95df0af5071648c8037165a031c17041a38342039448c86310a96123a0d0c08d033e019401b80e512322cbc47295ef038a032a0cfc0e51232008c037866d07a62c520cac555019503960468ac3033e039401b9919032a2ce40118b3281cb067c072993715860234039821f166602e48df8b2f16721f740d089431fba56cc57e80f7034602ea0d0c9db1efa287c598927b1659067e07299371586067c59981cb2ed607446e28b2f145e2cb20cfc0e50bc60194561808d017206542e78b2f006e067c22a8551012e03dc24c85171f4a135c8fe8b2c81cb64dc56181df011a18b406580e516661734b8b85411372251ca5b85a5127a24240d080650d9a355cbcb846f16621e0c3c9841d314a2c520d0cac301ca2ccc06585cd033e03dc05c8b2f03d2068439b83252436032c046862d0ae2430c2af41a181ca2ccc0659717129225a42a087ad0abd039606581e9326e2b0c0ef808d03422cbc3a199b70a564f0c07289210b4a01944ce915d00462ce20d0c0cb03d264dc561855329b22cb429b81a10ae2103459c8f410e8258ec7fc8f4283d364dc56181df011a00dcc8c80fd069206542a28dc5167256cc7ef8b33165a22bc05e8023124225a40e599b7056e2cba072c7432b6e039459641d186921d0c8e141cb80ca2b0c36386cd0d9e032c03d95e9165e5dac8bf81c59f3e2cb20d0c12700465daa0cfc62123d2250c7ee81f7326e56ca0cac1f701fa151cc9b956681f3559c2028b3903ee02ca076c0b9165e1fe4075c6c70d9a655c06540b98a5e1d0c08580ea81670fc420c9120815700443f580aa815f00442fd40ab8d060ee2054c59301ad012e0b8803680274bb402786a92942443431d829f02be013c2bc92ed1fea))) (q (q (ReplayFast.packedGroup 6 0x12543a080bf03ce033c283827a81271f840dd8047080e11542f090650a921544c6c807d27c64aca047c019012e01bc5ab81bb011e07cc3368047080e503c05d408f80de024c05d808f2bea061a047c06f011a18b404b8b5724ce023c4ca8923018a2e5a05dc09300de00643f0809716ae06ec01b80cd06921784bf9409380de00643f080c9012e2d5c0dd80bb0202033422a85e120ca61542ba836d01260802080c09700de2d5c9338351132a023a05dc0190fc2025c0378b57037601ec1ac81150176032c023808f0da21d0413e88f7019d03ee84e806f16be0194148808c81cb0f1400c4097803213dc072810b2a2a025c1108101008e178c07d4101812e039408582210e8600dc1a484f7034e040412b832f12c61dbc3848887027e02f4ac7875100de1254227880f03563b8c15a821506b1049651c921e8217042c27b80190e8617c423a410b81ca5c8c01b40e581ca14bc04b820a81cb1d0c27b847502160394046894b0031042e04b81e101ca023405c8019159a0e7c08581fd00be22ac061907707c203b61e28b1e81cb02e403280970e8613dc00c833d08ea2d340a38acd073e042c406801907464cfc4559077226242741488362812f025c05c80e501da023403284f714721d44292850f2bde3d94090c0cb0ab600da076c019233203b207dc1bb0fd253f481d86010c1a185495c40ed81ca023405c8065012e03b428780ca81db025c11c803701ca12e40768fa32d6103b6480809681cb02e4032809709ee006431980e500f603b4130894b0e121d0c29283470d9e1db44b1891b2bda4c3c313921281db03b4072807b0c6602e4032809709ee28e429283470d9e1dc438889632426246c987862681db039403d86330172019404b84f7147214941a386cf0ee21c444b18101123600dc98786ef019503961e4801881730f3400c409789ee02e451c875101ca025c09381010241025e04b80b909ee28e43a880370ab23e7c7b2852b0195039604b80e522f600da072c019012e3e7c06588e50682019436883cb00f502e604b802300ca536401b88e507ad025e27b801913d202e404680970896252c563810b018f205400c87e910aa0984c8d86bd0046019432181b30bbe55b4c4685c3268a0c5205cc64b003202e403280230cda0f1c58c40b98e8613dc23a80c70032039405c803681cb1e440728581158d03968cc8018818f1fbc3a180190186025c3f480c7006e14cc08080e503763f4c223928d2ed903963f780c3012e031c01b85330e862b1cafd976c818f006405ccd43311a2b1a04bc74309ee11d204ac095006d023e023825680ff0c6c03d4067ae6624b4046878308a10156be6803680a318bc46e879300a1006602a840900aa64dc1c9801880ab006402a918b0119015602a801900ce008c0618065008e039403f80510f260fcc1ae88f480ff18bc247819d11be2982033c0550032192c072821b2e6e03dc033870c80ab015403280190c96008c072973701ee019e03380fb0abd019e1e989f680ab1404072401981ca0064064806f00aa01940338047012e023c03f927b03e60dec5af408f8032019c0238097006e02e402a806500de03941f9808f02e2234449e813c817303dc0808fa50425025e00c87450172259483b809730f200da04bc0b90032019c023805501ca031c076873712ce24f44b1891b0e8a011c032806f16ae069490b85952ef6025c03d40c78172258c48d88e300321d14033804700aa019403780c901ca619c5ab81a50e86485c2d1819b223201fc58f40b98032019c02380b90e6e1d0c1099867003202e43a1821300ce015403780c9006e09141a480c7008e01940928f9d0ee61b3c047c08f00f504960d7856f0baa115406e801122e617ea063c019006e0d2412280b900aa019403780e516be0dec58f8125018e3e72092c77301ff1b3c0f740c78eae1c2400c8745006e031c1a482450e6e019c3a1821301ca0154037806516be172c023845501fe06e428e40ff81ee01943eb813f15ee222a05cc01900ce011c05c8245034a03b608a95bd0c26086443840b98032019c02a806500de039405c86cf00f603b409284fd0c6e03fc5af41259f3a035a076c05500ca02e4367807b0032019c02387090ede0d2404b803681730064033804700de1dc404795f4812f026402e406781ca006412b805500ca159c03d8067011f026c02e406781ca006412b90f5133624f402a80650fae049202ac01900de039402a825721ea1d04200899d111a234c4b4806715d257d429380fb067203dc15a81af0bca494c10c803706b20e44109808f084e3e943d680ca811f00dc3a28245307e493c3b8876f28fa032c04686c70e1201b496b80130611019e00c805507a2113a02ac3d500aa00dc1a48019008e17841ac837080ab006402385e101ca08640d7809707aa0f4c39c97ad0a4e0bb40f9401981ca03b4323805507fe019c00c862127ea454405c97a5006e032c8f38fdd1286287c4ac86532c822d245a589e900ca147c0a185c508aa15bc04787dd0b865b84102401980ce039402a83ff0352077c07689f9169a630cb43803716ae006457495f52c8e5e8c032815b25f62c4473d87470e921f0c2da8dbf02a605ac12d8e968033039402a81a903be0ffc0338b4d2d0e2d5cc6180370c56479c45588ad20ee24f4878815b07aa01943eb80eb079e) (ReplayFast.packedGroup 6 0x11ccc9a8fc503030b8c21f40f180360942037c00f02fe06dca67403f8c720634305857909e5006e00d80f303020634008800f0342183440c965d1fc605fc01f81e701ce05c48e287c301e201bc032403f834203cc7f1800d2cba206400786a5007e051a00dc0f30bca16ac2d48639003a183c0f08fe3003607bc353829683df07bc0d04297858a00ba0c0c18d00ea06543218639031a003c14b85d3306e1eec00f8fe32ade06040bf84d330ee0194365806e852f065414b86a5028e00347f142978c72063414b8b0d0c1e079c1e59676852f190c31c82ed095e206414b42ed8ef614d401742e7a86e501418742e185c60bd401742dd895a47b439384ed0086051a16ac5ff0c220ee2167c0bb0195006621b8545043e0062164c6a303be0baa163cdad1c0609dc6de42bd8d66134215dc2af02ed0ade0008aa0848b091430881a0854b134435b86b324910a860a1949f03360812148c20500f5077618484e9089907060e081dc84f7000454d41f980022a2209bc137006d02b605694f6810f021cc6b82712a520eec1a581d903f109d6000936c84cf078c07e813e8473033411c42658282057c065425f832a148212ec7fb0a29049e2568126845b1574116425b91ce02ba12cc19d01ad08f638487150479095e021804d016903ce0c68074813b3ef42e1809d01e5095610b922c84a706343a981a6848f11ac21b42458022039c0d3423d81ce13ba11cc0bb028108b6090865c84530314085858a844b032c90a813e8443074c02e412783c6145a04ec127013903be09380ee843f049c50d4171824e05c210ec1270ac10866093822082ef049c1ac403782ee00da0b7c16f006d05ce0b980368203040401b40fd81fa00da04cc099006d020e041803683ff07fc01b40e781ce00da10bc559006d08562a680368427154c01b414b829600da0aac155006d05860b0803682d705ac01b416382c600da0a9c153006d05960b2803682a3054401b416782ce00da0b4c169006d05760ae80368417087401b420586a200da088c111006d044e0898036822b045401b410d821a00da071c0e3006d05660ac80368403086401b410f821e00da0a6c14d006d053e0a7803683fb53d413d406b802201aa0fdc1cb0c3507e6147825283ef004415241f380da107a0f7c60915fd07a638c822483cf18e436e41e18cfa20aa031c04900c5001e008800683bf004413a41d180221ab20e5c0111391071600889de837b004412341ab802228320d3c18d2eb5069600889b683470044396401d802200720d0c18d0cf106760088730832300440c8419b802227f20c9c0110e3d06360088728830b0044392409d88c602720b8c4630ac5056e231843c828f118c221414388c61bb2065c49f0195050624b80ca827f1264065413d8a92032a09dc485019504b624380ca821710ac06541018aae032a07ec551019503ee23f80ca81e711ec06540ed88ee032a04cc099019503ae36d80ca81cb10c406540df886a032a066c6d70195032624680ca818f120c06540838106032a048c091019503162ea80ca8187116406540bb88ae032a05cc5e1019502ce00882bc813753cc91c409780221942049c6170bd5014600880f309f900660968c80800300640468093000203945608051159a02e49e08064803300641e680930002014400c8097159a017c569862126f2019204bc09300022b2c049800101ca2b040c68051210a2b32049c019078a01440498b1f012e00640d980510126026c5b587e90166584c065805f011a02e4032879307923424369807a816701440498b5f03be02e403280e528ba2c7a04dc0511086024c00c866d01d9024e310809b019617348f48947127a2514049808d00320f141e683c900ca01ec36990970fe606143c187932bba44e458c85d901bd026e00c809b0fd2024c0d980970bc64194b0983c5079a1f1c499409b80320f34049808d00ca000400c83a32a0a0f92049c001012600641e68097013600dc032895901d6250c7ee83f915fa169466b409b8032000407e83cd00ca25644a18fdd016656ca04bc0970172019204bc051012e2d5c4ac89431fba026c09d808c8137025c0288b57013647545ae409b80a2025c5ab801900be2d547be894503be41dc1e291a91635014602880010127103ca8281e6811f28e45164051804601940008097011e02340498ac900a262342c0803680a3019402884aa8127177c00c81b30fd20b3c00c802301260f2437640938046019413e807f8d9e01fa047c0190fd2008c00886330b22114413087090e4a48640d985df00be4a7406180930d1e19d40658f8d0ae6023a049c6332f9a00648a48001012e2b2490980c6811f1fec4f4802300ca1b343c18537316e2c0401b40478282011a000c0e5000101be366827c8003000400c9199089d000603780190376025c5ab80c90002023c3f48047080e6384b09845510b601945af8747078a07cc8c087991f7225dcb5e807b2892178c04d857300fa2024a0c408f81ca113a000c06f00320234316808f00ca67ec12b874125222664898909d3462024c01b849503c24f2c0678cf71a421d1400082b50e12039c18740938032025c0378b57011e67ec12b8065011a1d04948899d12d2202c4cc80fb0692493cc728745019617e448685d50856332c817408f812e01bc5ab864900321f84047809304ae)) (q (ReplayFast.packedGroup 6 0x4e0038012814f00043548106800301cc1e9800125da1aa402780d3018a08fc20a8579038e019403d8b05013b1b3c13e406d859a65f42cb84db0c6a00dca6182628003013c053813103fe042c0d3806d0d5203d411f84150af208cc0db81af013a0f4c3e7807b069e019400086cf05120b0c3fc41b7814e04c40ff81a7043201ca098c6a9009e051c11f80f50261069e354804f047e01ec0d381470da262440a185ee834f069c12f40a7834e1aa402780f5047e01740f5807b069e070c05381b9032a0b3c06583d30b7a08fc03d80650d9e08fc11581b711520b4425784f105ea0c2a0dcc6a9009e03d40dc40a7809e1aa405381473122050a053c4150af2029c1e981c70f35070e02e81a70d52013c07a81c309be196a0e1c23f00ba1aa402780f5037207ac0ca886d05ee08ea0dcc131028d06deba987328363074c03941a78c721aa40278635028e08fc31884db011a203403d83d300ca1b3c05b81a70a8e2b6c5af41a783fe0172098d7532cbe4382000c0010261068e0009550832f00040cb41a1800211f20c7c00107bd0606000859c82ff00049c1417d80021bc20a0c001091104d6000908c823b0004d30411b800252e207cc001215103c6000902681d7000447c40e9800226ba070c001031d036600080d88007000400140cd80022a7205dc001152902c60008a9e81570004553408980022972030c6a10345007e118822f09d5006e3398667000e007c3e5863525fe175c3ef801b0db25ce4007808501120814058940501c202ec2f680610156042c0a040ab8a8a02aa030c6710cce19141088a2b00c2016205dc6bd096d02c600d8007010a022410286730cce007c3e5863525fe1b64b9c800f144613bc27893eb0872042c25885450156110425b40ab8002175c3ef800f0bda53e437883b28113001c00f92ff00361b64054401f811202a400f808900360aac1b24089800219cc00d800f0ce220c4075801f09de001c544808d010a01943c980e70a8a3d9a00fc01b003e1acc15686b0803f006c00f8089053e098a044c0011512001c046801f01561aec403808881570234513808980ca1e4c05b8f6f0ec63dca03ac227004901be2ae85d3028d007e000800700362a24339828b003e0f2465e401b800201d4277801b20022a2403d806f011202ac05886c10da202ec05c80cb02ee05941bc40b1800e01d42779001061e19cc33886670f9618d405884f0815701d427786730cce001c1cd807509de01340378667071e02243ef8806811301bc03a84ef0cce0334044804d071e051cbc2863509e218140e193a2811300040378a8900ea13bc8008801051501be003806e80eb001c03a80858116023203ac17d0d621acc054406f8002023454492ff00ca1e4c139402f839e0d9200fc6730cce12841cd841a803701bc27740078036063403a808504c603cc00f8007005e03e482f401f831a006c03a808504c61af400f806500720d24c0b8639065a042c11485830281001e0c6801b00ea0214131800f01d218e40038089321202aa074c00f0d4e03c2042c0750072007c032801b0c72063401f81a723da12bc16a8085065a1d3c25b40858396167c0854075803601d4042803f0546069c01784af016312c4162408580ea0a9c0c680390692006c18886c90022038431c818d09221a6403a800f01d603c203ac039003e063400881770a5a598403a80e1058901d600d818d039601be8008310807f004417040398036091200fc3d5003e006c0c68011001e068403a881910da04743d887af0f8603a4a2c811b071e22840d681b8803f0004544801b031a004400791af034201d440c886d023a1ebcb3b87c301c203a41c788a1094201bc0a381b88037004401c801f00360ba4042401d82ee0c4200dc01b0162007400f807b00ca0d3c07987830072147c0c680112d7a25f44b489290e6e04d42a5813d007e050c0c041358342205c30680f30072063400881b70b0e28941718186803b006c07980390c721ec4a31801d0342183430385968163006c07980110202039c08d81d08037006c00084a11511007e000801f151203cc01c801b0c720634008801d0342183430384a10162046c51280e10b2d02c6000801b003e2a241ea84a10342205c30680f30072003c09e81b702161eec2c181e1015d00fe31c818d02e2046c9a4401f807e007c10b805c807f025400fc01100720ba40e88011048200e4174803f01e61a9c16f851f031a007c0588147235e05fcb5d813482ff1e0c03285d102fe1b343f9417f800225fc8688655154102c60ca80c7021603b409680b1043219240d785c307aa09b2058d30303b606b4058401f81e61a9c2c3811b018e007a07ac2510bb2051a01cc18d00ea00bc01c9677010b40040e84039805e1a9c01c800f07aa05fa01cc5d9031a01d40c6863905ce15bc0178011001e1a9c3d4961b0f62079c07084df0072162c07a80850362063400781a103d2181c365906108be10fc35d904083cf00bc0c6829f0599078609780bb01d610da0bfc32d01e31fac0d0401f8342003c40b87eb0f9202ec3ef81c331b1006e31c818d01e6006c307801f1fc6003411480f1005e2c341e5961a81e303cc7f1817f03422064c1486390c1e006c09e877b031a003c07881b70fc214340dcc0bb31b106de0d0860701f206340dc801d0c7200443e4832d0d32) (ReplayFast.packedGroup 6 0x1040ac80610c62060c350805b21fe48a406d870500de530c0904061808200dc0ac80b500c21ac4056806b022647bc08780010125018601b804102b20e3405a80210ea2405ca7980f300021cec28988a909ce31bc66584210d760b740ec856f0391010601b8159016a13bc020872100c201b43a88ccb0e9a08441f78115031e541404a824c80db00dc047806100da5414063408f80c200dc0ac863100b613b4a8284ad011d01860ac815b33a213bc030844d0182190c31890be818301840208037081e00dc0ac806d0ea213e408a821080db00dc05a806b022a47ba035ca3902623d92030c15909de01043938037016a05e4665840f02c60aa40c784d11df61adc9248a388083056427780c1016900de0ac81570c8e0e34020806102e600dc088810d00860094431857503ca01b42b584e700d60002030c20102ad016e10599688083056405a84ef0082113403081570bba08040b9404182b2094c046823d09de055c05a82c90082058c02d814d022a65a40d3815902ae058c0a699690259016e0ab815902e6082c06a812c808305640d884ef0592055c1c681a50082016c0d641b18c0607ec1f141ada5a613d202dc05b029a04349f78024834b055c0ac80370052082c09640c18ad2018637d82c9034a01840604157816a056401081eb025a055c38281ad012a063c107415782b203cc096838d0e4e1c843c380b502ae02547eb804a82af050c15e83cd02ad06b69fc804a825b056407987270e420e3405a844d000267442c68179025a01720d3c1310601060e16688f301e50486ab0804a816b069c05a8183000207740ac81210e0607fc0254121835a056405a81a701e604843938721071a16320d6c121056212a20c1c121056202d40ac81a701e61c9c390838d33a20f5c2c68a39032e242a0b1c04b041200da093ca391df5048605a8159034e048409381e302c600042ee4121834e02d40ac813b024202640f880012a360772090c159016a04ec0d3818f00f6060c00084ef323604848e080648307056405a813b034e1134904831e82eb060c0ba41a7834e059403941a787ae01720c4c0cb059e316c061826a82fb1accc8d413b83324bf435985f7323604ec27740b5816a05f41a940b582b2069c3828159034e02d40cd991b037a1bd4093844d021e062205ac15909de0c44166826311fe24e405a41a78022023438a80d70d2e077c11a844c82b3039c0398159005105f604c802882f3061c13e8769016d058e12881ff027d056e2fe860b09d9052640290fe81e703cc277413b80020c3a098c52b0a822d5a096c6b305521342060c0c10292119c2324121817208e2089c1df0ad1041e22e81130a2d03ce000831081db000ca8f888081931a6c0e080c9295a006c26840c79e9a3b943b08f44816b026402540ad8d421a6c131406384f60334c0080aa802f1d0c06640098012041c0908643027603b409680c70002005c03d834f02ee03cc49f4017820e00240ca864301da04b400083d507920f3c0fc8063009a07347e080ad165209fc00b4063801e048416d864301da04b406380b529f205f403181db02621a9444998070eee1f243e280af01ba1aec0ad413183f2190c1839397281a601a031c1f9035a018c33586a50261018e0e382db024204b405a94f9259a018c160415b94723522098c36b060d041e004812d00b903e619381f881e703cc5ed8bb905062df200ac385241a533c00a941481e7317cb2840098362002402e408183e60202077c07b04d61b0a069c16900b902b61e7978480932e4c5c081291739003667d8d4502523212004c0010012012414e815f001a02b418883090426038c12a816101dd0036004800100920a7435080d302b60034026903d176a0afc0fc40498012147c20e833f00921c24350818d01a6056c02691af207a01943c180f8809301240048261067e147c20e81070262001c2a581c514720194c7286cd12ce4c843c180f28263002423980d282171d040554107809200241308001042e084c102816302d209540698751147201ec1878c5b0cce19a43494049801209840248213040a05ac03d87511472421c3688143073101260048049000e0f3c0bb404980020124187800b2a0e0004024830f00160024319864302b615bc26a8596815b0c441848049015903e636694b5064503d6260807a81df10849048dda801302340008009053a09ec38980d70d42034c024824a801303d4046851f083a0cfc077854b04f61c4c06b86a1299658ec17280d3008603e400486cd00ca008c055848b0e825ae2004c00b0012095c02c82ad318103e603d84d1284903be19f80f5000203bc26e84df061e0ad406684490a3e05fc3a1833b01f2008c472806481eb023420e8217042609ec06684490e863e6a070c311061210fc0ae92090841033e51c80ce81b34ee406c40a7843605f4a7c824880f309ecaf780cc807b041c15b402b84fa1d940c34013af220172000c001014e0172000c00120020f5401586430002004c04681f90d52013c07a857900ca1e4c01e81470d9a038489c865f037e01e47b740e180ca1b34354801325fe527c2f74079a746527a01ec3d700570004800819f00e6000480086a9009e034c09792ed0aee004c04681f904e21fbc3c9828d039a09cc1b4803d02ea580c0158057049e01e40bc8875112a0382083d3850175)))) (q (q (ReplayFast.packedGroup 6 0x38dc01980310986000e2128feb0005024e04986a100750326d3481a0814f3de405340c78d42135c01f8222806f004401b808c815b02b400481e30255030e1e781f881830f4c0fc4063878a07e2003c00700c501e60038078816b001c10f40b3800e5472056c0070439029e00394f6813f001c12c409b800e099204ac0070449024e003815e8033001c00c408f800e1622045c0070af9021e003824a8103001c0fb4075800e0602038c007324101be0038ffc80db001cc20406b800e5eaa030c0072c75016e003962680b3001ca11404f800e5862026c0072c55012600392ba8087001ca1f403f800e532a01ec0071f8100ee003872a8073001c13d4037800e06740454031800e14fc13d40278b662e045ff82471809008616580ba803f001cc82401d828a098a006c6bd01b9002e03a8058800f01cc003821b0441001e003800b0432075c87f40078016001c03d800d068a061a006c00702ee002a003c007001a152c053800a801b00342719143000d004e0618436800f001c04683cf03f20f241ea803d00c9001e0098007047e003401f80b28037191cacb400d8036004c00687270cd200741219431061d0076009800d0e4e19a4333800b00f6007434e86a704fa1b44367813d00ca02e440387dd0e960e9200dc0130012003439399ef06660084187801b0c6247dc32185968037004c006872700420c44005801b0576017200dc013001a1c9c0108311001600240bb8271144a006c09e812f04a2066400f971f086d006e00980090042003439386ab03a20c44005833302ee09c451284b902e219941ea80650f8e1b341b78e6519f635147aa83a70076006a010c02100260034121800b02ee002c0e984a680430034009824300f61a740058177010d0036039800d0441007e0098009001612e451c81710ea23d649688e68801b002c0ca854b0042009c32c803100460194366801f00920034a4f86b50d6e1acc06e981910b5007e0ca800b0a960084013803100460194366863129f2353c101820904ea007c4638bf91e921acc04d403194721d446808c890252352410d94f8804f00842a5800b058234e4a7c40218c62074c8a1401b81420362009c00b046e0082005c0270016085409280130016085400d8031007207b407089510062002c00980270036085401c81ed01c2137427284e104e2191c25c9639013e00dc85f841106de04e407682f8806f0e0c1de803707f900c6009800b020201ec368827c8037004c0058217042a040428f8031031e01ec368801b00120c2c0b486568063002c018803982d20182018c031002600ae01580d68063009c00584e5059200c40b6828f031500c6005815109ba009c00984810201009e009800b042e040428f816702d60134004803100861b4403d823f007202340138709056e1734387402785b21d94013404380620134005800902d605540b38013042a040416c82d700860c5c14c404385d610fc904831d07d900c600582170202004c0b3815502d6013400481ed042a108490481610622063402187090a3e00c40818325308d0136005816b0041010e16c875f308d00de34a81a08027002c10a80130e121b1c10b851f0202063404682b7297a25244b480170ed500c6046877312da4344a5e8b570e860eb2009c00b042e034c00580310012039c512821502020c4416681d5002608fc0c780370285004e005803101ce085c0094037a5f2049a009c013062100c6363800b042a040410b851f0037004404683430e2a1dcc4b1896d12364344a5e8b5708921d0c27d85e921d5002e05a800b00361504295804316ad006e01b801b031a0234018869700e21b1c384800b067e02d40ac877312c625b448d90d1297a0134102813b05ca134435c804316ae1d0c70c881e808700c400d8037016a0524021404d83be116a021c697054100c600580b50086006c0058037016a00c4102819b0052646c0a78295308500c603d86d10619006e05a80370016006c018807b0da20c34021c5410a5607ac5ab4031840a0044042401b806e006c10282af0051006e0ac84ef0d3602d40a184d100361054064814900b9002e01b80b502b2002c01882af054a1a5c34d84ee8063002c01b80b502b2010c27793eb0d36051c152804f00620812021c00b006e02d434b80610549002e005836502b2002c01b814f23de540c27780b5012a0d4c03d82e50da21312005c043006e0cfc05a81590016053c8f78737009a081403d805b23da186438b82b680b702d401b800b009a081403d86d1029e47bca8182e50989013601b809506a5002e005804d0d4201ac01b84ad020e016c0d5820500f653fc040405b82b205bc3228037249216b42df85b300b60186014820480b701ecc308080809b0564005816f021e02d49f58061028e0134027805b232a492202dc159095a041c01b863d00b501860ac816f006e199c33486a9061e2454102807b20060202005c645006e05640a9806110da288c00586a907d647bc2568107006e016e102807b29fe1b0a005c15900c24fac01b8153042247bc2568107016a051c005804f0c7a016a030c03702a608448f784ad020e1a840d5800100b708140774043895a00dc318996902a6114a020c165008601bc32e403782b200dc02080610c6219840c186a100b61d440d58c6f19961cec000814d084101ae014800080b7) (q (ReplayFast.packedGroup 6 0x1a8401f80190f2601941cc83b100a61a8401f80090062081403d86d10172031c0c4819700e218bc020401980261a8401f8003009a014c1728015001e018404681f9003201943c7801f0062081403d86cf1d86398400e8cf8803f014c350803f001202347ae8e5b1d7e33d436786cd0146031c03c81a080330f1c1e8826900f605dc62d8165058d004e001833f001e0234002802b007214fc927862912da434400c87ef01f20014046870900a6003c00a802b00060cfc01c924f12da4344009853f0c5200643ce80b1004a3fc2009c0390a7e18a400c801303f21e740134013807214fc009801e805b5a24066402b8006014c102807b002a00ac029820500c20d94a9581748057000c00a802982d2014c102851100f5007605181a2800700540078053011a001400e82f1010e1a8400181f9314a0f4c09a4013807218a428f801907a201ec00983450da2008c16d8006803f00e4314876b12da434400c83c7002602ec01180ab0fb264e2001c0530e121e743c98065003e147c01380030ed6258c4b6891b21a2147c01c80b12b220adca5e942b01fa165490b80cc804f02c4ac885d70b1e073c019401f8f2601943ce805305e202c42eb858f039a0f540e7818f026d007600e808d001e1e4c032879d002a001405885d7003e163c0e78015023e157a012c015005d007e0298009003d007600e81f8803f1a8401f8704803b007401f86a1001e00141e9808d314a04d200ec08d007218a422680bd002a003c0298709000a007429f801f004a244426684c7083a128c25280cd03c6088c28e82db008600cc21b80c50269009601c853f12ca0d243b7401f807214fc00f891112ca1dac94b86d101e9007e01c853f1b9a1334058841d3149007601c844d017a003c0298709011a0014071801d003e00944888dcd314a02c2012c0390a6e18a44a2896500321eb425d401d811a00e43148015003a03f4382401d8072014c38480cd00ea1294263890f1222238c48d89652bda485c3b783210b4616840c7831d07860eac05d4015801e0184046806d0d2e19f437d86f5002a013400e806500d61e4c061401d918a042c77d8ec9031e0c4c14d8ea08033019409a98a92b220ada00ac06d0df21bd437d867d0d2e018400a806b09a2231400c8177019e03f4111401980da1bec0da8015854e0ab42264013943e0ada007c273000b1e0c00786c7011a001403287f312ee42749e58038801f00640078005004a004c02c8085040a02a40ae8009003a005421f401d8cae03f200ac0052c6e4bfc3a74013804a001400c800f072e0f0c01b8205003a1a7c0278061007600fc382815d029605840048421002a09bc03497b501660314009401d804a00640078037040a00740b08034803b003c00c8397006e081400e40258032003c01283970116020410240258032003c002805925fe58dc042820501165aec054805d087e084c3a74019801e0f3c04680390e2614fc0028065001e01643e380851ed63d8c1a480790d9a002477c82db03c603141558018802b56240048734801f0014032809d00f500161e9800f1002200c00a985f000a0e94375874d0046017200ac00f002a00a4041800924520172007c00f017e5aec4008803055601ec052902102e900564008803007a009400a81cf004d00962388c07180216e41238b82802b0f54400800f100600b4810817500f5003e00787fd1002200c01580530d3e016c01f973900764e9c38286f70012015c0fc8077273600542c2804500de3de4053817b02ba00948058420802b1ff44008803094255bc90685c3002a10840ae80b501f500561d7801480ef00ac02988010d3e00fc382800900b64e9c04596bb00ee020eab7805c80ef0f5404740578cf62f7a01ace0b1bbe1d94702402b900200aa019c0b5015900b614f83a0800b1a7c01d400380a600cc34580050502000c01682f1052500b605081a0800700b4001816702a2344a016c0530006002436380350206014c17880050ebe00cc1408003001200d404180fd241230a434598f5005a22f443c80c900ee015c64840838d8e309c69d98491932198c0a0403580a6001401982810ebe0b2417286c70106055470640038006014c17882e500961b1c9fc87048007000c01a8d4080670b2400180331cbd00d60a68dfe806700cc0b382c91b6100ce02982c9006600d40048c4f08d6395a041d0e9056500d6002875f00a60bc416482e5000600d2019c0050ebe014c17882c905ca000c019803580964fe472d4033800a1d7c02982f105920b94363800901fa00cc01a92091886020c611831d1881020e60e8d19322e21d443f80f1057100d63af8e55189a345c6608035050a645cb5380f08067014c16482e502aa10840918dac800b014c172818680071da4001803300a60b9437d800501263b9a002c03300a60bc416482e50ed21d7428f803100964fe466d8e3318ce050400281f480671d8c06b40038ed21d8c28f80330006020c1ad89391a4604744838cd8810700c4363841d0a3e119c0f8800301320d4a001c0330d8e107428f846703e21a243ae87630006020c17182df19fa32fca818cc904ee4b4429f8290810700c401987630ed21a24233800319b20ba4718851f06b61b1c20e81f10106026403d94ff136100ce02982f10ed20b24172868908ce00ca001c031098600d4001403399ba) (ReplayFast.packedGroup 5 0x843a4874701d2214c01280b1233e07e443283e90bfa0052012c191015d006e00380ab000a003c0d785e5017e006a010c005003e147400380ab0bfe03a4001805101190056002800f000e02ac32381af0b860054128401f800a0adc0078007015603a400f800b822a0d2408c81170e6e142c0d7802104a200943ee801b001615cc04887fb01be04fa012c0390a7618740328003315202344a4809b12d21b1c3b84021807218743268109129201ec4b491d7033d007e0078007015604541a48005056e02ec00f8025004202d428a860b004e179400d40278072187403280030fae15fc04697970e121e0c16a40258b82083442e4021807202ec15b80070156001400092fb00ca173c29d861d3152251c49e977b00f6004400e86c73329007e40a8000800b007c002800e803f00e415b8a1f1286246c010801f0199008637e8038803f00e415b8a1f128e242422381e30b9a0054099855e801f003c0008089017600e431980070156015429f82610326061440a80e90b1a1cdc3c38709004601940d4834926860efc45780cd12d201fc3b6401d84a204bc009401580720adc29d861d00ca62a44a3893d050e02ea007c2b7011202ec01c83f52682287a003c0391086203c00382b70c3a003c044950510fa4222007c039000e0adc00e80cd001e078c322853b0c3a00040748843035e005405d83750fb213249fe80650b8e02c431b87b1298e1e840728096802b06bc01c8007056e0074066800f03c6191429d861d12464e744cf806521a21f843d093530161003e01c8007056e187413c4007800e03ac0078001104218cc0828014801f001c075821b10fa203c45989a1080658240104007807200044108633002a14fc421800f139a258c00f8a39125201ec1e4811b000d007e0008821001e27344ba85df0c6619743e9910b05b5007601c861d2f4d006616d80cc802b177c169800f045a1974bff82130199004e0658009086d001e01c83491086001c066817f2b82003e046908700c90016100807280072084000c08d00020fec01c400180061a8c029800105ee003c0468005002a004c058965f0032499200ac00300a600043518015001e0234002801d072a597c0fc8793033d007601f858f1fe216bc062806500921b340858f6c803315dc0c78013826a02c41e8879d03f1000e001801504f9000e00181f9002603fc03240138182000e046800f00061d743af801500b6001400980190272014c3c980650f3a009c1bb841b003a00a41b9401d839e59141e583af0d8601ea00cc0030eba004c007801505e60ddc1b281cf06cd004e0298009016d000e00a800f00a6023400180130012))) (q (q (ReplayFast.packedGroup 4 0x25406f860b04b9002601c80070156205400287e91296157443e8089253a373c00c4005807202ec00380ab000a008c03287d7001e03a400885d10d9a019c05885d30c5e003404687130026027c00a865d00125a7a00ac0390c521422009c0050436003a006c62f0ba615bc225907504b60144103800c802300e4002800f000e02ac2ae8003011a098483a929d0e12082c16d96b1019900160008039000a0adc29d861d01760044009801500ca173c3eb98a9128e24f4bbd807b002e1e0c3f897970035005e01c80bb056e0014009801500ca173c29d861d3152251c49e977b00f6001c0558815077218dc058919f0185005600380ab0fba481c27e85fd03f9004e01c8011002a033400282b7000e02ac384801d00ca4bec00b817d2d62563405c81ff0025007601c87090022005406684a5000a0adc29d861d0176173cc548943128e252448d893d12d25dec03d801720ce1dac00dc6c70039005601c82b70a76187400780bb01d2007c01087370036019400185cf315202344a38949002224f44b4977b00f6005401287090ede1df419f8349013203f42e480e30095009601c80bb0036019415b85cf0006023429d861d3152251c49e936f002a007c00789cf1439005601c82b70a76187400d80653152251c49e80070156000c04688150176) (ReplayFast.packedGroup 3 0x42bf877d064a4cfa005c03900120b4c15b8001000a001c05587090e26023402f85a70161002601c80010a6e001400380ab069200243848713011a205402f826101620adc10c83cd26a64acc03289490e6e25a48eb4009807200141a4800100120adc30e857f0595002600380ab0046019401c80010d9a14dc07583490ee64b9c4b140018002094400482b7000e02ac40a80050fd2191c074800d080e4acc0dd8737001e033402381e3001601f2007c039143e250c48d853b069a485c07b844700fa170a006c03900120adc50f89431236001c055800501d2022410c805f005a06cc0ff864703c603f413395752db6)) (q (ReplayFast.packedGroup 1 0x2c415b853b0c3a0194c548947127a1e64b5e80d080030f9c000806500130f3400240018072002c00482d3056e287c4a4896912863f7430e82010112) (ReplayFast.packedGroup 0 0x4800500c600e40008003011a001400380ab00be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44447 : (runProg 6 (evenMask 217) (s44447,get4 s44447 0) p44447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h56 h64 h76 h78 h87 h92 h93 h96 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s44447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z3093 92),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,(R (R Z4579 u32 32) u96 96),Z750,Z750⟩,⟨(R u23 Z1590 23),(R (R Z6652 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2316 109),(R Z7388 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z173,Z3375,Z173,Z173⟩,⟨Z1002,(R Z5095 u78 78),Z1002,Z1002⟩,⟨Z1873,(R (R Z6873 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u113 Z2519 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3637,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1139,(R (R Z5470 u32 32) u96 96),Z1139,Z1139⟩,⟨Z2021,(R (R Z7035 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z7699 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1335 92),(R (R Z6026 u64 64) u128 128),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2180,Z7240,Z2180,Z2180⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R Z4758 u32 32) u78 78) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1743,(R Z6732 u16 16),Z1743,Z1743⟩,⟨(R u45 Z2333 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3454,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1027,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1027,Z1027⟩,⟨Z1889,(R Z6918 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2554 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3684,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1156 23),(R (R Z5614 u32 32) u96 96),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2050,Z7112,Z2050,Z2050⟩,⟨Z2770,(R Z7778 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R Z510 u78 78),Z3886,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,(R Z6198 u30 30),Z1353,Z1353⟩,⟨(R u43 Z2222 43),(R Z7294 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3210 u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,(R (R Z4860 u32 32) u96 96),Z921,Z921⟩,⟨Z1780,Z6779,Z1780,Z1780⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7443 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z255,Z3498,Z255,Z255⟩,⟨(R Z1091 u87 87),(R (R Z5237 u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1955,Z6943,Z1955,Z1955⟩,⟨(R u113 Z2616 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3756,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1204 23),(R (R Z5756 u32 32) u96 96),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u56 Z2066 56),(R (R Z7162 u64 64) u128 128),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7804,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4215 u32 32) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1412,(R (R Z6348 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R Z7320 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3319,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z970,(R Z5065 u78 78),Z970,Z970⟩,⟨Z1833,(R (R Z6817 u64 64) u128 128),Z1833,Z1833⟩,⟨(R Z2485 u128 128),Z7480,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z283,Z3570,Z283,Z283⟩,⟨Z1123,(R (R Z5373 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1983,(R Z7002 u30 30),Z1983,Z1983⟩,⟨Z2670,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z394,Z3823,Z394,Z394⟩,⟨(R u29 Z1267 29),(R (R Z5776 u32 32) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2099 u120 120),Z7190,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u56 Z2850 56),Z7837,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4553 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z6498 u30 30),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u107 Z2276 107),(R (R Z7344 u16 16) u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3105,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z4583 u32 32) u96 96),Z758,Z758⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z6694,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2321 109),(R Z7393 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z177,Z3393,Z177,Z177⟩,⟨(R Z1015 u28 28),(R (R (R Z5117 u32 32) u78 78) u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1877,(R (R Z6882 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u49 Z2525 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z318,Z3654,Z318,Z318⟩,⟨Z1143,Z5474,Z1143,Z1143⟩,⟨Z2029,(R Z7055 u16 16),Z2029,Z2029⟩,⟨Z2734,Z7710,Z2734,Z2734⟩⟩,⟨⟨Z469,Z3874,Z469,Z469⟩,⟨Z1341,Z6058,Z1341,Z1341⟩,⟨Z2202,(R Z7261 u30 30),Z2202,Z2202⟩,Z2950⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3182 u30 30) u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z6747 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u45 Z2337 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,(R Z5157 u78 78),Z1031,Z1031⟩,⟨(R u45 Z1904 45),(R Z6924 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2558 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3708,Z354,Z354⟩,⟨(R u23 Z1160 23),Z5619,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2054,(R Z7119 u30 30),Z2054,Z2054⟩,⟨Z2780,(R Z7784 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4012 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1383 u28 28),(R (R Z6232 u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2226 107),(R Z7299 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3235 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z4865 u32 32) u96 96),Z926,Z926⟩,⟨(R u43 Z1789 43),Z6786,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7457 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z263,Z3528,Z263,Z263⟩,⟨Z1096,(R (R Z5270 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1964,Z6955,Z1964,Z1964⟩,⟨(R u56 Z2633 56),(R (R Z7631 u64 64) u128 128),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z382,Z3761,Z382,Z382⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z5761 u32 32) u96 96),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2076,(R (R Z7171 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2830,(R (R Z7811 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4275 u32 32) u96 96),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z6398 u64 64) u128 128),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u43 Z2244 43),(R Z7326 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u87 87),(R Z5071 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1850,(R (R Z6828 u64 64) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2507 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3578,Z292,Z292⟩,⟨Z1127,(R (R Z5377 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1988,(R Z7006 u30 30),Z1988,Z1988⟩,⟨(R Z2677 u120 120),Z7673,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z398,Z3829,Z398,Z398⟩,⟨(R Z1302 u93 93),(R (R Z5781 u32 32) u96 96),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7197,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u56 Z2859 56),Z7843,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4558 u32 32) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R Z6532 u64 64) u128 128),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2299 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z773,(R (R Z4587 u32 32) u96 96),Z773,Z773⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z6710 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2325 109),Z7399,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3399,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1019,(R Z5124 u78 78),Z1019,Z1019⟩,⟨Z1881,Z6887,Z1881,Z1881⟩,⟨(R u49 Z2530 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3672,Z331,Z331⟩,⟨Z1147,Z5483,Z1147,Z1147⟩,⟨Z2038,(R Z7063 u16 16),Z2038,Z2038⟩,⟨(R u56 Z2746 56),(R (R Z7726 u64 64) u128 128),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z483 u12 12),Z3878,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u92 Z1345 92),Z6094,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2206,(R (R Z7271 u64 64) u128 128),Z2206,Z2206⟩,Z2958⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3193,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4774 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z6766 u16 16),Z1771,Z1771⟩,⟨(R u109 Z2357 109),Z7430,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3465,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1035 92),(R Z5171 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1925 109),(R Z6928 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),(R Z7599 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3715,Z360,Z360⟩,⟨(R u23 Z1164 23),(R (R Z5666 u32 32) u96 96),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2058,(R Z7140 u30 30),Z2058,Z2058⟩,⟨(R Z2784 u120 120),(R Z7788 u30 30),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u92 Z1389 92),(R (R Z6258 u16 16) u30 30),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2230 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2984⟩⟩,⟨⟨⟨Z87,Z3252,Z87,Z87⟩,⟨Z932,Z4869,Z932,Z932⟩,⟨(R u43 Z1802 43),Z6794,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7466,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z268,Z3539,Z268,Z268⟩,⟨Z1102,(R (R Z5275 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1969,(R (R Z6970 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u56 Z2647 56),Z7641,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z386,Z3765,Z386,Z386⟩,⟨Z1239,(R (R Z5766 u32 32) u96 96),Z1239,Z1239⟩,⟨Z2082,(R Z7177 u16 16),Z2082,Z2082⟩,⟨(R (R Z2837 u87 87) u120 120),Z7818,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4429 u32 32) u96 96),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u92 Z1454 92),(R (R Z6448 u64 64) u128 128),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u43 Z2250 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3002 43)⟩⟩,⟨⟨⟨Z151,Z3337,Z151,Z151⟩,⟨Z989,(R Z5080 u78 78),Z989,Z989⟩,⟨Z1861,(R Z6850 u30 30),Z1861,Z1861⟩,⟨(R u113 Z2511 113),Z7501,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3593,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,Z5402,Z1131,Z1131⟩,⟨Z1993,(R (R Z7021 u64 64) u128 128),Z1993,Z1993⟩,⟨(R u49 Z2682 49),Z7678,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z402,Z3848,Z402,Z402⟩,⟨Z1315,(R (R Z5788 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7214 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7850 u64 64) u128 128),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4565 u32 32) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1572,(R Z6586 u30 30),Z1572,Z1572⟩,⟨(R u45 Z2307 45),(R (R Z7368 u16 16) u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3139 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z808 76),(R Z4751 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6719,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2329,Z7405,Z2329,Z2329⟩⟩,⟨⟨Z186,Z3417,Z186,Z186⟩,⟨(R u92 Z1023 92),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1885,Z6898,Z1885,Z1885⟩,⟨(R u113 Z2550 113),Z7558,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z344,Z3679,Z344,Z344⟩,⟨(R u23 Z1152 23),(R (R Z5609 u32 32) u96 96),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2046,(R (R Z7081 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2754,(R Z7770 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z499 76),Z3882,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u92 Z1349 92),(R Z6134 u30 30),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2214 43),(R (R Z7289 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2962⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3206 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z4806,Z906,Z906⟩,⟨Z1775,(R Z6773 u16 16),Z1775,Z1775⟩,⟨(R u109 Z2363 109),(R Z7435 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3491,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z5190 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1943,Z6934,Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,Z3722,Z369,Z369⟩,⟨(R u23 Z1170 23),(R (R Z5671 u32 32) u96 96),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2062,Z7147,Z2062,Z2062⟩,⟨(R u56 Z2790 56),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4184 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1393 92),Z6302,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2235 107),(R Z7315 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2988⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3261 u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z941 23),Z4884,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1819 107),Z6801,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2479,Z7474,Z2479,Z2479⟩⟩,⟨⟨Z272,Z3553,Z272,Z272⟩,⟨Z1111,(R (R Z5342 u32 32) u96 96),Z1111,Z1111⟩,⟨Z1976,Z6978,Z1976,Z1976⟩,⟨Z2663,(R Z7655 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z390,Z3800,Z390,Z390⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z5771 u32 32) u96 96),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2090,(R Z7184 u16 16),Z2090,Z2090⟩,⟨(R u56 Z2843 56),(R (R Z7831 u64 64) u128 128),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4473 u32 32) u96 96),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u29 Z1477 29),Z6470,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7338 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3357,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z995,(R Z5089 u78 78),Z995,Z995⟩,⟨Z1866,Z6858,Z1866,Z1866⟩,⟨(R u113 Z2515 113),Z7508,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3620,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1135,(R (R Z5465 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2006,Z7028,Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5818,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨Z2175,Z7233,Z2175,Z2175⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z746 u16 16),(R (R Z4570 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z6626 u64 64) u128 128),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u92 Z3094 92),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R (R Z4580 u32 32) u96 96),Z752,Z752⟩,⟨Z1591,(R (R Z6672 u64 64) u128 128),Z1591,Z1591⟩,⟨(R u109 Z2317 109),(R Z7389 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z174,Z3378,Z174,Z174⟩,⟨Z1005,(R Z5097 u78 78),Z1005,Z1005⟩,⟨Z1874,Z6875,Z1874,Z1874⟩,⟨(R u113 Z2521 113),(R Z7533 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3639,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1140,(R (R Z5471 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2022,(R (R Z7036 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z7702 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R u92 Z1336 92),(R (R Z6028 u64 64) u128 128),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2197,Z7242,Z2197,Z2197⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3179 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1744,Z6733,Z1744,Z1744⟩,⟨(R u45 Z2334 45),Z7411,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3455,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1028,(R (R (R Z5154 u32 32) u78 78) u96 96),Z1028,Z1028⟩,⟨Z1890,(R Z6919 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2555 113),(R Z7569 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3686,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1157 23),(R (R Z5615 u32 32) u96 96),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2051,Z7114,Z2051,Z2051⟩,⟨Z2777,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z512,(R Z3979 u78 78),Z512,Z512⟩,⟨Z1360,Z6206,Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z7295 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2973⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R (R Z4861 u32 32) u96 96),Z922,Z922⟩,⟨Z1781,Z6781,Z1781,Z1781⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7454 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z258,Z3512,Z258,Z258⟩,⟨(R Z1093 u93 93),(R (R Z5248 u32 32) u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1956,(R (R Z6945 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z7624,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3758,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5758 u32 32) u96 96),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2067,Z7164,Z2067,Z2067⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7805,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z4216 u32 32) u96 96),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 Z1441 92),Z6354,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2241 107),(R Z7321 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2993⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3321,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z971,(R Z5066 u78 78),Z971,Z971⟩,⟨Z1837,(R Z6820 u30 30),Z1837,Z1837⟩,⟨(R Z2486 u128 128),Z7481,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z285,Z3572,Z285,Z285⟩,⟨Z1124,(R (R Z5374 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1984,(R Z7003 u30 30),Z1984,Z1984⟩,⟨Z2674,Z7664,Z2674,Z2674⟩⟩,⟨⟨Z395,Z3826,Z395,Z395⟩,⟨Z1278,(R (R Z5777 u32 32) u96 96),Z1278,Z1278⟩,⟨(R Z2100 u120 120),(R Z7193 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u56 Z2852 56),(R (R Z7839 u64 64) u128 128),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4554 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u29 Z1491 29) u30 30),Z6506,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7345 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3108 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z764,(R (R Z4584 u32 32) u96 96),Z764,Z764⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z6698 u64 64) u128 128),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2322 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3394,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1016,(R Z5118 u78 78),Z1016,Z1016⟩,⟨Z1878,(R (R Z6883 u64 64) u128 128),Z1878,Z1878⟩,⟨(R u49 Z2526 49),Z7541,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3656,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1144,Z5476,Z1144,Z1144⟩,⟨Z2032,(R Z7056 u16 16),Z2032,Z2032⟩,⟨(R u56 Z2736 56),(R (R Z7711 u64 64) u128 128),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,⟨Z1342,(R Z6066 u30 30),Z1342,Z1342⟩,⟨Z2203,(R Z7263 u30 30),Z2203,Z2203⟩,Z2952⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3184 u30 30) u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z6750,Z1768,Z1768⟩,⟨(R u45 Z2338 45),Z7423,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3462,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1032 92),(R Z5159 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1913,(R Z6925 u16 16),Z1913,Z1913⟩,⟨Z2574,(R Z7579 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z356,Z3710,Z356,Z356⟩,⟨(R u23 Z1161 23),(R (R Z5663 u32 32) u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u56 Z2055 56),(R (R Z7127 u64 64) u128 128),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2781 u120 120),(R Z7785 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4142 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1385 u28 28),(R Z6234 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2227 107),(R Z7302 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3236 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,(R (R Z4866 u32 32) u96 96),Z927,Z927⟩,⟨(R u43 Z1792 43),Z6788,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2435,(R Z7459 u30 30),Z2435,Z2435⟩⟩,⟨⟨Z264,Z3531,Z264,Z264⟩,⟨Z1098,(R (R Z5271 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1965,Z6959,Z1965,Z1965⟩,⟨Z2637,(R (R Z7632 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨Z383,Z3762,Z383,Z383⟩,⟨(R u56 Z1214 56),(R (R Z5762 u32 32) u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2077,(R (R Z7172 u64 64) u128 128),Z2077,Z2077⟩,⟨(R Z2834 u120 120),(R (R Z7814 u64 64) u128 128),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4276 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u92 Z1448 92),(R (R Z6400 u64 64) u128 128),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2245 43),(R Z7327 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2997⟩⟩,⟨⟨⟨Z139,Z3325,Z139,Z139⟩,⟨(R Z985 u87 87),(R Z5075 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1853,Z6834,Z1853,Z1853⟩,⟨(R u113 Z2508 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3579,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (R Z5379 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1990,(R Z7007 u30 30),Z1990,Z1990⟩,⟨Z2678,Z7674,Z2678,Z2678⟩⟩,⟨⟨Z399,Z3830,Z399,Z399⟩,⟨Z1304,(R (R Z5782 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7201 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7845 u64 64) u128 128),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4560 u32 32) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z6572 u30 30),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2300 45),(R (R Z7362 u16 16) u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z774,(R (R Z4588 u32 32) u96 96),Z774,Z774⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6712 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2326 109),Z7400,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z183,Z3412,Z183,Z183⟩,⟨(R u92 Z1020 92),(R Z5126 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1882,Z6889,Z1882,Z1882⟩,⟨(R u49 Z2531 49),Z7552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z333,Z3674,Z333,Z333⟩,⟨(R u23 Z1149 23),Z5489,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2041,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2041,Z2041⟩,⟨(R u56 Z2748 56),(R (R Z7729 u64 64) u128 128),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u76 Z488 76),Z3879,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u92 Z1346 92),(R (R Z6098 u64 64) u128 128),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2210 43),Z7281,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2959⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4789 u32 32) u96 96),Z883,Z883⟩,⟨Z1772,(R Z6767 u16 16),Z1772,Z1772⟩,⟨(R u109 Z2358 109),Z7431,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1038,(R Z5175 u78 78),Z1038,Z1038⟩,⟨(R u109 Z1930 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),(R Z7600 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z363,Z3716,Z363,Z363⟩,⟨(R u23 Z1166 23),(R (R Z5667 u32 32) u96 96),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2059 56),(R Z7141 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2785,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4166 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 Z1390 92),(R Z6261 u16 16),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2232 107),(R Z7307 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2985⟩⟩,⟨⟨⟨Z88,Z3255,Z88,Z88⟩,⟨Z933,Z4871,Z933,Z933⟩,⟨(R u43 Z1804 43),Z6795,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z269,Z3540,Z269,Z269⟩,⟨Z1105,(R (R Z5276 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1970,(R Z6973 u30 30),Z1970,Z1970⟩,⟨Z2648,(R (R Z7642 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z387,Z3769,Z387,Z387⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z5767 u32 32) u96 96),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2084,(R (R Z7179 u16 16) u30 30),Z2084,Z2084⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7822 u64 64) u128 128),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4430 u32 32) u96 96),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z6458 u30 30),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u107 Z2269 107),(R (R Z7334 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨Z160,Z3351,Z160,Z160⟩,⟨Z990,(R Z5082 u78 78),Z990,Z990⟩,⟨Z1862,(R Z6851 u30 30),Z1862,Z1862⟩,⟨(R u113 Z2512 113),(R Z7503 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3595,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1132,(R (R Z5433 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1994,Z7023,Z1994,Z1994⟩,⟨(R u49 Z2688 49),Z7679,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z403,Z3854,Z403,Z403⟩,⟨Z1316,Z5789,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7226 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7851 u64 64) u128 128),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4566 u32 32) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6594 u30 30),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 Z2309 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3143 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z810 76),(R Z4752 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6722 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2330 45),Z7406,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u76 Z187 76),Z3418,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u92 Z1024 92),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1886,(R (R Z6900 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2551 113),Z7559,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3680,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1153 23),(R (R Z5610 u32 32) u96 96),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2047,(R Z7086 u30 30),Z2047,Z2047⟩,⟨Z2759,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u76 Z500 76),Z3883,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1350,Z6150,Z1350,Z1350⟩,⟨(R u43 Z2216 43),(R (R Z7291 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2963⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3207 u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R (R Z4828 u32 32) u96 96),Z907,Z907⟩,⟨Z1777,(R Z6774 u16 16),Z1777,Z1777⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7436,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z244,Z3493,Z244,Z244⟩,⟨Z1078,(R Z5191 u78 78),Z1078,Z1078⟩,⟨Z1949,(R Z6937 u30 30),Z1949,Z1949⟩,⟨(R u113 Z2612 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z372,Z3733,Z372,Z372⟩,⟨(R u23 Z1172 23),(R (R Z5753 u32 32) u96 96),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u56 Z2063 56),Z7155,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2793 56),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4188 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1394 92),(R Z6314 u30 30),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2237 107),(R Z7316 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3262 u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z953 23),(R Z5057 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1827 107),Z6803,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2482 u128 128),Z7476,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z273,Z3559,Z273,Z273⟩,⟨Z1114,Z5344,Z1114,Z1114⟩,⟨Z1980,Z6979,Z1980,Z1980⟩,⟨Z2664,(R Z7656 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z391,Z3813,Z391,Z391⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5772 u32 32) u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2093,(R Z7186 u16 16),Z2093,Z2093⟩,⟨(R u56 Z2844 56),Z7833,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4474 u32 32) u96 96),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R u29 Z1487 29) u30 30),Z6474,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u107 Z2273 107),(R Z7339 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3359,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z996,(R (R (R Z5092 u32 32) u78 78) u96 96),Z996,Z996⟩,⟨Z1867,Z6860,Z1867,Z1867⟩,⟨(R u113 Z2516 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3632,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1136,(R (R Z5466 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2017,(R (R Z7030 u64 64) u128 128),Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5890 u16 16),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2176,Z7236,Z2176,Z2176⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z747 u16 16),(R (R Z4572 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z6628 u64 64) u128 128),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2313 109),(R Z7383 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u92 Z3098 92),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z753,(R (R Z4581 u32 32) u96 96),Z753,Z753⟩,⟨(R u23 Z1592 23),(R (R Z6686 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2319 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u76 Z175 76),Z3380,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1008,(R Z5099 u78 78),Z1008,Z1008⟩,⟨Z1875,(R (R Z6877 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u49 Z2523 49),(R Z7534 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z315,Z3641,Z315,Z315⟩,⟨Z1141,(R (R Z5472 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2025,(R Z7044 u30 30),Z2025,Z2025⟩,⟨(R u113 Z2726 113),(R Z7703 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u92 Z1337 92),Z6034,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2200,(R (R Z7247 u64 64) u128 128),Z2200,Z2200⟩,Z2947⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3180 u30 30) u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z6736,Z1754,Z1754⟩,⟨(R u45 Z2335 45),(R Z7414 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1029 92),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u45 Z1892 45),(R Z6920 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2556 113),Z7570,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3688,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1158 23),(R (R Z5616 u32 32) u96 96),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u56 Z2052 56),Z7115,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2778,(R Z7782 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u43 Z525 43),(R Z3980 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1381 u28 28),Z6218,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2224 43),(R Z7296 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2975⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3232 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,(R (R Z4862 u32 32) u96 96),Z923,Z923⟩,⟨Z1782,(R Z6784 u30 30),Z1782,Z1782⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7455 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z261,Z3515,Z261,Z261⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5268 u32 32) u96 96),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1959,Z6947,Z1959,Z1959⟩,⟨Z2626,(R (R Z7626 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z380,Z3759,Z380,Z380⟩,⟨(R u23 Z1207 23),(R (R Z5759 u32 32) u96 96),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u56 Z2068 56),(R (R Z7166 u64 64) u128 128),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u23 Z2807 23),(R (R Z7807 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4273 u32 32) u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z6369,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2242,(R (R Z7323 u16 16) u30 30),Z2242,Z2242⟩,Z2994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z982,(R Z5067 u78 78),Z982,Z982⟩,⟨Z1838,Z6824,Z1838,Z1838⟩,⟨(R u49 Z2505 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3574,Z286,Z286⟩,⟨Z1125,(R (R Z5375 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1985,(R Z7004 u30 30),Z1985,Z1985⟩,⟨(R Z2675 u120 120),(R (R Z7666 u64 64) u128 128),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z396,Z3827,Z396,Z396⟩,⟨Z1284,(R (R Z5778 u32 32) u96 96),Z1284,Z1284⟩,⟨(R Z2101 u120 120),Z7194,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u56 Z2853 56),(R (R Z7841 u64 64) u128 128),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4555 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1492 29),Z6518,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7349 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3115 29) 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,(R (R Z4585 u32 32) u96 96),Z767,Z767⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z6700 u64 64) u128 128),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 Z2323 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z179,Z3395,Z179,Z179⟩,⟨(R u92 Z1017 92),(R Z5119 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1879,(R Z6885 u16 16),Z1879,Z1879⟩,⟨(R u49 Z2528 49),Z7543,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z3665,Z328,Z328⟩,⟨Z1145,Z5478,Z1145,Z1145⟩,⟨Z2034,(R (R Z7059 u16 16) u30 30),Z2034,Z2034⟩,⟨(R u56 Z2737 56),Z7721,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨Z1343,(R Z6068 u30 30),Z1343,Z1343⟩,⟨Z2204,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2204,Z2204⟩,Z2956⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3189,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4766 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R (R Z6763 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u45 Z2339 45),(R Z7425 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3463,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1033 92),(R Z5165 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z1918 109),(R Z6926 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R (R Z7587 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z357,Z3712,Z357,Z357⟩,⟨(R u23 Z1162 23),(R (R Z5664 u32 32) u96 96),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2056,(R Z7138 u30 30),Z2056,Z2056⟩,⟨(R Z2782 u120 120),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4144 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u92 Z1387 92),(R Z6246 u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2228 107),(R Z7304 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,(R (R Z4867 u32 32) u96 96),Z930,Z930⟩,⟨(R u43 Z1793 43),Z6790,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2456 u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z265,Z3533,Z265,Z265⟩,⟨Z1099,(R (R Z5272 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1966,(R Z6962 u30 30),Z1966,Z1966⟩,⟨(R u56 Z2645 56),(R Z7634 u30 30),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z384,Z3763,Z384,Z384⟩,⟨(R u56 Z1217 56),(R (R Z5763 u32 32) u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2079,(R Z7173 u16 16),Z2079,Z2079⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7816 u64 64) u128 128),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4330 u32 32) u96 96),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z6416 u30 30),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u43 Z2247 43),(R Z7328 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2998⟩⟩,⟨⟨⟨Z141,Z3326,Z141,Z141⟩,⟨Z986,(R (R (R Z5078 u32 32) u78 78) u96 96),Z986,Z986⟩,⟨Z1856,(R (R Z6838 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2509 113),Z7496,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3589,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,(R (R Z5380 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1991,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1991,Z1991⟩,⟨(R Z2679 u120 120),Z7675,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z400,Z3831,Z400,Z400⟩,⟨(R Z1305 u93 93),(R (R Z5786 u32 32) u96 96),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7203,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u56 Z2863 56),(R (R Z7847 u64 64) u128 128),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4562 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z6574 u30 30),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2301 45),(R (R Z7365 u16 16) u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3134 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z4676,Z775,Z775⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6713,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2327 109),(R Z7402 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u76 Z184 76),Z3413,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1021,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1021,Z1021⟩,⟨Z1883,(R Z6892 u30 30),Z1883,Z1883⟩,⟨(R u49 Z2532 49),Z7554,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z335,Z3675,Z335,Z335⟩,⟨(R u23 Z1150 23),(R (R Z5588 u32 32) u96 96),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2043,(R Z7073 u30 30),Z2043,Z2043⟩,⟨(R u56 Z2749 56),(R (R Z7731 u64 64) u128 128),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u76 Z489 76),Z3880,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 Z1347 92),(R (R Z6100 u64 64) u128 128),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2212 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2960⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3203,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z4796,Z894,Z894⟩,⟨Z1773,(R (R Z6770 u16 16) u30 30),Z1773,Z1773⟩,⟨(R u109 Z2360 109),Z7432,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,(R Z5177 u78 78),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z6932,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),(R Z7601 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,Z3718,Z365,Z365⟩,⟨(R u23 Z1167 23),(R (R Z5669 u32 32) u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2060,(R Z7142 u30 30),Z2060,Z2060⟩,⟨(R Z2786 u120 120),(R Z7791 u30 30),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4168 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1391 92),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2233 107),(R Z7308 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2986⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3258 u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4876,Z934,Z934⟩,⟨(R u107 Z1815 107),(R Z6797 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7471,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3542,Z270,Z270⟩,⟨Z1107,(R (R Z5317 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1972,Z6976,Z1972,Z1972⟩,⟨Z2652,(R Z7653 u30 30),Z2652,Z2652⟩⟩,⟨⟨Z388,Z3771,Z388,Z388⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5768 u32 32) u96 96),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2086,(R Z7180 u16 16),Z2086,Z2086⟩,⟨(R Z2839 u87 87),(R (R Z7826 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4431 u32 32) u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z6460 u30 30),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u107 Z2270 107),(R Z7335 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3007 43)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3352,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z992,(R Z5085 u78 78),Z992,Z992⟩,⟨Z1863,(R Z6853 u30 30),Z1863,Z1863⟩,⟨(R u113 Z2513 113),Z7506,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3596,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,(R (R Z5444 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1995,Z7024,Z1995,Z1995⟩,⟨(R u113 Z2708 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z404,Z3858,Z404,Z404⟩,⟨Z1317,Z5791,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7227,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4567 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u29 Z1584 29),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2310 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 Z3145 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z812,(R Z4753 u78 78),Z812,Z812⟩,⟨Z1731,Z6724,Z1731,Z1731⟩,⟨(R u45 Z2331 45),Z7408,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z190,Z3451,Z190,Z190⟩,⟨Z1025,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1025,Z1025⟩,⟨Z1887,(R (R Z6916 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2552 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z348,Z3682,Z348,Z348⟩,⟨(R u23 Z1154 23),(R (R Z5611 u32 32) u96 96),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2048,(R Z7098 u30 30),Z2048,Z2048⟩,⟨Z2768,(R Z7776 u30 30),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z501 76),Z3884,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1351,(R (R Z6166 u64 64) u128 128),Z1351,Z1351⟩,⟨(R u43 Z2218 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3208 u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R (R Z4839 u32 32) u96 96),Z908,Z908⟩,⟨Z1778,(R Z6775 u16 16),Z1778,Z1778⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7438,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z247,Z3495,Z247,Z247⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5198 u32 32) u96 96),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1950,Z6939,Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z376,Z3735,Z376,Z376⟩,⟨(R u23 Z1173 23),(R (R Z5754 u32 32) u96 96),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2064,(R (R Z7157 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7800,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4213 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1395 92),(R Z6316 u30 30),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2238 107),(R Z7317 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3263,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z954 23),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1828 107),(R (R Z6805 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2483,Z7477,Z2483,Z2483⟩⟩,⟨⟨Z276,Z3560,Z276,Z276⟩,⟨(R Z1119 u30 30),Z5346,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1981,(R (R Z6981 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2668,(R Z7657 u30 30),Z2668,Z2668⟩⟩,⟨⟨Z392,Z3816,Z392,Z392⟩,⟨(R u29 Z1255 29),(R (R Z5773 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2096 u120 120),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2846 56),Z7834,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z618,(R (R Z4475 u32 32) u96 96),Z618,Z618⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z6490 u64 64) u128 128),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u107 Z2274 107),(R Z7340 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3372,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z999,(R Z5093 u78 78),Z999,Z999⟩,⟨Z1869,(R (R Z6862 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u113 Z2517 113),(R Z7513 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3633,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1137,(R (R Z5467 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2018,Z7031,Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3862,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5982,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2177,(R (R Z7237 u64 64) u128 128),Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z748 u16 16),(R (R Z4577 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1588 29),Z6646,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2314 109),(R Z7384 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u92 Z3082 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3099 u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z756,(R (R Z4582 u32 32) u96 96),Z756,Z756⟩,⟨Z1617,(R (R Z6688 u64 64) u128 128),Z1617,Z1617⟩,⟨(R u109 Z2320 109),(R Z7392 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3392,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1014 u28 28),(R Z5101 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1876,(R (R Z6880 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2524 49),(R Z7536 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3653,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1142,Z5473,Z1142,Z1142⟩,⟨Z2028,(R (R Z7052 u64 64) u128 128),Z2028,Z2028⟩,⟨Z2731,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z466,Z3873,Z466,Z466⟩,⟨Z1340,(R Z6037 u16 16),Z1340,Z1340⟩,⟨Z2201,(R Z7259 u30 30),Z2201,Z2201⟩,Z2949⟩⟩,⟨⟨⟨Z35,(R (R Z3181 u30 30) u64 64),Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z6745,Z1755,Z1755⟩,⟨(R u45 Z2336 45),Z7419,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3458,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1030 92),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u45 Z1899 45),(R (R Z6923 u16 16) u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2557 113),Z7574,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3707,Z353,Z353⟩,⟨(R u23 Z1159 23),Z5617,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2053,(R (R Z7117 u64 64) u128 128),Z2053,Z2053⟩,⟨Z2779,(R Z7783 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4010 u32 32) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1382 u28 28),(R (R Z6230 u64 64) u128 128),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2225 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2976⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3234 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R (R Z4863 u32 32) u96 96),Z924,Z924⟩,⟨Z1784,Z6785,Z1784,Z1784⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7456 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z262,Z3527,Z262,Z262⟩,⟨Z1095,(R (R Z5269 u32 32) u96 96),Z1095,Z1095⟩,⟨Z1962,(R Z6950 u30 30),Z1962,Z1962⟩,⟨Z2628,(R (R Z7629 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z381,Z3760,Z381,Z381⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z5760 u32 32) u96 96),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2069 56),(R (R Z7169 u64 64) u128 128),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2827,Z7809,Z2827,Z2827⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4274 u32 32) u96 96),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u92 Z1443 92),(R (R Z6397 u64 64) u128 128),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u43 Z2243 43),(R Z7325 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3323,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z983 u87 87),(R Z5070 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1849,Z6826,Z1849,Z1849⟩,⟨(R u113 Z2506 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨Z1126,(R (R Z5376 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1986,(R Z7005 u30 30),Z1986,Z1986⟩,⟨(R Z2676 u120 120),(R (R Z7672 u64 64) u128 128),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z397,Z3828,Z397,Z397⟩,⟨(R Z1301 u93 93),(R (R Z5780 u32 32) u96 96),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7196,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u56 Z2856 56),(R (R Z7842 u64 64) u128 128),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4556 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1563,(R (R Z6530 u64 64) u128 128),Z1563,Z1563⟩,⟨(R u45 Z2298 45),(R Z7351 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3121 29) 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,(R (R Z4586 u32 32) u96 96),Z772,Z772⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z6708 u64 64) u128 128),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2324 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z180,Z3397,Z180,Z180⟩,⟨Z1018,(R Z5122 u78 78),Z1018,Z1018⟩,⟨Z1880,Z6886,Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z330,Z3671,Z330,Z330⟩,⟨Z1146,Z5481,Z1146,Z1146⟩,⟨Z2035,(R Z7062 u16 16),Z2035,Z2035⟩,⟨(R u56 Z2745 56),(R (R Z7722 u64 64) u128 128),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z481 u12 12),Z3877,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u92 Z1344 92),Z6089,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2205,Z7270,Z2205,Z2205⟩,Z2957⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3191,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z6764 u16 16),Z1770,Z1770⟩,⟨(R u109 Z2356 109),Z7429,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3464,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1034,(R Z5169 u78 78),Z1034,Z1034⟩,⟨(R u109 Z1924 109),(R Z6927 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),(R Z7598 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3713,Z359,Z359⟩,⟨(R u23 Z1163 23),(R (R Z5665 u32 32) u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u56 Z2057 56),(R Z7139 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2783 u120 120),(R Z7787 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u92 Z1388 92),(R Z6250 u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2229 107),(R Z7305 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,Z4868,Z931,Z931⟩,⟨(R u43 Z1801 43),(R (R Z6792 u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2457 u16 16),Z7463,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z267,Z3536,Z267,Z267⟩,⟨Z1101,(R (R Z5274 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1967,Z6967,Z1967,Z1967⟩,⟨(R u56 Z2646 56),Z7638,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z385,Z3764,Z385,Z385⟩,⟨(R u56 Z1220 56),(R (R Z5765 u32 32) u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2080,(R Z7175 u16 16),Z2080,Z2080⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7817 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4332 u32 32) u96 96),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z6446 u64 64) u128 128),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u43 Z2248 43),(R Z7330 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2999⟩⟩,⟨⟨⟨Z147,Z3328,Z147,Z147⟩,⟨(R Z988 u87 87),(R Z5079 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1858,(R Z6849 u30 30),Z1858,Z1858⟩,⟨(R u113 Z2510 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z296,Z3591,Z296,Z296⟩,⟨Z1130,(R (R Z5381 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1992,(R (R Z7015 u64 64) u128 128),Z1992,Z1992⟩,⟨(R Z2680 u120 120),(R (R Z7677 u64 64) u128 128),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z401,Z3847,Z401,Z401⟩,⟨Z1307,(R (R Z5787 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7210,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7848 u64 64) u128 128),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4564 u32 32) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6578 u30 30),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2306 45),(R (R Z7366 u16 16) u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3137 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,Z4704,Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2328 109),Z7403,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3415,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1022,(R Z5137 u78 78),Z1022,Z1022⟩,⟨Z1884,Z6895,Z1884,Z1884⟩,⟨(R u113 Z2549 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z341,Z3677,Z341,Z341⟩,⟨(R u23 Z1151 23),(R (R Z5608 u32 32) u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2044,Z7079,Z2044,Z2044⟩,⟨(R u56 Z2750 56),(R (R Z7732 u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R u92 Z1348 92),(R Z6108 u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2213 43),(R (R Z7286 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2961⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3205 u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,(R (R Z4803 u32 32) u96 96),Z904,Z904⟩,⟨Z1774,(R Z6771 u16 16),Z1774,Z1774⟩,⟨(R u109 Z2361 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3489,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z5178 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1939,Z6933,Z1939,Z1939⟩,⟨(R u113 Z2604 113),(R Z7602 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3719,Z366,Z366⟩,⟨(R u23 Z1168 23),(R (R Z5670 u32 32) u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u56 Z2061 56),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2787,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z554 107),(R Z4172 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1392 92),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2234 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2987⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3260 u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z4878,Z936,Z936⟩,⟨(R u107 Z1818 107),Z6798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2476,(R (R Z7473 u64 64) u128 128),Z2476,Z2476⟩⟩,⟨⟨Z271,Z3543,Z271,Z271⟩,⟨Z1108,Z5324,Z1108,Z1108⟩,⟨Z1975,Z6977,Z1975,Z1975⟩,⟨Z2662,(R Z7654 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z389,Z3773,Z389,Z389⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z5769 u32 32) u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2088,(R Z7183 u16 16),Z2088,Z2088⟩,⟨(R u56 Z2841 56),(R (R Z7829 u64 64) u128 128),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4432 u32 32) u96 96),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R (R u92 Z1461 92) u96 96),Z6462,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u107 Z2271 107),(R Z7337 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨Z164,Z3353,Z164,Z164⟩,⟨Z993,(R Z5086 u78 78),Z993,Z993⟩,⟨Z1864,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1864,Z1864⟩,⟨(R u113 Z2514 113),Z7507,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z1134,(R (R Z5464 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1996,(R (R Z7026 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z7682,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z405,Z3859,Z405,Z405⟩,⟨Z1327,Z5797,Z1327,Z1327⟩,⟨Z2155,(R Z7229 u30 30),Z2155,Z2155⟩,(R u113 Z2921 113)⟩,⟨⟨Z724,(R (R Z4568 u32 32) u96 96),Z724,Z724⟩,⟨(R u29 Z1585 29),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2311 45),(R Z7379 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3153 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z821 76),(R Z4756 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1742,(R (R Z6730 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u45 Z2332 45),Z7409,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3452,Z194,Z194⟩,⟨(R u92 Z1026 92),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1888,(R Z6917 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2553 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3683,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1155 23),(R (R Z5612 u32 32) u96 96),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2049,(R (R Z7106 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2769,(R Z7777 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨Z1352,(R Z6170 u16 16),Z1352,Z1352⟩,⟨(R u43 Z2221 43),(R Z7293 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2971⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3209,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,(R (R Z4859 u32 32) u96 96),Z920,Z920⟩,⟨Z1779,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1779,Z1779⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7439,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z249,Z3496,Z249,Z249⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5212 u32 32) u96 96),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1953,Z6942,Z1953,Z1953⟩,⟨(R u113 Z2614 113),Z7620,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3739,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1201,(R (R Z5755 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u56 Z2065 56),Z7160,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2795 56),(R (R Z7802 u64 64) u128 128),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4214 u32 32) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1403,(R (R Z6346 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R Z5064 u78 78),Z960,Z960⟩,⟨(R u107 Z1830 107),(R Z6809 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2484 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z277,Z3564,Z277,Z277⟩,⟨Z1122,(R (R Z5353 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1982,(R (R Z6991 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2669,(R Z7658 u30 30),Z2669,Z2669⟩⟩,⟨⟨Z393,Z3817,Z393,Z393⟩,⟨(R u29 Z1266 29),(R (R Z5774 u32 32) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2098 u120 120),Z7188,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u56 Z2847 56),(R (R Z7836 u64 64) u128 128),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4476 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z6492 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3373,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1001,(R Z5094 u78 78),Z1001,Z1001⟩,⟨Z1870,Z6869,Z1870,Z1870⟩,⟨(R u113 Z2518 113),Z7517,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3635,Z309,Z309⟩,⟨Z1138,(R (R Z5468 u32 32) u96 96),Z1138,Z1138⟩,⟨Z2020,(R (R Z7033 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z7697 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1334 92),(R Z5994 u30 30),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2178,(R Z7239 u30 30),Z2178,Z2178⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z749 u16 16),(R (R Z4578 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1589 23),(R (R Z6650 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2315 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u92 Z3087 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44447 ok44447)
