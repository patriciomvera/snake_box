import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 104457765847088) (lf 57349)) (node (lf 128104447402149) (lf 1135043458626453624) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967751) (lf 9150666019036560490540) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742795) (lf 855758700152291336) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490266249) (lf 3244397) (lf 130854635290686) (lf 13490266249)) (node (lf 4362477613) (lf 1135012667535654940) (lf 4362477613) (lf 4362477613)) (node (lf 729159) (lf 113263388508236) (lf 729159) (lf 729159)) (node (lf 62129856946281) (lf 6125057700878335901710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 900809546275553310) (lf 1543675923) (lf 1543675923)) (node (lf 1135012671898681516) (lf 105563719991326) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9224371956932425629850) (lf 8265060189303468556360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298262528114529304756) (lf 103365502828586) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1319071) (lf 16643981347) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 7822284270745919422504) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 116011094409236) (lf 7315693637) (lf 7315693637)) (node (lf 14093884494345342271550) (lf 1044938478649671716) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597579) (lf 3375433) (lf 1044949469739221040) (lf 1597579)) (node (lf 1053936882281627786) (lf 1144001175226662940) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 7822284277342989189172) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 666609713886167052) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3424633) (lf 8781713156148537688168) (lf 1155085)) (node (lf 133052920774802) (lf 1144026463994478620) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777815) (lf 138552693194836) (lf 1777815) (lf 1777815)) (node (lf 132507192107217) (lf 1044938477173276686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12147925125) (lf 1080971124227833896) (lf 12147925125) (lf 12147925125)) (node (lf 139650863194270) (lf 9150449838557864919070) (lf 139650863194270) (lf 139650863194270)) (node (lf 16980353237) (lf 9150593976835685220424) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466033208) (lf 11946688562) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 8265096200508301541416) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 122608164356138) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 936839987327270950) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 127555295051826) (lf 11074084997)) (node (lf 103915460059277) (lf 954857684640038940) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178579145) (lf 8855364995867386429492) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057627309) (lf 765688905688498188) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758472325) (lf 3441023) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573477) (lf 1117024657037197340) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120967257) (lf 8855337980866691924032) (lf 8120967257) (lf 8120967257)) (node (lf 9224480056519836713138) (lf 9932505108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563942549) (lf 1080971124496269356) (lf 14563942549) (lf 14563942549)) (node (lf 565315) (lf 9150539910550412492830) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 9372062994310682837068) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1040507) (lf 1099005863165591656) (lf 1040507) (lf 1040507))) (node (node (lf 8412490009117514285188) (lf 1117002671837872200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551710789) (lf 7822230229749414133804) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 1728700) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 93462246850602) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 12752224318) (lf 13356032135)) (node (lf 7449485355) (lf 13422362652) (lf 7449485355) (lf 7449485355)) (node (lf 1728659) (lf 109964048269376) (lf 1728659) (lf 1728659)) (node (lf 7584211023) (lf 9395699724) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722761) (lf 113262784528412) (lf 9597722761) (lf 9597722761)) (node (lf 3422904347) (lf 94568603549726) (lf 3422904347) (lf 3422904347)) (node (lf 1007699) (lf 9371873836529263165504) (lf 1007699) (lf 1007699)) (node (lf 136905641320629) (lf 747687708834709540) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164980977407000588) (lf 13422362691) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 8264952085320225423400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 9298276022413756923988) (lf 1876131) (lf 1876131)) (node (lf 139105067245757) (lf 936838887815643172) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 26940786663433) (lf 1117009268907638868) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8265042159511796252716) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 738665108900970504) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 1071960076816597034) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 458800) (lf 77978150488493595035746308)) (node (lf 127554691580068) (lf 756691601501437980) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405532684431) (lf 109963242962996) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 882808890184990728) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3375473) (lf 114362363281476) (lf 2885787659)) (node (lf 7583834161) (lf 954873077803057180) (lf 7583834161) (lf 7583834161)) (node (lf 974931) (lf 136353133035596) (lf 974931) (lf 974931)) (node (lf 62129856913457) (lf 8560027918612425900046) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 116558836432926) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 9371864833728054919240) (lf 8389402717) (lf 8389402717)) (node (lf 8523800691) (lf 1062942981286101034) (lf 8523800691) (lf 8523800691))) (node (node (lf 15100813471) (lf 16912769148) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527523827993837576) (lf 9371810772940340330536) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 104464342736958) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443678942) (lf 104464611000356) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3490121) (lf 1062977062656868400) (lf 872488965)) (node (lf 26941055131661) (lf 900812289282998300) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 9298023803242437673012) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824868412175078228012) (lf 765699906978791436) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143932933) (lf 3187075) (lf 130857722298476) (lf 42333143932933)) (node (lf 64325255864371) (lf 1117005965339246620) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827015) (lf 138553498501216) (lf 1827015) (lf 1827015)) (node (lf 132507124990184) (lf 765699907515662356) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087049461892) (lf 1134999476013858856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356228145) (lf 7822320294045380313118) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 9372062992111659581512) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 104466222415934) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88253503491431971867082756) (lf 1116998271643877440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443753096) (lf 8855446054063609479208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 14966816816) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 855775192826708006) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 12751192120) (lf 13221601413)) (node (lf 130304812884133) (lf 1144008871808172060) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948557) (lf 9298113875234985246772) (lf 16174948557) (lf 16174948557)) (node (lf 139104127393965) (lf 8707628891700623392780) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 136352529055779) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 1144050653250650140) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711885013) (lf 7600977398250670227520) (lf 16711885013) (lf 16711885013)) (node (lf 68727329415253) (lf 97866467393556) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972865490509791368) (lf 13087703092) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1663171) (lf 9150593953745941037086) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 9371900865823608832078) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599019) (lf 16375873652) (lf 16980599019) (lf 16980599019))) (node (node (lf 10847144904496058220550) (lf 927853686511222860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162573) (lf 9371756731943835041836) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 1098994320709419076) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490077) (lf 1044928579018031146) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 1044949475376562256) (lf 9740205152082650513412)) (node (lf 4228259855) (lf 15033171996) (lf 4228259855) (lf 4228259855)) (node (lf 102762089264516544363790356) (lf 123158187999296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735783) (lf 1098981672567603212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026924169) (lf 123158389325852) (lf 14026924169) (lf 14026924169)) (node (lf 1414197357364789274) (lf 8855211861385427648542) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 104576584825608356753915930) (lf 9298113881832055013440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028053) (lf 1044925284241702948) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1279072873654419468) (lf 14227767331) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630279) (lf 9371756729744811786280) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 9298240000213807661152) (lf 1892515) (lf 1892515)) (node (lf 139104664395965) (lf 11006246948) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112241161) (lf 1080987066810892384) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 8265060173910305767468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803273) (lf 90169080578056) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162419) (lf 8781587021274110623786) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 127555966140464) (lf 1335429)) (node (lf 1400875) (lf 900806791724777500) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 123157382692916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3178869) (lf 134153572876356) (lf 11476770955)) (node (lf 62126769446953) (lf 1135017065582231580) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 123159127523406) (lf 974919) (lf 974919)) (node (lf 62129722499121) (lf 103363622862862) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29139004465157) (lf 1144003926154002462) (lf 29139004465157) (lf 29139004465157)) (node (lf 516127) (lf 138549069316126) (lf 516127) (lf 516127)) (node (lf 6241820701) (lf 9298086864632337252424) (lf 6241820701) (lf 6241820701)) (node (lf 16712130791) (lf 97867272699952) (lf 16712130791) (lf 16712130791))) (node (node (lf 15101075617) (lf 900825489529700416) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035271) (lf 8265042157312772997160) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 1728672) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 127554355527716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 15838576688) (lf 1409392645)) (node (lf 59926403964941) (lf 1116985074618007580) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448525) (lf 9150485879449511854132) (lf 14027448525) (lf 14027448525)) (node (lf 139104127639757) (lf 6272631652368769122316) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 1080980466318344220) (lf 31339638464533) (lf 31339638464533)) (node (lf 1630359) (lf 139654083887216) (lf 1630359) (lf 1630359)) (node (lf 132506990739664) (lf 7674584206371291693076) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1237139) (lf 11543085091) (lf 1237139) (lf 1237139)) (node (lf 175926223028272) (lf 9371846796239801221150) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 9150512914241415659596) (lf 1827023) (lf 1827023)) (node (lf 136905708339416) (lf 1071961175657136190) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88255274414894044026257412) (lf 1135014321366990912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893214411) (lf 9150666016837537234984) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 950367285460631602) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 12617826342) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 13959299128) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 918833285130780700) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16175079633) (lf 9298167918430513791028) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368015970476) (lf 76969572433932) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43432789794823) (lf 107214463729692) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098981675319574676) (lf 7084306415907579953182) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843417) (lf 9150503900445091135552) (lf 1843417) (lf 1843417)) (node (lf 66528306044981) (lf 1062952876085444628) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 118757994430600) (lf 954870335466537012) (lf 118757994430600) (lf 118757994430600)) (node (lf 97926681115941660810297348) (lf 9298239963929923944478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 9372081009808703979598) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 8560036937906308562980) (lf 2072701) (lf 2072701))) (node (node (lf 1035920284480454790) (lf 1117004870861127756) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947084) (lf 113261241024556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 1099008065611399276) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 8707664936990316838954) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11342520455) (lf 3539303) (lf 15839232108) (lf 11342520455)) (node (lf 7449436199) (lf 17046683676) (lf 7449436199) (lf 7449436199)) (node (lf 134705007206549) (lf 139650862661696) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773452495) (lf 8781587004781436207116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071629) (lf 138551552344092) (lf 14027071629) (lf 14027071629)) (node (lf 106115557138605) (lf 7379508364282998194206) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056413) (lf 9298167925027583557696) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 91270202982438) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399822) (lf 15033172003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 116559507521576) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 9372081028500401651824) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 97867541135396) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 31338833158153) (lf 1135030264486920288) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806735) (lf 9150512896649229615148) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 91268592222216) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326259) (lf 9003074050948594499626) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 936853181466918960) (lf 1335431)) (node (lf 129204227498123) (lf 1008893184392282140) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412365) (lf 139650057355316) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 639588116121894924) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3342709) (lf 8781713142954398154832) (lf 13624270987)) (node (lf 98968060313746) (lf 1008918473160097820) (lf 98968060313746) (lf 98968060313746)) (node (lf 1777875) (lf 139651802185806) (lf 1777875) (lf 1777875)) (node (lf 13577312605488510795824) (lf 1062927584633159694) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182981059645083369476) (lf 864783498371137576) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140200686117023) (lf 7600923336363444011038) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 9150539933640156676168) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 114359947362352) (lf 2039929) (lf 2039929))) (node (node (lf 352291) (lf 927847087293972544) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 8265060171711282511912) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 122608164306980) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 765703199339659302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 1098976173398360114) (lf 4630683653)) (node (lf 59926403915789) (lf 11543085084) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 9150503893848021368884) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057823949) (lf 90169349013516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988683) (lf 3539325) (lf 11610988683) (lf 11610988683)) (node (lf 11363716797751741415444) (lf 1080987063388209180) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6510288981) (lf 7527172407557188288576) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 8707628896098669903892) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 954857689941966892) (lf 10671546503) (lf 10671546503)) (node (lf 106115624304800) (lf 7822347315643144585246) (lf 106115624304800) (lf 106115624304800)) (node (lf 12986944728738600517712) (lf 9298167931624653324364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615731) (lf 1044949473497514064) (lf 8389615731) (lf 8389615731))) (node (node (lf 125906229469349) (lf 954873085252239432) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 9372080988917983051816) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 116011631607876) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 114360350015526) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 16375513144) (lf 11208302727)) (node (lf 1062952877763625100) (lf 1116991671687872540) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 679955) (lf 9372026952319524274228) (lf 679955) (lf 679955)) (node (lf 62129856929871) (lf 9395634188) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671480967) (lf 107215269134364) (lf 10671480967) (lf 10671480967)) (node (lf 66524816023605) (lf 8855193846986918133790) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 8265069192104676802624) (lf 761931) (lf 761931)) (node (lf 112434528969722038816768052) (lf 107762072190996) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 253979) (lf 1135014320561684532) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 9150359772062875484200) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 9371954912317672259668) (lf 1892581) (lf 1892581)) (node (lf 1711436586065690716) (lf 8707628904894762926116) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 31338833174565) (lf 1008919579315667022) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 136350985551916) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 765699906710355976) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 882808892466692138) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11342520453) (lf 3309929) (lf 8707800055974254477374) (lf 11342520453)) (node (lf 7449600039) (lf 954868679756480540) (lf 7449600039) (lf 7449600039)) (node (lf 9003002018649834406036) (lf 131954818023496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374734) (lf 129751768203276) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114358739894408) (lf 878294296917508126) (lf 114358739894408) (lf 114358739894408)) (node (lf 105565801316524) (lf 8855247890182446678046) (lf 105565801316524) (lf 105565801316524)) (node (lf 2056403) (lf 9298276011418640646208) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513108) (lf 11141382182) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191075032088930599054) (lf 16107044899) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 138549740404776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 950340894631034892) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 1098968476816965668) (lf 2089087) (lf 2089087))) (node (node (lf 57728186064937) (lf 1144037463741677664) (lf 57728186064937) (lf 57728186064937)) (node (lf 100948774286038799349235726) (lf 9371900847131911159852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 103363220209672) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178809) (lf 1044932977064558640) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 114354578456624) (lf 90117)) (node (lf 128104447402121) (lf 1144050657881211000) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 9372026947921477763116) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 1044909887320424456) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490266249) (lf 3309933) (lf 134153170223166) (lf 13490266249)) (node (lf 7583703085) (lf 1144019866924613660) (lf 7583703085) (lf 7583703085)) (node (lf 974937) (lf 116561923440716) (lf 974937) (lf 974937)) (node (lf 62129856946257) (lf 738668407435853838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422724115) (lf 900827138461597726) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 109961766567966) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 8855355999663247949896) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 882798996190953514) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12953329823) (lf 16644333688) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 8265006128515753967656) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 950367283447365652) (lf 7315693605) (lf 7315693605)) (node (lf 115457101795695841518534718) (lf 1062952877159186468) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3408201) (lf 1062963868517138480) (lf 1335443)) (node (lf 128654337392778) (lf 810740295393411100) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750395977) (lf 8265006135112823734324) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 8707529812508821061644) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888523) (lf 3449251) (lf 129757942218856) (lf 24740957888523)) (node (lf 1482805) (lf 954876376337989660) (lf 1482805) (lf 1482805)) (node (lf 1728711) (lf 139652204838996) (lf 1728711) (lf 1728711)) (node (lf 132507192074449) (lf 12617629710) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 1116985077504344104) (lf 14295408773) (lf 14295408773)) (node (lf 139650863194270) (lf 9298023791147809767454) (lf 139650863194270) (lf 139650863194270)) (node (lf 16980353229) (lf 9150666034429723279432) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543862660726840) (lf 12617777208) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 8855392010868080934952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 14161362986) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1044926379994775590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 129754318340146) (lf 13221568645)) (node (lf 130304812884139) (lf 1008900880973791260) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027432137) (lf 9150512901047276126260) (lf 14027432137) (lf 14027432137)) (node (lf 139104127590605) (lf 6567806579146423091212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758734477) (lf 3473791) (lf 13758734477) (lf 13758734477)) (node (lf 134702322573461) (lf 1135039055815114780) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 9150485886046581620800) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 801722101290909716) (lf 2007157) (lf 2007157))) (node (node (lf 14563844233) (lf 1116999921515298860) (lf 14563844233) (lf 14563844233)) (node (lf 614467) (lf 9298113863140357341214) (lf 614467) (lf 614467)) (node (lf 123709622460577) (lf 9372081008709192351820) (lf 123709622460577) (lf 123709622460577)) (node (lf 1007731) (lf 15570567272) (lf 1007731) (lf 1007731))) (node (node (lf 8412526037914533249156) (lf 1135017068199903304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551710733) (lf 8264952087519248678956) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 1827004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 103365501911082) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3473761) (lf 936856487249707076) (lf 1122313)) (node (lf 4228259879) (lf 13690830876) (lf 4228259879) (lf 4228259879)) (node (lf 1744981) (lf 112163071557696) (lf 1744981) (lf 1744981)) (node (lf 8523735119) (lf 882808890453426188) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805698701) (lf 116559171977244) (lf 10805698701) (lf 10805698701)) (node (lf 8254808107) (lf 7379472335485979164702) (lf 8254808107) (lf 8254808107)) (node (lf 1007691) (lf 8265096213702441074752) (lf 1007691) (lf 1007691)) (node (lf 139104664576213) (lf 765702107344224292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072873654468628) (lf 13423370312) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412634141899923931268) (lf 8855247895680004816936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 9372062998708729348180) (lf 1925351) (lf 1925351)) (node (lf 139105067180221) (lf 1044925280483147812) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57727649128487) (lf 1135023667417153620) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960629901) (lf 8855337969871575646252) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 846766899026231304) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 1098981674580869162) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 104466221613104) (lf 1106053)) (node (lf 1044928033423917192) (lf 810734797835190300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125297862) (lf 112162266251316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 936852085713534984) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3457393) (lf 8707908145663846449220) (lf 5033271307)) (node (lf 35737416605737) (lf 1008916274136809500) (lf 35737416605737) (lf 35737416605737)) (node (lf 679959) (lf 138552156323916) (lf 679959) (lf 679959)) (node (lf 62129856716849) (lf 91268994875406) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592287) (lf 123155906297886) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 7822347338732888768584) (lf 6510321693) (lf 6510321693)) (node (lf 8523800679) (lf 1071950180540858410) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454623) (lf 16913031292) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877768) (lf 7527172394363048755240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 127554087092307) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443547838) (lf 107763145932836) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1071984262045827120) (lf 1409359877)) (node (lf 59926672416811) (lf 918826688060915740) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716465226540220488) (lf 9371810779537410097204) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104396091627) (lf 87970325856268) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217805837) (lf 3219847) (lf 134156257230956) (lf 42334217805837)) (node (lf 29140480991253) (lf 1135020364117164060) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 139653010145376) (lf 2023647) (lf 2023647)) (node (lf 1085498367919587536) (lf 10738630676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 1134999473396146216) (lf 1237015) (lf 1237015)) (node (lf 1441187619047669808) (lf 8855337962174994251806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 9372081006510169096264) (lf 1040479) (lf 1040479)) (node (lf 136905708437736) (lf 127555966599272) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414894044227608610) (lf 1116998268757762112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 9150593959243499175976) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 116011227922480) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 936839987327336486) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 936856480001851448) (lf 11074183301)) (node (lf 130303739076749) (lf 12080021532) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 9371900851529957670964) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 9002776796880513089548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080497675) (lf 107212987154460) (lf 2080497675) (lf 2080497675)) (node (lf 134702322458773) (lf 1144052852273938460) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777877) (lf 7822338327135587500096) (lf 1777877) (lf 1777877)) (node (lf 68727597867109) (lf 936830091722686484) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 118757994446996) (lf 864790088797028387) (lf 118757994446996) (lf 118757994446996)) (node (lf 1613893) (lf 9298167906335885885470) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 8855446074954330406990) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114816755) (lf 747687701318516772) (lf 17114816755) (lf 17114816755))) (node (node (lf 92370185240710) (lf 954875284275494988) (lf 92370185240710) (lf 92370185240710)) (node (lf 59928551661581) (lf 105564659515436) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 13154017348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522845) (lf 1062942977795948586) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188989886728839174) (lf 3162467) (lf 13960183888) (lf 1188989886728839174)) (node (lf 7449600049) (lf 16107044892) (lf 7449600049) (lf 7449600049)) (node (lf 102762974726248130400632852) (lf 131954281152576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058063) (lf 12617613324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027071631) (lf 131954482479132) (lf 14027071631) (lf 14027071631)) (node (lf 1414197357364723738) (lf 9150359766565317345310) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1827037) (lf 9371900858127027437632) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 1062939682751217700) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 105564391079976) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 9372063005305799114848) (lf 1990891) (lf 1990891)) (node (lf 139104127525053) (lf 801730897383931940) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31339370061861) (lf 1080987068958376032) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898132620) (lf 9150503889449974857772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803241) (lf 747672308155727880) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227955) (lf 114360618450986) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 129754989428784) (lf 1597573)) (node (lf 368683) (lf 918821190502694940) (lf 368683) (lf 368683)) (node (lf 8781650092016033906830) (lf 131953475846196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 129751499767816) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3228021) (lf 8707908152260916215888) (lf 13624254603)) (node (lf 11216124835161333661736) (lf 1144024264971190300) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 581655) (lf 131955220676686) (lf 581655) (lf 581655)) (node (lf 62129454063665) (lf 855761998687109134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190509573) (lf 1144021518340046878) (lf 46731190509573) (lf 46731190509573)) (node (lf 1040447) (lf 139648580960286) (lf 1040447) (lf 1040447)) (node (lf 8389369933) (lf 9371873840927309676616) (lf 8389369933) (lf 8389369933)) (node (lf 17114783987) (lf 10737877040) (lf 17114783987) (lf 17114783987))) (node (node (lf 15101075617) (lf 900827140743299136) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035269) (lf 8855337967672552390696) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1004393987374891044) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 129753378816036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 15972810800) (lf 2483134469)) (node (lf 26941055082509) (lf 1134999473395925020) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 9371846808334429126708) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127639725) (lf 738667307924226060) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121271134789642) (lf 3441021) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 64325255864357) (lf 1117009263874179100) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023575) (lf 138555109113976) (lf 2023575) (lf 2023575)) (node (lf 7852679219) (lf 9002749779680795328532) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302679) (lf 11544059948) (lf 1302679) (lf 1302679)) (node (lf 1441187619047669808) (lf 8265060166213724373022) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 9150539935839179931724) (lf 2089183) (lf 2089183)) (node (lf 136905574121688) (lf 12751994942) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 99517413531813) (lf 1144021520621748288) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772262603) (lf 9298239969427482083368) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1062965522482430002) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 104464745218086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1071984262045827128) (lf 1006706695)) (node (lf 1062944631225090188) (lf 927840484519739420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966728) (lf 9371954894725486215220) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298226494919463764140) (lf 103363488645132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5301854223) (lf 1335324) (lf 5301854223) (lf 5301854223)) (node (lf 1098977826827436180) (lf 7527028273677414498334) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 9298077853035035983936) (lf 16711885001) (lf 16711885001)) (node (lf 66528305913909) (lf 1098981673104474132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 9298275992726942973982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 8855446078252865290324) (lf 876647) (lf 876647)) (node (lf 14020088513050675347548) (lf 91270471270436) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 126455045701766) (lf 1135019267223158860) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114897932) (lf 116559775957036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 16376291444) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490079) (lf 97867943788586) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490004103) (lf 3178857) (lf 15973449838) (lf 13490004103)) (node (lf 4228210703) (lf 900825483422728220) (lf 4228210703) (lf 4228210703)) (node (lf 134704470204565) (lf 113263120072776) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017742) (lf 114358605185036) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14027071625) (lf 139648916504604) (lf 14027071625) (lf 14027071625)) (node (lf 139101174472885) (lf 7527082316872943042590) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810587) (lf 9150666030031676768320) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 882796797167697958) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 123156577386536) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 9372081032898448162936) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 936838887815708708) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57728185999397) (lf 1144037459110920227) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556295) (lf 8265096202707324796972) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579048063144) (lf 846770197561163784) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391797) (lf 129753781469226) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1071961172301299760) (lf 1597575)) (node (lf 94569476931722) (lf 1080950779503951900) (lf 94569476931722) (lf 94569476931722)) (node (lf 62127843434573) (lf 7379562419573154644020) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930667) (lf 846754804666581004) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 3252619) (lf 129756331606096) (lf 11476885643)) (node (lf 133052988022946) (lf 1080976068271767580) (lf 133052988022946) (lf 133052988022946)) (node (lf 1827033) (lf 123159530176596) (lf 1827033) (lf 1827033)) (node (lf 13577312605488242360368) (lf 9529851918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925139) (lf 900827139132686376) (lf 12147925139) (lf 12147925139)) (node (lf 12886466718) (lf 7822284265248361283614) (lf 12886466718) (lf 12886466718)) (node (lf 15101305037) (lf 9298113886230101524552) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 127554087092272) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 954868685058244672) (lf 417827) (lf 417827)) (node (lf 128107668971721) (lf 8855355982071061905448) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 14966620196) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 93469628776486) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 11945836594) (lf 4630814725)) (node (lf 103915460059301) (lf 900814488306286620) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 9298077846437966217268) (lf 15101206735) (lf 15101206735)) (node (lf 132507057823917) (lf 747674507178983436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472331) (lf 3359103) (lf 13758472331) (lf 13758472331)) (node (lf 103915996995749) (lf 1117015860944044060) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 7600959383852160712768) (lf 5973385289) (lf 5973385289)) (node (lf 16846348531) (lf 93468420816916) (lf 16846348531) (lf 16846348531))) (node (node (lf 10805764245) (lf 954870334929666092) (lf 10805764245) (lf 10805764245)) (node (lf 12953567392) (lf 9150512888952648220702) (lf 12953567392) (lf 12953567392)) (node (lf 12986944728738600517712) (lf 9150666036628746534988) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 13959954512) (lf 8389615723) (lf 8389615723))) (node (node (lf 125906229502117) (lf 1008916280780783688) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772246155) (lf 98967589650476) (lf 15772246155) (lf 15772246155)) (node (lf 62129454243913) (lf 127557510332520) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277077) (lf 127554489745446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 882809993186279486) (lf 11208351879)) (node (lf 3288686631) (lf 1135006070465789980) (lf 3288686631) (lf 3288686631)) (node (lf 1745107) (lf 9298276004821570879540) (lf 1745107) (lf 1745107)) (node (lf 62129856897103) (lf 8707664920497642422284) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892706439) (lf 109964249595932) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119913) (lf 9150341752166807830558) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 8855365002464456196160) (lf 1007709) (lf 1007709)) (node (lf 112434676543674628493180980) (lf 127553281785876) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671579283) (lf 12886237248) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 98967321215016) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 9150666041026793046100) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 93469494558756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 22542605918217) (lf 1135020366734786638) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 138550008840236) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 103364831543304) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227941) (lf 936852087995236394) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11342520453) (lf 3342697) (lf 8781587032269226901566) (lf 11342520453)) (node (lf 7449403407) (lf 1008911876090232860) (lf 7449403407) (lf 7449403407)) (node (lf 9002984002601856041108) (lf 136352864600136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788341966) (lf 134149814779916) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114359947870348) (lf 10940039198) (lf 114359947870348) (lf 114359947870348)) (node (lf 138551351550132) (lf 9150395795362336374814) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056395) (lf 9372062987713613070400) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513076) (lf 93469226172458) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140627843104918) (lf 16107462768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 139649252048936) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 950357387305697292) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529118) (lf 11006312484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727649128457) (lf 1117024662070427760) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 8855446056262632734764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 855758700152225800) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359035) (lf 1062947375842476080) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 127550328602672) (lf 90119)) (node (lf 128104447385737) (lf 1144052854756982908) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717255) (lf 9372062976718496792620) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960235) (lf 9127264264) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3342701) (lf 8560226106682844512324) (lf 1138699)) (node (lf 4362477609) (lf 918844280247222300) (lf 4362477609) (lf 4362477609)) (node (lf 729111) (lf 123158993305676) (lf 729111) (lf 729111)) (node (lf 62129856946225) (lf 7231862345302922264590) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 918823944785068062) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 112160789856286) (lf 532543) (lf 532543)) (node (lf 6510321749) (lf 9150503904843137646664) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 936842191719497770) (lf 2023543) (lf 2023543))) (node (node (lf 15100813471) (lf 16643981379) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 8855301938875533361192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 1062965520469164052) (lf 7852564549) (lf 7852564549)) (node (lf 140204578824383) (lf 1071960076413943844) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597587) (lf 3424585) (lf 1071971067906097200) (lf 1597587)) (node (lf 1417261) (lf 11274616860) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 8855301945472603127860) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 81373255860236) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42333143932939) (lf 3473785) (lf 130857453863016) (lf 42333143932939)) (node (lf 31339638579237) (lf 1008919572671741980) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023635) (lf 131956428636256) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 8560172033800502018062) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295670933) (lf 1116999921246863400) (lf 14295670933) (lf 14295670933)) (node (lf 17047216286) (lf 9371810767442782191646) (lf 17047216286) (lf 17047216286)) (node (lf 1135030266232471756) (lf 9298239987019668127816) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 13872496542763149099064) (lf 127554087092280) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 9298113868637915480104) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108203214782563847118569510) (lf 14965735472) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3514795) (lf 1062940778772693030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 134152364916786) (lf 10000375941)) (node (lf 130303739125901) (lf 1080958476085461020) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353741) (lf 8265096207105371308084) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 765688906225369100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 1144046255204073500) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 9298059838636526469184) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867123) (lf 7674647256766074994708) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14563942537) (lf 1135014320024813612) (lf 14563942537) (lf 14563942537)) (node (lf 1614019) (lf 9371900839435329765406) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 8855392031758801862734) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114833147) (lf 15839002732) (lf 17114833147) (lf 17114833147))) (node (node (lf 8412526040113556504708) (lf 1135017070347386952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162629) (lf 8855247897879028072492) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129453998121) (lf 14161526846) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440925) (lf 855777391849898026) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188972292462395396) (lf 3490145) (lf 1044942878306795588) (lf 1188972292462395396)) (node (lf 3288653839) (lf 13825064988) (lf 3288653839) (lf 3288653839)) (node (lf 64327135043605) (lf 113262583201856) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 1044938477039058956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026924173) (lf 116561319460892) (lf 14026924173) (lf 14026924173)) (node (lf 1414164371210584090) (lf 7527046288075924013086) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 614427) (lf 8855392024062220468288) (lf 614427) (lf 614427)) (node (lf 139104664576181) (lf 90170691289124) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072873654468620) (lf 13691805772) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670170696942895236) (lf 9150395800859894513704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 9372081013107238862932) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 1062939679261065252) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338833174537) (lf 1144030864524427348) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 9150485875051465343020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899561) (lf 8560027915313891016712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 12617859114) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 107764756545584) (lf 1138821)) (node (lf 127554691580040) (lf 10603446300) (lf 127554691580040) (lf 127554691580040)) (node (lf 8191291231262545068174) (lf 113261777895476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846282987) (lf 1044938476770623496) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722763) (lf 3482023) (lf 127556503011396) (lf 9597722763)) (node (lf 62125695672361) (lf 1080973869248479260) (lf 62125695672361) (lf 62125695672361)) (node (lf 778311) (lf 139651667968076) (lf 778311) (lf 778311)) (node (lf 62129722695761) (lf 846770197963816974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 1116999920575774750) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 131951999451166) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 8265069196502723313736) (lf 6241820749) (lf 6241820749)) (node (lf 16712130803) (lf 1098971778305130538) (lf 16712130803) (lf 16712130803))) (node (node (lf 1581217) (lf 17046986878) (lf 1581217) (lf 1581217)) (node (lf 99135754527527676485861384) (lf 7600959370658021179432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 130852622024787) (lf 16443580645) (lf 16443580645)) (node (lf 1148555359906676926) (lf 114360215797796) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 15570108464) (lf 2483101701)) (node (lf 24741897609229) (lf 1008898681950502940) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 8265042163909842763828) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873101) (lf 1062937482385784844) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987412517) (lf 1144027563506122780) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 136355548954736) (lf 1826967) (lf 1826967)) (node (lf 132507124990160) (lf 6567779561946705330196) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2080563219) (lf 1135014319756378152) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047669808) (lf 9150485867354883948574) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 8265069198701746569292) (lf 778271) (lf 778271)) (node (lf 136905708437720) (lf 134153036365940) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88255274378863047984037892) (lf 1116999922857476160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 9298167911833444024360) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1826864) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 1044926379994841126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13153894456) (lf 13221666949)) (node (lf 130304812884109) (lf 864790088797028380) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206729) (lf 8855446060660679245876) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368016167084) (lf 93467883945996) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789794827) (lf 92369915805724) (lf 43432789794827) (lf 43432789794827)) (node (lf 846776247694688404) (lf 6641584558137745408030) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272265) (lf 8265060184905422045248) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867093) (lf 1098959680723943444) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118757323341960) (lf 864790095440904244) (lf 118757323341960) (lf 118757323341960)) (node (lf 46734412161093) (lf 9371954882630858309662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 9150593980134220103758) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17114816747) (lf 747687701855387684) (lf 17114816747) (lf 17114816747))) (node (node (lf 126455112851618) (lf 1008918479804039244) (lf 126455112851618) (lf 126455112851618)) (node (lf 100344827939109294114947140) (lf 109962706092076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 13959323728) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359007) (lf 1098971775351783466) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989886728839172) (lf 3228003) (lf 1071984267280367720) (lf 1188989886728839172)) (node (lf 7449485327) (lf 16643981340) (lf 7449485327) (lf 7449485327)) (node (lf 102762974726246480931749908) (lf 136352327729216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735759) (lf 8781532961585907662860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805682313) (lf 136350381572124) (lf 10805682313) (lf 10805682313)) (node (lf 1414197356559417370) (lf 98966650126366) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1810643) (lf 8855446067257749012544) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 11007164452) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960965571011592206) (lf 14227767363) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912811079) (lf 112161460944936) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 9372081019704308629600) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 7674647265562168016932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26940786647049) (lf 1117015863829921888) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789159081) (lf 747672308692598792) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277107) (lf 8781695107665167712298) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 130854501072944) (lf 1138823)) (node (lf 352267) (lf 927828389891653660) (lf 352267) (lf 352267)) (node (lf 1712209) (lf 136351522422836) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 130851011411976) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 3277173) (lf 8781695128555888640080) (lf 10403045515)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 136353267253326) (lf 974871) (lf 974871)) (node (lf 13577312605488510992464) (lf 936826793187737614) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801187861) (lf 11275624488) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 7379562407478526738462) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 8265096218100487585864) (lf 6241755165) (lf 6241755165)) (node (lf 17114783975) (lf 12617777200) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 918839888039215168) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 9298059825442386935848) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 122606552743972) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 130852890460196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 16375513136) (lf 4630618117)) (node (lf 59926672416805) (lf 1144006672784883740) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595529) (lf 8265060178308352278580) (lf 132505178595529) (lf 132505178595529)) (node (lf 130307900154029) (lf 846766899294666764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 1135023662652096540) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002143725928598) (lf 139654620758136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896691) (lf 90169885884436) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (node (lf 175926222979120) (lf 8855355976573503766558) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826975) (lf 8855446073854818779212) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 936856485370658884) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980235) (lf 9372026945722454507560) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 14966734898) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 107763280150566) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 15570108472) (lf 2617319431)) (node (lf 1062952877763674252) (lf 1008905279020367900) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 696403) (lf 9150666023434607001652) (lf 696403) (lf 696403)) (node (lf 9298240007367613317292) (lf 1062926485121531916) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671480971) (lf 1597468) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319459988) (lf 7822176178857304195102) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777865) (lf 9371864829330008408128) (lf 1777865) (lf 1777865)) (node (lf 68727329300565) (lf 12617678868) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080612379) (lf 1080971125033140276) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 9372080983420424912926) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 9150593983432754987092) (lf 942183) (lf 942183)) (node (lf 1711436586065756268) (lf 765702099828031524) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1384489) (lf 1135019269370642508) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 123156845821996) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404841) (lf 76974940848136) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522847) (lf 1062942977796014122) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261111943) (lf 3211625) (lf 16376103028) (lf 110512261111943)) (node (lf 7449600043) (lf 918839882200645660) (lf 7449600043) (lf 7449600043)) (node (lf 9003002018649834406084) (lf 116561655005256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788374758) (lf 8707908114877520871436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87970460827784) (lf 139651063988252) (lf 87970460827784) (lf 87970460827784)) (node (lf 139101174472877) (lf 7600869293167915466782) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056415) (lf 9298239982621621616704) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 1044926383753330726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86441664369572064459407374) (lf 15033172035) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 131952670539816) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 116011094310920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 1044925280483213348) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112224777) (lf 1144037461594194016) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 8855392013067104190508) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855486620552901755048) (lf 93467615510536) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506485) (lf 134151828045866) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1098982770468175920) (lf 1204363)) (node (lf 128654404575394) (lf 1116979577059786780) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750412361) (lf 7527136372163099492404) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930637) (lf 8559928838321111941132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3375481) (lf 130855843250256) (lf 13624500363)) (node (lf 1089970077883973778) (lf 1117004865827602460) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777863) (lf 131955623329876) (lf 1777863) (lf 1777863)) (node (lf 13577312604388730732592) (lf 1044913185855307790) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295408787) (lf 918841537642201128) (lf 14295408787) (lf 14295408787)) (node (lf 17047224511) (lf 8265006123018195828766) (lf 17047224511) (lf 17047224511)) (node (lf 16980386013) (lf 9371900862525073948744) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 129753110380592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351843) (lf 954870336271843392) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 9371864816135868874792) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 122606686961702) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 91263223595046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 12617924658) (lf 9463472261)) (node (lf 95119232770189) (lf 918828887084204060) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948559) (lf 9371864822732938641460) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091597) (lf 8707610877302113878028) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996995733) (lf 1135030259721961500) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901717) (lf 7822320312737077985344) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 855765297221992468) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 1008900885470511148) (lf 10134659209) (lf 10134659209)) (node (lf 12953551008) (lf 8265096195010743402526) (lf 12953551008) (lf 12953551008)) (node (lf 1585320401457348696) (lf 9372026965513663807564) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1024123) (lf 1062977066146562152) (lf 1024123) (lf 1024123))) (node (node (lf 6641602578041397330052) (lf 1080973874818842696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634004080183119200394) (lf 7379508371979579588652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500755017) (lf 134154580099188) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293461) (lf 129753513033766) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 936853188714823742) (lf 13355835527)) (node (lf 4228259883) (lf 1144013269854748700) (lf 4228259883) (lf 4228259883)) (node (lf 1728707) (lf 9372062981116543303732) (lf 1728707) (lf 1728707)) (node (lf 69826572574799) (lf 97865930522636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 112161125400604) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023593) (lf 9297915704756752678942) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 9150512907644345892928) (lf 761883) (lf 761883)) (node (lf 139104933028083) (lf 129752305074196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671579275) (lf 13087801408) (lf 10671579275) (lf 10671579275)) (node (lf 117111747289221) (lf 7379508369780556333096) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9298239993616737894484) (lf 1990885) (lf 1990885)) (node (lf 1711436585663037532) (lf 90163711967268) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 139649520484396) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 10738532360) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 1044938479052324906) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384585) (lf 3178861) (lf 114361960628286) (lf 1384585)) (node (lf 7449600015) (lf 1080969471201902620) (lf 7449600015) (lf 7449600015)) (node (lf 9003002017000365523092) (lf 138551887888456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144045712696983758) (lf 765699907113009166) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114359947870344) (lf 13087522846) (lf 114359947870344) (lf 114359947870344)) (node (lf 138551351550124) (lf 9297969747952281223198) (lf 138551351550124) (lf 138551351550124)) (node (lf 1663131) (lf 9372081002112122585152) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618382004) (lf 801734202898137130) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140627843104910) (lf 16107044931) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 7379562412976084877352) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 1098994316951322636) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 882808892064038948) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57728185999369) (lf 1135039060579942512) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 9150593961442522431532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 1044909887320358920) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 11945787440) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 129749620293680) (lf 155655)) (node (lf 92919873962120) (lf 1144052856904466556) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405532717199) (lf 105565196386356) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 855787292420718600) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3285391) (lf 8707800059272789360708) (lf 1006739467)) (node (lf 7583703081) (lf 927851479636181020) (lf 7583703081) (lf 7583703081)) (node (lf 680007) (lf 131955086458956) (lf 680007) (lf 680007)) (node (lf 62129856913489) (lf 7674584203072756809742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 927831144039825438) (lf 12013707411) (lf 12013707411)) (node (lf 4362592287) (lf 113260301500446) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 9298077857433082495048) (lf 6510321741) (lf 6510321741)) (node (lf 8523817079) (lf 1044928582776586282) (lf 8523817079) (lf 8523817079))) (node (node (lf 12953329823) (lf 16644595832) (lf 12953329823) (lf 12953329823)) (node (lf 99135164195684672269221896) (lf 9150449844055423057960) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 14161510560) (lf 7852564517) (lf 7852564517)) (node (lf 140204310388927) (lf 12617809956) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 13959299120) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 864783491727163420) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 9150449850652492824628) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 738678309214519308) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888517) (lf 3506553) (lf 134155988795496) (lf 24740957888517)) (node (lf 31339638579221) (lf 1080977167783411740) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 136354475212896) (lf 1728663) (lf 1728663)) (node (lf 1085498367919587536) (lf 130851414065166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136283269) (lf 1134999473395925027) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 7600959365160463040542) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 9298276015816687157320) (lf 794719) (lf 794719)) (node (lf 136905775554793) (lf 1310776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078370853) (lf 1116998268757737507) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769480) (lf 9371900844932887904296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 14161510448) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 11140464678) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 1540152) (lf 11074117765)) (node (lf 103915460010125) (lf 1116987273641295900) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 8855392017465150701620) (lf 15101206733) (lf 15101206733)) (node (lf 130307497500845) (lf 846770197829599244) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 1135043453861691420) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368585) (lf 9371846814931498893376) (lf 14564368585) (lf 14564368585)) (node (lf 66528306159669) (lf 9002812830075578630164) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 87970997764232) (lf 12080930868) (lf 87970997764232) (lf 87970997764232)) (node (lf 1630403) (lf 8855446048566051340318) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 9150539936938691559502) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16980599027) (lf 15973220462) (lf 16980599027) (lf 16980599027))) (node (node (lf 6912548903) (lf 1144024269602144328) (lf 6912548903) (lf 6912548903)) (node (lf 44535388872717) (lf 9150395803058917769260) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 14966833214) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473693) (lf 936842186350526506) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 13154877508) (lf 9740205152082650513412)) (node (lf 7449485351) (lf 14227767324) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726248130400632900) (lf 116561118134336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090831) (lf 1062952875548573708) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805698697) (lf 123156241842204) (lf 10805698697) (lf 10805698697)) (node (lf 1414197357364789290) (lf 8264916051025648255006) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1007643) (lf 9150539929242110165056) (lf 1007643) (lf 1007643)) (node (lf 139104933028069) (lf 90170691354660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 9297969753449839362088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 9150666047623862812768) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 1071946878650023972) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57728185999399) (lf 1144030866671910996) (lf 57728185999399) (lf 57728185999399)) (node (lf 8117504253868195217548) (lf 9371846803936382615596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 9002749773083725561864) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309873) (lf 104465013653546) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 114361826410544) (lf 1204357)) (node (lf 127554691563656) (lf 864777994168942620) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092566125297806) (lf 116560312827956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 12617580552) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3506545) (lf 129755526299716) (lf 10403029131)) (node (lf 62126769446957) (lf 1117002666804314140) (lf 62126769446957) (lf 62126769446957)) (node (lf 778263) (lf 116562057658446) (lf 778263) (lf 778263)) (node (lf 62129722695729) (lf 93468018163726) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190509587) (lf 1134996726899245086) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956063) (lf 136350046027806) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 8855365006862502707272) (lf 8389369941) (lf 8389369941)) (node (lf 17114800375) (lf 11409817642) (lf 17114800375) (lf 17114800375))) (node (node (lf 1843361) (lf 17047249022) (lf 1843361) (lf 1843361)) (node (lf 128106595147973) (lf 7822320299542938452008) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 1310803) (lf 15638241477) (lf 15638241477)) (node (lf 1148553160883421374) (lf 8781695104366632828964) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 1071986461069115440) (lf 4630585349)) (node (lf 59926403964965) (lf 1080956277062172700) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595533) (lf 8855337974269622157364) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057873069) (lf 10738565132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 1008922871206674460) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 138554572243056) (lf 2023623) (lf 2023623)) (node (lf 132507124957392) (lf 738671706507608084) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 2080563207) (lf 810742501865848876) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028280) (lf 9298059819944828796958) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 8855365009061525962828) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933528) (lf 1540256) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291179273090748661770) (lf 9371954888128416448552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 116011094655026) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 11140530214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1071971067906097208) (lf 13221798021)) (node (lf 846771849111306380) (lf 900818886352863260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948553) (lf 9150593965840568942644) (lf 16174948553) (lf 16174948553)) (node (lf 8855504637150434525356) (lf 801717702841729036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080497671) (lf 107213926793244) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675319574692) (lf 92369580261406) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950553) (lf 8855355995265201438784) (lf 16711950553) (lf 16711950553)) (node (lf 68727597867061) (lf 9932570644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118757994446984) (lf 864790088998453300) (lf 118757994446984) (lf 118757994446984)) (node (lf 97926681079912863791333380) (lf 9150666011339979096094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 9298276019115222040654) (lf 843877) (lf 843877)) (node (lf 1144052860663513322) (lf 7674593222366639472676) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1035920284480454790) (lf 1080976073842098252) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344237589254090412032012) (lf 112161729380396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205353373736) (lf 14966980688) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408159) (lf 11408900138) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122439) (lf 3309923) (lf 15570796648) (lf 1122439)) (node (lf 2886000655) (lf 16912449564) (lf 2886000655) (lf 2886000655)) (node (lf 134704738771093) (lf 138551351017536) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773485263) (lf 107761535320076) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026907785) (lf 136352529055772) (lf 14026907785) (lf 14026907785)) (node (lf 11585104751532353863706) (lf 7084360459103108497438) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810635) (lf 9150593972437638709312) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 765703206855852070) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 113260972589096) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 9298276037806919712880) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 9002812838871671652388) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57727649128485) (lf 1117015865977405536) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 8265069181109560524844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835670185) (lf 8560036922513145774088) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309875) (lf 127554758180906) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1540144) (lf 1204359)) (node (lf 876587) (lf 954849988058529820) (lf 876587) (lf 876587)) (node (lf 44535523156041) (lf 138550545711156) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 6051171644292049518604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3309941) (lf 127557308317776) (lf 11476787339)) (node (lf 11289920812058490978322) (lf 954875276826345500) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 103367511432038938879508502) (lf 138552290541646) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312605488510992432) (lf 1044913185855242254) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836931262867980292) (lf 13087604776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8523341855) (lf 7527136360068471586846) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 8855392028460266979400) (lf 8389369885) (lf 8389369885)) (node (lf 1144050661371822310) (lf 104464342564912) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 9371846801737359360040) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 122606552809508) (lf 15906676901) (lf 15906676901)) (node (lf 3252619) (lf 134151425392676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 936846584397103154) (lf 2483200005)) (node (lf 59926672416781) (lf 810742494416699420) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448521) (lf 8855355988668131672116) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091621) (lf 8707601870102859120652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121271134789636) (lf 3506557) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987297813) (lf 1144030862041055260) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 16846332147) (lf 765693303735009300) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546515) (lf 918841537910636588) (lf 10671546515) (lf 10671546515)) (node (lf 106115691421857) (lf 9150503881753393463326) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843297) (lf 9150593979034708475980) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 13154648132) (lf 8523849851) (lf 8523849851))) (node (node (lf 125905692598437) (lf 927851487487967304) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 9298275998224501112872) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 1826872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 8781587019075087368230) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 15838576696) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 1080962874132037660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 942163) (lf 9298239976024551850036) (lf 942163) (lf 942163)) (node (lf 1957999) (lf 1071933684510490636) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 105564055535644) (lf 13892706443) (lf 13892706443)) (node (lf 35737953542185) (lf 8264898036627138740254) (lf 35737953542185) (lf 35737953542185)) (node (lf 2040025) (lf 7822347334334842257472) (lf 2040025) (lf 2040025)) (node (lf 68727329169461) (lf 104463537258516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 1116999922052169780) (lf 237595) (lf 237595)) (node (lf 112713432342661) (lf 94569274638376) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 9298167936022699835476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436586065756252) (lf 846770199440212004) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 26940786663461) (lf 1144026468625399884) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 131952938975276) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 78074452492296) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 11408965674) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122437) (lf 3228009) (lf 107764890763326) (lf 1122437)) (node (lf 7449436175) (lf 927847081589604380) (lf 7449436175) (lf 7449436175)) (node (lf 8117540287063797563540) (lf 123158724870216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796814) (lf 8781713105571002810380) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 936836692953890952) (lf 756694358199435294) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 139100905971885) (lf 7822230222052832739358) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728715) (lf 9372026958916594040896) (lf 1728715) (lf 1728715)) (node (lf 139104664330421) (lf 1071947981517602854) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014166282383) (lf 15033983072) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 136350717116456) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 9127485448) (lf 1876069) (lf 1876069)) (node (lf 1139544861982818492) (lf 1071946878650089508) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 31339370061833) (lf 1144037459110920259) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 9150539918246993887276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 74770549178376) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522869) (lf 855781789896425520) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 13153894448) (lf 1335435)) (node (lf 1053936882281627786) (lf 1134993975837704220) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 7600923348458071916596) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930605) (lf 6272559594774731063308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 134154378182736) (lf 7453250302387237781643)) (node (lf 1089970077883973778) (lf 1135019264605519900) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023641) (lf 136353669906516) (lf 2023641) (lf 2023641)) (node (lf 132507192107241) (lf 882808890587643918) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283283) (lf 1008898686447255592) (lf 117110136283283) (lf 117110136283283)) (node (lf 139650863194270) (lf 8855301933377975222302) (lf 139650863194270) (lf 139650863194270)) (node (lf 14832804045) (lf 8855446071655795523656) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164280) (lf 1310768) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 8265069178910537269288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 122606687027238) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 855775192826642470) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 104465550524466) (lf 10000343173)) (node (lf 130303739125925) (lf 927836086473162780) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 8265069185507607035956) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091565) (lf 91268860657676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3408255) (lf 11610988677) (lf 11610988677)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 8265042170506912530496) (lf 6510288969) (lf 6510288969)) (node (lf 16846315699) (lf 1062930883168043028) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805747849) (lf 1008913530458210348) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 8855392005370522796062) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 9298276018015710412876) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523833451) (lf 1071984265401319528) (lf 8523833451) (lf 8523833451))) (node (node (lf 8412526040113757855906) (lf 1117002669690388552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679437) (lf 7527082324569524437036) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 1540179) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 801734195516145706) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 1044939579771912254) (lf 11208417415)) (node (lf 3288686607) (lf 12885426204) (lf 3288686607) (lf 3288686607)) (node (lf 1990867) (lf 9372080995515052818484) (lf 1990867) (lf 1990867)) (node (lf 8523751535) (lf 1062926485121597452) (lf 8523751535) (lf 8523751535))) (node (node (lf 927828394254614662) (lf 112163272884252) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1405189058262892584) (lf 6641602572536254922782) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 680011) (lf 9298086860234290741312) (lf 680011) (lf 680011)) (node (lf 136905641320661) (lf 134150351650836) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86871821664394) (lf 13422362659) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172896167502018) (lf 7822230227550390878248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9372026969911710318676) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 103365099257892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31339370061863) (lf 1080980471888609364) (lf 31339370061863) (lf 31339370061863)) (node (lf 121509793800333) (lf 7822320301741961707564) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 6125057697579801018376) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326245) (lf 1062952877561839658) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646729) (lf 3195245) (lf 127556100358206) (lf 1646729)) (node (lf 3288703017) (lf 1116998268757737500) (lf 3288703017) (lf 3288703017)) (node (lf 729171) (lf 139651399532616) (lf 729171) (lf 729171)) (node (lf 1974385) (lf 10738581518) (lf 1974385) (lf 1974385))) (node (node (lf 114359947853960) (lf 878307491057238046) (lf 114359947853960) (lf 114359947853960)) (node (lf 138551150149804) (lf 9371756724247253647390) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056347) (lf 7600977402648716738632) (lf 2056347) (lf 2056347)) (node (lf 9150688575524852891828) (lf 93469226237994) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191210140627843072142) (lf 16107724912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 7600923341861002149928) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 950363984509779982) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 936852087592583204) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 92919941079177) (lf 1144046259834699888) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 9371954890327439704108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 9127198728) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 12616925232) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p34986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217443288bd10ce1fec45d880f05d61dfc1308330a433146c2238546a42f01fc2fa521589fe1dc2909c61d21554846388870d0ae9458e8b1816ea41f22c44578758a41b201c40788bd10ce1f34432816f09ba14f28afd15f1175482e387920989ae1cb2903c66d08154816299831902f613fc3c551c5a38a1f32901c4030ced48063a6874b0ae91b0622f874b0d8147fe13b9014a3fb037420651fb88b6147c23c51f988b611e223ac35508e947de21883b107cd47d62848527100e217445683310a7e1a443ac51f3901e1f4c0b851f187560fb28f7c0a102c947b60b291eb814203d28f4c45b08e9479e43388648483181434f8240a3cb041c14c51e382ae058a8bac5dd22e947863e691df917a477640383309133169c2c58898a3b7121429e51d9a07a3e1c8ebc2a5208d47562c68730a3a71b843778574a3971c3c29986dd0dce1d148e551d18a5a0c440b7517d88aa45f28e7c85f116222bc8e6c73d0ead472e3c491c98cca19a42ba51c789ae052a8e1c52b2385471645e885ca30314ac8c051c38a7a217445e91818f9a22ec8c051a78a56469a8c1c517230546b629791aca383057406a8178a37f42d48dec32f23772194433880ea373134c2f48730a30b461442351b790ba46d645e88baa36717a435851b18a4618f43b9518f822a463a8d7c85d2169460e1879182a35b132428c8548a3571df445d88bd100e0cba8d4c65f0efd469e284915b231222bc24188b110be14f28d2c52f22fd468e1448330a3430dbc1d3519fa1a21d5a8cec8b1115d466e296830702b205ba8ccc8b3109211aa8cbc85f216946564268867116e1d5a8c9c38d2323211c411c8b1104545ee26b917a9093228c424518f8a22462e22a918aa31b0bf437582f8a31712e423590db21694626295873722b61df48c3c8af230b22c445f51838a561cdc8ad88af11621f3c45f918182de12543be517f899e45b28bec46b1092228c3e28162a2f7060c099814aa2f3169c3c451778eae14f4868d0d1115d45d638785330ba215d43a686650f1145ce22d86ed0c1e15d28b8c6dd0dce15d23e9c8670fa545be45887c2a2db14742a4516b89ae052c8b4c4b30e59459e390916590ca219c4535163865e45863e6915f917a201a8aec5330e1e1e2a8adc7370ead45660b191578f9a455645e87c08cab14bc32a51538e1e1bc4264872ca2a305740bd41ad807606b28a7c51f06aa11da2dac09121f916ce2da85b3096907460cf85b503a1453602280c6a29712c41d051498b1617ca8a3c58d0be509062c5864e844306840488241044145163058091048a088288ed11d0fb144a62d69128a2871d9c2c98652a283182c10e42c383460b0a89fc5990df5150e24e849f0a850b0e08382c3053d44f628c8478a277134c2f7872ea273025c10f481d90b6207289bc371074d0dce1b98026a26b0d042328350a267068c2b1856b03a6005c1505131860e2bb2897c1a3002a00740e98565054144b604380aca25716342fa50e1809a11cc09448998d3e17d20e8c06103a11e8e02690e08e671e8c44c472b8e56127c3994877913621da894c05b03a51ec645587b08f271e4c00448939126449e44d888086cf0d141f0836686a70d042c2846506a544960ce804b058a07123f4c8a90fd1225e27d83ea8eef0fbc44b476f8ede13c43bb5123868a0d9a890c061096922562d385f49037206c44388948f37040c40d879b0f76046288fc05b039d447645587e2a237072c0e680150ac6088a88cc017025121b60ce886c910b1e8c44247e191521f8288bc19d009e16740e1440990fa189a02ec34700ba10242d78378a22b181c3048500a227181433a51118c16087a3f6c79b0fd9443e3f488a90ff144361a2804f0b3a0d8a3dec345009e16741b2479f82320fbe3cf87bc800f066c00343a98336079c1d48007800e0a5a1f4c3ef09de0fa2885c0b52213220c3dac85b0f69441e3d9910591362062881c19d009e16740e0510191021f6e44d87daa1ff185404e8220853f1ae414f486d8b361ae414f800f03891e5e3cb886d0aad43f6308821e8cab146426285468ca319442ad8654a1f722f43e650f98b1e17c287bc5950ed943d621285c121252d665ac85c517c943ce10682070b2217c2878c09d0a0143be04b860b044543b6383872306662284451880a8a8714bc2a1878909f6102a875c8a5104f223441345fb8a5e133422685468bf317ec2ac85f89bcb078c0eb8de4a1d314bc2678548a19714c48654397872e0e3c25a50e78c2219da872c613043d438e0ae80268753168c0e443a3875212741d150e1868a11cc2cc83668c1f183c3068500a1bf13540a650dd89aa053a86dc85f0b9f22c442345cd8b9e153c2e650d982c2435e42488a30f89435628581610a76434e3e190d19162217a420c3ad079d082e0ce819f04151e963d28840a19f04940a6448f892a123c3be50cd8a620dbc1d8842d0819432e1b78410887f14bc21f851b0a89432635f829ea18f37ac6fb81e71bf919ee30882228cf319ec2b18678a18b135c0a750c38a5a05643a0817121831df485fc7d310ce23120a8c15705d1051e0a884a1028d42f604d8220a177180c31250b98b1a17c285bc2d9065d18c631886430ae9191631986450ae942d629384b90a0a14f2859c08f01261402858c56f0ab6012c0e250af820e0a72856c1950359) (ReplayFast.packedGroup 6 0x228c412493986562f2c5ab8bbb127e17a4920870f0e521ba4375918d0d861d148ae831b127a055c38785330a162ffc1a392e1127224bc25c92bc927f2d5c5e5832b17de2eea49ec93d127e4b825f7c7450e1e14cc8ae8bdf17de0c6c5ffc133096a0a146d34bef8e8a1c3c29987890cda19a41a3837900324b825efd18d0e592eee5ef9241065617a45e592df17762fbc5ea4bbb96ae0b5c5dd4bf9a43a2fe25f4c30917d12f7e5e58b5717be4c045ea4bdf97de0b5c5ef921b17b92f7e25c84bf17be11e45de4bef97de2fa45ee4bef86122f725f4c74117c3486c241812686570cac26a8b5717960cac96c8bff0e8a127c24d87890cda195c25b84d109962f845fe893d127e2fcc5f785c70a520dac97a8be9082e0eb41a683f725a20e1297ac7450a464c1296cc4d525b14bc643491e30f97204c3e552d9896e13445f3852725e92ffe3a2929d25e22f925f3d2ff17c10cae5e58b5717ce2ffc98692fb2482055c19582dd17f90cae9208ae7060e1d14299832b25b14c369548bd517962d5c97dd2fb17b14c2e099818100fe052297dc527246a2194433880f060a4bea5ffcb5717fe490628e924097ff2ffc979cbfd180a1d04184921b090612e40938bf705ae11e45e34bff85ba4a749318bfe97cf2f9c29992f32613063c8b652f396ae2f2c9798bd4865714b43368bef050a034c19553078592052a982c63d23621db417c93038dca1bd48e44be796ae2f2c979930317ca2f9c16e92638a56498a981cb5717964bfc980c52f0a3a11442a252638e82498a97fcbfd17fe171c26182dd0e0e1d04184889d8e46227497ec8bd0a5622ec3be52f78a5e45b2979c52725ee1d1497892f317c94bc629384bf25fa1c145ec82dd246a171c97852fd8a661e2c3c483030cda4bf44328867101e4bea97ec4bf0a16149c91a853b083a2fc297dd28f17b14bde97b8be517ce4be6260921aa5ef149c25f92f5a4363014979c2dd246a2194433880f24b5486e0ab850b0a4e1d0490d853c8fd7226c3f552f1a2ca1c8a977c8bd11764ba63a092e8a5db18f43b752eb8dd61cb2974c313235314ac8d452e78a161d04972c157062a470e8e192e3890a120c860517f8a5e063c8bf52e189ae1c3c8e5872ca5bf1bac395522f8a5e062491751f18d2a0fdc30c91f0a5bb14bc28e84d1031e152296dc5330cda4b6618d878ca3fb14d41b7843723f94b5e42f88b10f86059296ac4cb08f14b4e29a866d01ba1e24257922aa5a320e4410527f8e8214ac93f52cf8182009a234c45508d149862969260a59b14b41998807101622f445187cd114205bc24a8722a597058c964d16f10112f8e2e185c717c547ce1a6908c865747cc19552c786d60e2a962c18f0bf54b0e264921ca58314448be52bf8e6216ac25a52bd822a45f295dc70f0e594ae61a68384a56f04540b152b5855e058a3cec00910b61e7237bc53d216a12dc5fb84798dee11e287ec1a121f94ace03f844f01f94ac605080f8a55f1154086846aa40f0dbc90352ad89aa01fc07f80fd011a031c024804507424a6e2588148914b1c8c32e929b11492136433884ca55717e47a14839917a20e2953c52b0e0e4a9a888c1a122214aa628e925d8a5e061492e52a78cbe1a6c3c091b511114a9639486c122e94a8e27384db02c5487622d921ca53b0b7494e52a188aa12f408a86d30a2211aa23ac45b08e9453e22d914ea53f21a491f8334a377149c91a91bb216d4a76293923510ca219c4079290a5371a6c445c88d111545a62509168a533148c31e876ca52f1c442e88728a52b148c3b65293821a054c0b1521d8dd2487223cc45b0a4211e2863c1330a6a06040bc814f0296035494941fd9f4607f486352938236492a948c28506694a3e16e928aa51b10d4865528b850a0cca8b1c52d22c54a2622d8478a50f1c8493ad275115d4a168ce8808a5070c54860c52b218146ae9268720824f14ac8d5411f824e047c01352818d9e45da93fc3130ef949f6182886510ce203c8d1527b8dc615d28b3c4c1216a1b4c8b352318a4e142439b9230908f143c4235279822a1444369917ca4ef49a40a552759162227a939c7c910ce22da423c7370e0e115425e86cd108d49c639e926f8d9e1d5a860d0c102dd49b62fc8f2aa4d7132c0a55269821a058a933c4550d9a11aa932c5c10d35498e3838309235549860b79161a2c20cca92fc52f24bb13442a4515fa2be0cc292dc305065d4966293923510be22c43e1850b021a478a92bc077028d47ae06491eaa4ab1b348e6525386160cba928c07f21b9493e297922e908f11ac423884d1162219c44f88bf116e1c743bd86810ea549362e7889ea49701dc0378026a4931c1c8c451778a4e130428491768ffb22c43fe524788aa0d342335245a36a2272921c7130e2a15d2920c52f089613342a2523f9026204291ec8c3107f223441f523b8c7a11241f552398d9e1c8291bc2f3067948d6260850b0a7948ce30e85c1214548c63be91b70a7948be228854a88f3049423c522d8a560c5c8d44539897e10a429c522b887a1042914c4910715489e28d84450a8948962ee8575244718ac3a4876ca30316440df515582aa1cdc18a816322aa4602910d1551175487e45d88bd0f82058a90ec52108f1476e403880f117a219c3e6886523b605ba89ec45b2279486e184852b24351f5640987d4a437)) (q (ReplayFast.packedGroup 6 0x1512997c5c107194cb63c987b8a657013c2ce81c4a65312441c253278cda4c963a28788a6470eb41fb532190720fda98fc3cd09c61d6297fc4af0e614b6e0268362a5a7197c3bd47958f2a02c295ec3b1081948361aa920ca46b021c3c987f8a45719741fb520d8bde0e8a903c737245947c62c7835e8f2b1e543d951db8fba1ed405b518b8a3215228b9c10d23f5455601f804308ed45061ad91e8a237043423d50d588361874867c3cd07ee20e441850c38a5247c26f2c6df22e522f626592fe9163135c90e48aba5a64b6a454c5112579228e28b91549143149c906489b8a4e476a3cdc2a90f35223629390d4910f14148c5487f862a430a43dc435240d21c6298922a835b16240d6486f8a2e456a435c5272469219e0d0911a90b706848a0485983c23792409c4cb219d05c629681708a83149c2a0429783360a5a1a7c341069d0d461a08350835706540d541b1832a06c21fcc52907f111ae22a846a88cf1154233446d88aa11b229fc5270a7d1df6295877c82eb14b40ba416d8a5a05b20b9c52d02e51dfe295877e8ef714ac3bd47838a561e0a1ffc52907fd0ff629483fc87ef14a41fb43fb8a520fea0d7c195035d06a60ca81a89007204c40147f790261fda428c86710a11f2643387c89053219c414479591361e523d5c89b0f55205e45588168fb322ac3ec4857915621fa41ac88d1069125e45184969067228c450482b916220aa417c8b110651fce45887f2900b22f441747fb917a1fea3d0c8050f412156402887a903f201440f484390b6210a3d6c85b0f591eee44387ba8aaf22a42ab43af91520eba3c9c8a90f25169643885a48aaf21ac2ab485390de155a274c85909d1214642b84e8905f214c274482b90aa13a224bc851092d0ebe41583ae905b20b41d747a1905e0eba004c7a100111e663cc80088f2b1e5400452838e0e07263a081592505065e0cb81c88a73149c29c416f8a5a05ba29dc5270a7511d6263851f08e94c76099817a8f0314ac3c051798a6645e290cc52f24314c2e26a930aa2a314d48a851e5834647928b6c53322d90d4e01c8352a253067c8945139834244e288fc19f223d16d60d085b4a1df0684877429f83460a7a436c2c110d94c6e2d890e6a1cb068487250c98346432233dc1a10cf507160ce81c4838706740e1435f868a0d7a1b2c34506c942f60d090bc8217118408541bf833a06fa0e0c19d038106f60ce81bc83a7067c0e9421b8342086a2a5c52f0a95152629785488a8f14bc2a345458a5e15120e7c19f039d07360cf81cc8397067c0e5447d88b611f223bc45b08ed11ee22d847a877b0d241de4361868a0d821b1c34506c51036298840c8a9b14bc2a64379868e0de2111c1a1044508760d0821c843f068410f440f8a62103a205c531081510462988410882714c420947918a661e423c4c5330f111e36299878c8543068c150429d83460a7214cc1a305310a6e0d1829aa15f068c857417f8a6a05fa0bcc53502f105ee29a817a82fb14d40be478b8a661e2a3c7c5330f1d45763a2915c8d831c4c36051458342451287fc1a121fd10fe266843ea52f04c40a452258e5a1cac94b870d24494c66213861d21354c5e1b78437074d4c5630e9313875a0f32988c4d3261f17a43945245a48a1c828bcc71522f14c3637986e323914c263159242a60b14c41b784b4a6031ff43e752ff8296053c08e924aa38314d48e0517d8a2e45f28ccc6d723314bee0c7852f09a6112c2a652f590be22be45888af25e7145c8e6512780fe051a29ec5170a4e4b8429e4819a24e2062970c85f0f8722c43e192d98a2e478a8c6c6d723194b4645b883790ce20da8ccc4550a2e466294ec84d116d489e2979226a30314bc8c04823904620ca920c5910be946663ab811523314876387872d0e621b848ba521ba3220e1206ac0d501b2009a8efc3a3074216342d585f2a31b145c95e518188a215326d3c5270a792ffe3668bf98e7a45da573c1850295219638387370a2e1b3c390889f0f9b22c445787568def227c38e4479883a4b1a195c47906562f2c5ab86f7093e12dc26b84d109aa17e44328bfd17f60b742e18291066a201c40588bd11461f344508723092a466c792818115cd21963a2853316ae149c2858bf9052214f44328867101e223c198833506060b743c88be516b2195c214869a97f34a746004bdf833a460237bc4790dee1c3c5e58b5717be2fe4148901697f30cac5eb46f797960cac23c86f70a664c245ea493d8b864b3237bcb570a4e142c49e82dd05ae30045e382910dee2fbe4328867101e2f9e1828330927b142c2938285127a300419a88071012203c45e88b110ce1f343e1886523c614e429e810d17ca1214985919b15d524f6293929f246924e608691f888f32f2c5ab84791272135c26884d517cd24e623c8bd5031e4bda45dc10d029520462e3872288f30cac5e58b5708f2135c26588bb180a0b7449c447997960cac5ab893d05ae204423c8bdd1177149c3a083092436120c25c877d17ea22ec14891de9023149c5e28bc905221d04184921b0662120c408877d1026231a5f4c4b924352eee3a487470ae924fe21883e4927b142c5e5853706562d5c49c92f317d2300c14883351012203c45888670f8621948f190b5021a2fe249cc527246a2194433880f17d20cd41488c0286570cac26b8938904b) (q (ReplayFast.packedGroup 6 0x36e1bb80db081953962b586fea97b0204a5e5301a6020ba2a71c15b026e05ea443c6d7110d53864308da6a87b50f41a754df889e03fa085c15b021553761d683faa9b70944a6cc2590122088a8d5c4bd235548ae21283ad06d648aaa67c51b299d535e21d854aa9ab1c1c53853a98cc235222a4d3a90a92127c2509204a75313cc278831927520c643c554d3899a11342a654d190661c8aa67c4470a95533630e873d0eb1532e1a68f36a8c3034ca30817487a714341a683d2a9931b3c5fc52878a124a1aa63c851116d531628786cd232b465423554c38fb61ecaa60c6230eb152fe12790ef04b152f62f6844f07454a1e3679286a97718fc12c54b5a96a52f4a5d8fc2a97b089c1198e46a97708b472954b59ebe52d47ab54b9844e08d47ef54b7845e404aa5ac2291c6952ce2b286fea963012ca57c59b038952b62e092a6978b084c5e254ab8c7e0942a54c4db1b4d0e6e8db853a87230e6c1c884b4a94f16ac2d484b4a94b141423554a3a49a11aaa50d075207a0ab47c3549fa8f214eaa4ec59704960712a4dc5350a660c92234c34d08d1526694e915aa48b1b3c39b92450ef9525e8f3853aa92b459429d54938e0e32aaa48c00d043d523e459875aa91b0d34a15548b8872152aa44cc150d9a305aa43c3811e6d4a1e9439270a90b055c28b8164a9070dbc21a83a6911b130444654078a16501aa32c50b28ca21aaa40c78b0f1a1c4c98491c90dea1dba3f8c7f1110a189aa3fc15702c951f6383947b8e6e0c5497991870ef951e697e885ca8ef174439554758f92200286dd0db2541465e8b79196a8e7148c31e83e4a8e3144497890b4a8df4f041fe546d90ba46d493f546b89a617a41cf54698b5a074a970d2e12169519e28890b528cb217c8b79406a6b346743e7482d89764d623cbc7971059518e39b9198a8c34e741fe545f8086448aa2ec3490a01516e3669176a8b3141429d54578cda102aa2ac6d72399514e2d39200a8a3169c2c68574a89f48043c4544d82b20c440b8544b82b20c54a24c7412385511e02381c48bcf176c2f38574a88b441c1a754438bde1cc2969c73725a5510630e8a3ca87f07b4804543d903e1f7aa1dc6710cde15d2a1cd1f923d21db409194378b2a0d8aa1ac115243550ce2e084c30e0e14ac1d6836b0cba0fdc41e883f092e230c270877aa86305540b7542f86f212d2a16c34d211d4d5e456875287a7119c9ab83d2a8571434420935708cd50a6926871ca84f201441854118e7a20129c8c83d11824e4224bc825092e0e2c09594109da71b5c08a8ed2a77b4ef40b6542582da1f44330883f07f9508e2c690b90aca1beaa10c59906bd507e40188b8a2fb12f4366917ca61b1d1429084cb23f24c349fc8788a83b0ed41f6541ba80e434e8698da6a833479c6d346b78d6e1beaa0bc5210dd24fd2390c8330e41505603e814ca82712bc1d3541180c6053aa07c36f081550368e088bc8c6318c45dd876ca69345bc8ce9348a817147c8fd84770d860d2c994540989c60f42a03c15502c5501645b9403a3ce14faa00c071026a4f229ffc66d0f114c2631b9308a7fb0eb440253fb8c7a112435853f98966052a9fbc5eb25bd4fd626b9224a7e701249f8c59906c94fbe1b59322a7db135c2f58730a6a7141425c8423069a4d4a9f5c0db004d4fa61b2859507d54f9e02d81d2a74b4e943ba53e5a79212cc39844098aae10229f1c60110094f863878730a7bf471429d53dd80fa051a9edc74527b31c3c3c453d7821a4f560318146a7a7043496c53d182664f3e03e814e8f431274258814c80131e8400453cd8bca15d29e5c12b02d94f2626b814c8e070dac38153c78b3a448a9e2c08321bd4f0e259814ea78320fc43153bf8266053a9dec49307f14eee20c9322a7731814327518b898a462a9dbc4cd089615329dac34b0d8647a29d9c51b21d14ec62d38676a3270d34286919308d14ebe0248362a75b4a743a953ab87ee48f43bd53a9896605ea9d3c5eb0e554e9627d83eca74702841f653a18e6e4e5e3839396a73f118c1a69371211d4e7641f87d0a7372eec28052af8d864aba9ccc4950e414e5e32e877aa72b14742a251aba5421b4c8d553938c620ecc1f24169814205a29c8c3f709c61dea9c7c4e70ef922be45788bea71b17fc2bc85cb0c4e215c43a538b8e6e4e26383877aa70f163485c85650df146468c88466a70b025c87e47a58f4a22da9c1c4650e394e063a0937f8e0e1df29bec6630f0124e63618938880f183c20383bca6f70dbc2065379869a4d9a9bbc3b507cd4dd63839230a6e70dac1fc537180860d829b7c4910e394db62c9864c811b0234063536b899e15129b4d0fb10ba369a9b3c5050d9a42d49b2d0db08cd4d8e2858da702aa4d8642e90fb02d94d7e8ab816ca6bb46dc6d3535ba47a0fda9acc34d08d20f349abc83510954d0628286d326814d561fe923d0efd4d4e23485cf10be14ea90dc50d069a486c234535190a223129a7c3f70d2a223e3d2888e90470e1441183cca69b1c1c9a5c7370ef94d269518756a187198486153478b320d8a381c66107f91bf6381855d0df94d16267854ca23b42b488e8292a6870eb41fc53418a76436c235410b826e042a99fc5b103a54cf63a2878ca6771e7442953398cbe1e0299bc4cd0a894cd604880c6a6534ca438e533387ea2012998c519098a) (ReplayFast.packedGroup 6 0x57ec30e8623128157ee4e7861f126d57e645f919d0ea557de45f919d22b557d61818338abe7131428c91e8abb70d242b683470ace10ecaed55f1868a0d2428d844707c957be1a283470ace157c266844d2bdb0e7c1d080810be557ae36690a6abd30bc419e55e78e1e55baaf2c4432b95578e1a285710abe132c23b91e9024a1beaaf0d29d0ea9577e3a78500a75b1b349d655dd827a12d2849d09320421a1484a55db8cea102a766cead1d9a0a9475955c98cea104aa9cd53913d5216622795ca83eb07d4ae488591ea207b46f755d9868a0d1c26a83a4a9cf539c86e55d7aa124f62aeac1592ba70c54ae8c77d2b9f12540b755cd85ea0cf2a39c44928e5272620a946b28e626de4e48419084626da4e4c9c9083a26d2a39c345069251caae5c345068e397e03f84d50741394621e95ca9c8b394472f822b1c89572e1a4834728ad57260fa8dfd1ec6076c7d1546b868a0d1ca3555c78a0a4b5ca2c55c5899211daae1c6eb241557064eb89c7069a279a1dcc0d707721032adfd5630c96181c3c453ad8a1e4eb423555bd8a3211da173c47306c90b9617384e705c94f362ec93cc8c1b169c30685748eab1d5426d875ca6fb13448b64da98a7e47140b84da18faa231c9be4d999b5236646d04367809216541b355bb8016003406f55b38436087400695b2ab730a045ab5597864e14cc29a83212b2d56de0d0821f0ada009a6ccc2271b3156d600880c6aa6f011ca9b55b38ab60702ad8c091043556be2c88047038156b62d681cc836300cc0d855ab85921cb26d2c591040a367e02081c09b3b080cad04d978f5a1f726cac5630c9d06c6a6181b09b27364c6d28d9503b236726c9cd971b2607ac6cf4d9783be075c6cb55a98b62073202dc05b0395569e2ff8626ab4b01640e755a380b2072aad0c0592b3f16b40e7559d81a62e7aabcd57916f5566e1fb877eab3312fc65e5597860a371aa61d4c3015956563da80acab271cdc8e155918a0a512aac7d0b510ba43ecac6c0d302e1562e18387410a12470a972c5170e7a4b92ac4c05300c9561e050821104a556161828b2586220c4c592558380b256062d881ce832f01540cb557f8706172aabec6892af716842e55579862a2b3a31ac6350ae955de29885330c2255da0b0c1550a160582a2cc4b928b155de2d8867caaeb16c488f5573806606a2ab8c09700b6037aab7c4d70e6155b601a834f220e02baab5c02d215955a62c195672202189aa76c5a10afa53b4ab352038c0a16c43509202aacf00cc85655658b620d140d090fd1776003404d809d1ed614022a9c54f0aa6189a90cc81f0f5d40de2688f6d831e4862765c6630efd3b161b5841d07f13ac6259933f0f1134be7588ecb1ee60aac81b4d0f9a1e340c20e8d2e9d633ac476282b11ed93ac615282a71d6133fe2138cfe9a03106c20f8d0099ff10842148cfe9a1f10642118d0eaac718143254eab9d563bb41588f26aac3132429086e923d1557e335837508154e6e291939aaabb0e642c7804306c90f4e25d83d2aab7162c2c98728aab312fc20e853aaaaf041404a8026aa0712fca815555897e1502aa9c43d0d55554624084930a7647140b743f79186231441f91e707ee120429d554f899601dc0918148a37b142c8de8da6aa9b12fc214949eaa97394c7af823920255366a6c821caa93179439755478e5e0534aa2c0430b1e0e641b155438c16165c11f864eaa8308f402380c6aa7f23ac2e088da9fbb08fca904f819116218a7b5c5210a46448a6f5c5950b321dba6f0ca8d0b8628a26efca2f0b8228a25aecb630b822d720fac1f503de078c0fd8dde83eb37840fa81dd1bd5300660090169bc33dac6f04c019f0e08cc7354be39fba3e04113901096b32d5c5f18b59180154f616a8107054154bea9e952f1c8e08bc71a552f846254baa9ece671f0608b47ef553b8042004c063553993de17044dd55378b2e07024ecc9d92a6e26f421389b4aa6f10a421189ce93b327ac4dd841f13b154d60c1817aaa67064497b55318b3606fa3fbc6d30fed54be11c8f5684431844110552da7be05b27fecffd20120aa415382a5206a3b04a588f68a1ef148437990f723d154ae0ab88a8aa53063419d47f7a542045442787f705713b1e1098ec6aa4f3da471c82371f2554961098f0ea92b0a9477650bda1fe184485e8500a07352543914f6f8c2208727b5c1e91e953b1e13f8f549d8700740944ead9d863b1c7b782b51d593b1e15982b11d8d3b0e81c8ec3056e3daa820d03b208a1c6c8205523897a49e2a90c597037d547e0228128aa3b14540558166a7cf16c49f3551ba98642b2a8cc4c11b4d545e1098fe48c6f148431b86f30ed954561fd84d989b214eaa89c78d0f1e1c5490054838bda520aa88c5070a75543e18c80d4aa1b141c213853aaa17012c0278476aa13159c2b68676aa0f156c33b55058cda10f43574c3b8a12141c61d55038a1214eaa80c4e307ed53fe22785ed074d53f65dd86b6a9f716cc0e954f98e8a140209cc4b1027210341dc8026a29f131c8a754f7898e0e9aa7ac21f0c22182c35654f38ac617c29adc045009211da871c66306d60eb49ad878281ab538c06a94e302fe05f409c90e2a9e3490c3c7549d808e52727f1c2131fc553be2ae829aa9db172c42a87dea9d71d04a4f54e9812e19eaa73c4a109620e921bbc4430745)))) (q (q (ReplayFast.packedGroup 6 0xb640ac8307113a12148b1489d860e056416c90b722c65be440548538e0e056418a8741113a4dfc45f88c10ffa20cc38e82a905d1209e16c92628e430dac90d465ba2c205c20e4c7072c2a072446084850e411966310908e8b7f119c42585cf104e227c99444598b861c7a22bc307239a4a1419740cd883618741d685130a5a056439e91cd26ae22b445b88b308fe121c244845708b220e4b6b883710661c741fc865b0cb20f341e885bf019a034442980350f395be64199398acab0c1cb2a56f786d6208ab6ec6cd2bf120a61b583ad084a22b445b8839106e20a41fc83d1258e0324050806301e95b262ac8676a27b131489e4753ad921d4c62b5659899a0dbc21983a086e70d1c1b94c4b8d9e312ab28cbbb2db9522e3839650a76b1ec43d447259066209439293b507091516b2c889e8a8719b421c948b0a861512b7ad1c90f115bce1d69356ade3162c2f856ef875a58cab3ac5132ce95bb61878caaadd70a141448ba8add306cca5d56e78d9a1d5ab72c41b26455b8e18b934ca83f1cf4289941ea19710dc86556e18b82109434d56df8836034cb2b539d8836034c0ba939d2cad5b763b987710dc61912b6dc081074d5b6641f884aadaf0eb441c8805090e4c8ab6ac66d2d055b4e2b096d18ae61beab67c0ff080603d2b66c55b0c76088c12956cb808e5a12b64c7530da63572b4bc5592d2d577e2b8856d0692577ab63c5610ad217c2b62c55f0ace17c2b61c2072252083ab60cc5f18971b3462555c98ace0d1c2b683492b915afe2b085690be55af609a81d2ad7705ac19256b98ac215a40cf819d0be20822a6fc07f29bd5ade2e18f42a78f013c9e356b586c20d7c88680430b1e083ab59c5c7113b1c1c3a0831511395ac602581c285df188434e41998332066c17756af80965a22b56c1b305a954f6a9e82cead5717e479256a9854215741b156a78396073402f85b2ad4b131489e93472b79027604e8222ad4706740d0824ead430c5465550b9841e081c2d690b8ad3f170c5c7569d897a499a9d6c73d275918262ca86090c955a6e2cb81c2ad3319447a256978ac6192ab4ac60b0445300e3118c02abf31cdcafc5665841259941075693851a40a2b40d6912d014d5e39e941126ad57e6afc934c8937126c28056918aba15ac32554118a5a5042b47c4bd09863452b46c41501f95a2e20c9510ad13165c0e253eb81ae4faab43c6230ea95a162cd81c2a48b1c1c9225683887a103ab40c5930df159fe3a28772acfb09fc7e7567b8982141c3699364accf599c45656798d9a1b3c607541facea084ca0f56778626527ab3ac73d298159ce3178574a83f507c1755671862a4e02b37c41919b559b63838cb0acd725ec4bf8026acd30dbc1dc43c1a33a173c28984bd0d9a119c1e09632a6cb108c1a693650a75599e8da934c8ea71b343678c4687830f043a9566580b2074ab31c423293d53962ad94e4acc3084c17554eb862a53aa93ad2750e3d597e14483050cc20cb434d888b101959762e08496acb70cbc8b1880909ce59668ce926eacaf1984a6e56558a265334876d28506610cce1878333090a43b2b29d39d07f15946187916309ce049ab27c7592813136ca0443338e0e0c3c1999261100e139c97e564d8d9e592e30e8754ac9343ec8da817109ce4dfab23c159060e583ab22c5d50bc24802b21d6430d9e1b34610564398521b4c6745641843e156c0e2563b868e117425a4de1ac7610645434ddf9bc2171c6ef563f8a0e14e2b1ec0b9017e009a94bc4cb023a4a5ab1dc41708462a92b1cc55b0ac617da9fcc49f27f1580e1a685c721194a6e24e929aabb301fcb0195d8ac6f0c1cb0e5635874e0e842c79122ac671154286882aa643238c4728026a32323544698026914b1974452869b09024c8444448a58e0e2292036d191070901ae09293dc800301ac000806c8e3f1c7c2418724ac6346d4b0a562f8cba1e0491e94dca8230564a0853ad897a4eb2b16c2d5059a1ae4150562b91f623f40135629826a01cc0a456278e0e0c3c8c4537b886e4dea9a7c61d0b8210941d6836b269d2ba630e862315d1589628986cd069a473494e8466ac4747e4ade86c306961c948758384ac4310ec2a3849d09421034b0fc4fd02f111a62868468ac3b0c245895569847255a2b0dc51329994de625f9378a68313049a051938976464a90dc4bb2435343e67f8d0e9a03108468054b7844e52da9b3c4b926cd0ebe1a183aea30705548c156018a665802b0cc2f312b10b9e2cc82e6aa6b04cca9a4eb180be3ac2aa0c0912a81585e04b821a90f7133c95d41ad8a6621ea0cac1950359211e2958846ab7b1314ade553389a254ca2a4c18b0a9152c616594b0a6d714749b556158e820c249bf5613852a0bb410882550576094ab08c4bd2c0d519e08a9466abab0ba440087fd0fa622fcaea560fa3c205c2b06c5390852218c445869cac1706448c556098e2a1c4c90091c90f19101e2808099080d433e1d690cea1ab0eb428990d4ac0f46342739198ac0b0604099814f2382492a762c3ad1d89580622e834709ae1c3c25a55fb886e572aaf6c345068e159c2af84c72bd92566375876e928b57ec4a289d50c4227f24a8d60112a21b344ac56038ace157c2fb88590be5580636986cf13c557fe03e85f4a32b1b5c8ca55fda53a11aaa4bd497116d531625c94c4abf7) (ReplayFast.packedGroup 6 0x209441984c30e3a1244b7c4377a29e048c092847506ee1adc2c696d08d6f132c28f845b229e0d5403f86b7023a0e84254837321660ed4bae50c386d60e141a590c2abc30c5c0b853ad90be3cf68b794069177033463180cd11765df436693ad1e7a5c5c63553ad80fe31ac30e93ad028d3cf6bbe84bd0d9a22ec289977b019a330430e8f3d27ba0434af09266ad0306ccba84f3d99821b3438c85f916fa170c7a096811e795df6bbd80cd18cd58d6b1a92509177257c45d438786d6105c1c3577ba31622eab7bc3ad2ded5de60868146aeef13042848c670d9a4d9463057698b2a164c8f451eb82aa0334260972310ba217c43090fb22de20ccbb484cb00fa4f740a7810d025605848f5816caeeb0434a0357698a2e0554bba807f24a24f2cbb45775980e1b3c5b5973518c122eebb880cd18d2033445d8c62aee7217c8b7885d21f6145c0aa807f2ed205249e5c0c927955dc60668a5eae430dac0699720aedf0c449ce5425883e0dac0699424aedb145cbb656db895e127c2f696daaedb188cba492730eb14af621892bcaed7106406994dcaed3113c8f780f691771304b918d8f10be45bc0aa852d0e7a22eca4257678e3217e47a197658b82171c5c2576385b62dca68bc5630c99342e6858429083a3512685cd170842342ab1ac4b12c695d8603e80fe9d8b03fc07a843d01923b1466b573585b65cd28c2d34d230a5ce28cac50f23295d7e30c8e45046208dc7e0575d88860d541f3575b916e479c29c57598d9a5c5ababc44f07415d5622480feaea7103c64b574586624b240b25221a442478a55acab515220d3454f4445a9524dfa066d745019a04442688445060e05641988807101243ec8b7919b0256052c537810d024a058c2888ca0ae970b745bc4445ae8a134406681111e4e0b745bc974d088a5d2a9f4d3e907cd5d4603e814f2e9f083c103813528d1111622293b72316322c63e8ca106c2532aba6c07b0242051aba5c289195d5d2628a80ab02c95d16ba280cd19515d1626080cd2e8a1cfca3282dd021a4f745bc5745819a29bab92c30726515a763ce82eb05ca57563f7917d8e860a5a3cfc0bb01ed1cfe18391bc8da301bcb1e80fa82030564aea40cd8e7e0334088974502aa0404086812522fa326a22bc44907d1040608882a3019a1cfcba2830702020b740a3807d16e504060aa873d0da25c94080851702ca00c4b4e84570fde1b343cf57458e7e0334534573f821a4f7299dc1032e8916f62de933aae5b157c013435b86b611f2b8ec44901f55a760aa873d0da25c94080851724a6115c40386c50ff60a5c17441018202040cb9f5625852a0b4a39fc4c10e7e5c8aa66c3072e59300e1d8843107d522ee42e885f233a5c72414c61d180503364af84d1019a1b3428791cd115a22dc87d884d233622ecb4e40cd819a0444414865514cd20a622690372d4a20a44b0c513190503364af80cc8da345bc40487c10ff643ec0aa86d092bf13448c040cda06e0554ba484bd0d9a4b0408680cd27ba257ca66851712c1257e28b895f16e90336ba48415097a1b340aa92c1021a145c9ee844d08765894066896196da257e16e8456819b1b342df895f12c203346395625897a31e4b128c86ae93044428b88290caa320ca668c9c9053113421d96a51906327463a8829191d5a962688519024a5a948aa8146ae8f0b7492944458a3611142a357458f3e1fba92ac50f24a95c863309720a6b347349ac8170adb3187c3aa535b869a5b649f7405186b245549ad950b00a1593e1449654a3c347840b745438a8619b421c84ef09e2102c25787888f8f1f1c3e588351172593aa66c51702aa0c1ca6688ad116e43ec3e4817102ca5d0e0649741814203ea9f7c41727dd5cfe980919aae7b0c2c06982892c1d5cee2609722ae4b0554b9257398a1e5a72b9bc6fd18963d22b9ac5c70e3d0dde1aa807f06ed5cce20f869a9a07030c1f44b9bae66340c2e38b9aae67170c2e08b8aae63030c07f572f821a5192b96c89b23455cae3638170ae531cf48768756917704ac45d5727889a195235bc4fb09e211d41aa86b70b260f92b92c51702c55c8e2848da6ae431a6c44783fca4c30c2c1449260ae3f0c2cb2dc6cf05b20cbc40588332732596c26e9162a73312149cc473f90ba21a487d87fb247e1cfab8ec513100a0f0c3ac54d1892a534289fc477227e47e2b8dc80906160cc2b8cc30b02e14c7e289931ea91749cc0b24725889e1ac2262c4c30a321314392948aac470c2c8dd548bac461f14934473f82b21b46183873d02e20cc4363c25f05d50726086814882230c9c17d8f2e814b14540aa82d90e0e0c3c0e4948b216e049c36386d1025a04bc403880910161cfc8da916f10661e040b181650e46168408880a4ae2f10942df40a5814a4ceab8ac4bd0da60554454571385b2303ab88c307216d4d0e20c9342ae1f0b6c22c570d85ba2dc2414c61d0986170441448a5875a0a44452482990525332b4fc5c12d3d5c2660d82db16f95b66b6c9708ae170d34b8453ad821a4eb22dfc50d069a17042df5709897a143423357078366083ab82c49302dd520e0419482ae070b745b95701a10a5bfe2ca835e8b7f130c2df56fd8e8a5bee18d878aadf34f541c4535786de10dcb1a5329863e3cca942c5132399458637a86e50ae9227e261850d069a119c38d8384913b)) (q (ReplayFast.packedGroup 6 0x2e8c3e2837726fa2e84185889c97430b649ee972f182122765d187c502aa0ccc26183771726458c19785b90256202440793fb22de479c4359399190a132c28a92768f8b22741998ba106ee4df45d1887f27ba043496a81550986519464d851102c61f043e2916f21f621244048469190a4df403e831102e2377c064955517a92e861bb937d10fe4f74086807d17460ccca328ca517423cba5d1c37706662e8c94c8a6b2b3a58c428e903709a2151c20a843b14e2298ca198a64ac634a64534559da6fa29a294cc377066621fc79382d92532130c5d38869247e217487d93dd021a01f41838a4b25aa05646ef8a6702e228e49a980c914c6555606180f4a77758f407a5299974629aa173c04d05cd377e1478330976b08e478e48a5885222925d4c89b06612e9e214854097473c9c16c8a4b06ee4b54199887f1e4e0b645d1924f14e2299cac88a6897474f7403e8f2f14962e866ee874506f64b54ba682c50592083c10392991d620d840a78f37093e0dfc3c486a31e752e7e2ce8364973b58c442e4b5d85022922452c85d2aa922760b5972490ff0ccc43f8ddf114a0ddc44e8b9d173e2e8416c837b0b822d745da8ba925aa5854941851d206e13442a38ba3117e23042498b9b082a173c412889e97430dec38c92aa973f0dec38c85f926fa2ea42e096eb1e352e765ce937d060e05542618b930b82498c5da4b9d82aa130c5d485c117330c1c5c9489d90fe377c452833306ee227416c8b7516b60c1c2e092d52e1a21ac43088330986055442e90fb02de125438e81710192124c412885f22de142ca32970508ca10541c2489d9bbe22741994b6188ee4d1c8fc487f86ee493c6ef8155114a0ccc5ce8ba705b22d8496a8ba10a222e7c5d787072c2a4a0c43f88bf1182124c064916f0b9e2094b8284150892227c5cc4b9fa49e1d144558f2f173e0bdc069832b0502591a5d3c30702aa498c1978baf100e1d1487d88ab2b3a05c25cecddf02aa229419983770a1621ac42e885f10c243ec8b785cf104a227416c93bb060e4b9c8cd817116d2124c06492d52e0a2e9c22494d117395c16ba08164a9a3108c44f53bb86ee377c435885f22de142c0b596fd23c604349fc4ddf914a2892601c36b2aaa217441c93ba97272e4c1974b97a832203a5c9d16329a2202a5c6c523018619246014b8b809606f2452c2dd1e4d2276261873e86670ddc44e84d126fa14742fd833300fa053c095928318fd0cce44e83770a3a13442a3843b082a17ec927937d206e22940aa8b8b05ba40dc9be924f0a3a17ec2688547082a10ec4528155171614742fd924f26fa0cca5c5cb97171a2e2c5c98707061e19743c088c3118a20fc3e9970526450cce63f833318f122965498a29151a377c5428a8705ba2292b88c0f501fe10dc06f539999365c54608444589821112028c4d5024601428acd26923f11116403880f236a479c2224b9181ea03fc064841507f122765c8889d02b201fc1bb8a6927323454928814725aa04ac0868c9b233614448ac5399860e056426a9163065e04ac404880b029245bc419810d23c64e6428885150d86326c23a8c84adf320248b792a2913b2e4403f837702b20c1cb9f96f9113a5c448dd86c30da6226c533850708ea298ab7cc4c12df2142c52556f9860e05646d3885d10be43ec8b7817114960324b7c573fa5aa4944095919b21f6217443590b514cd563e44d832ea38b47144354d1585b23042199c2910b860cca5c8cb911a2a0b646044d1598ee130439f8a6097230ddc96a8f2705ba2e44ac7973e97230c1c0ac8a8b1a2a2e44288807d27ba04348f187c122de43ec404817106620324069828901fa343421e8d1eab1f0c1c0ac82dd2b1e2984285889b28ca0cc408693dd05122e4aac7c3770e8a0c1c0ac92d51156563c285889b28ca0cc4797810d05ee5dc69ee82810655563e544958f150d5d767c0869aae7f5d749738b972e7e5192baeca932b222a22927c51d249d5cc617b8f2eadf3142c8f656d188865cc2b5bd0fb2335584e3a29298a7a710ec1dc4377819a0ddc6375267821a02840b051eb89e21e2a45dc49523a10dde06688bb206e31a445d91eb2ee205541bb84bd0d9a143c06690b526ce217c1a5916f0b9e46748f79267021a4f743aa861907d2110cb5b51ebaee222ec81b8377019a31a422481550d9a143c8f590b48f9b1cf428787cca3d74d9c42f834b22de46748f783e90c321d521bbc8bb019a40dc1bb8ce314f2130428481552e46217442f90fb22de47bc8f59613197a5d9c9e993dcac27110c03f942381ee03240b6812b24a147ae1bb80cd117640dc6718a7909825c8c42f916f23d632f443088332846590c6109735280e5cfc5c0542386ee033445d903719c629e4260972302aa47ac65e903719c61304b91885f233a45bc42e87fb14f24b6408693dd17f22e0436185c7089229e481b8ce30a1247bc39e92d90eb2043430c814707d201dc1b2955d0b3a3cac169961305f947ae42f916f09aa5dd4bb943779176033438c91eb06ee3184b6880cd0e325be47a494231e86170463556f98d9e301ab68c0cd00d65d9ab5bd7670e3217e466096b716f90dde2218376a3d722ec81b80cd18d25b448f59770ada3033445d90370e3211241bb8c610a3e132c035812523f211dc1a58c690d86130c066972310c21adc2e38b6a8d6f) (q (ReplayFast.packedGroup 6 0xddc291835709862df4869807d1332132c03b814b23f611dc09886c32d0a0a7c1a2834b129a5d9435b8a5e929b11248a583b1076a25324ccc999021a04f491d499980ee01f406181bd01c203bc05d84cb029647ec23b84b102620a7c1a283d7081a2536925894d13321074697523b814202ec45d88d911ae22f28a5c52324751ade35b850b29c143ae261871f21d60e225ccd0d300fa0d5c26180a122962e628efd1df14f949a628593ad0a75477e6128ec519c9131621484c4a1b729e4369945922ca5cd25ccc37705de2df41ab84c3014a030c5cc8a4d144e436c5414b7d85de40dc0528c6921a601f4031837705de0d5c261837b014a1c645be96090bf25d942858da710c2209463584291e724b1c2188c6496fb01dc96a837b089218f48ef83e906ca297c37a961316f9477e26180a114be452e0aa850b25ae369a869c2ef206e02946348357098658240aa850b1b4e217c8b79269028d336e1bd8f3927d210a420e83b119b5430e2068cd8913b107c44e4cd7898632f2665c5c12c192dfe261852319ca335c2e090c28f8b1f1445f48bb8a16434c0b0479fa85211aa1abc35705de332c2218b7f22950d5e1779037014a31a4b048155199601fc177844311761c64260850b1b4e217442f90fb22de0d5c08681610142508a1abc07f09aa32e422195e527ba58a40a4929b02560e9c1d0816d2d7e0d5c064879f004d32ee2108cba91772dfc1778449199622ec8a5c4d500fe051c92884b102620e841ab81289177332c03f837705de40dc0529609229622ec634514bac2646c4164814697330be48d84b7f85de02941bb871909962dfc665807f2bca110c23a835523be256c5cc4b7f89960bbc2248b7f199702946304b7f80fe0d548a5925085df02941bb852d05de4a9c5bf84c3261a3334665851d09a24df4927854708aa3354667841508761c1c664836b0cba59749c8530da78613445bf837726fa14742a384150876029498693d518e14c369e18377014a493c635526d8da65c5a5bfc0a506ee2dfc28e926ca54f029463192a706ee029498693c30caa10ec32a841526fa132c6388c6b27ab50cc63253c385de0294634530d85de0ddc052924f18d14a9e1bb80a50a422dfc936c5fb18c1474614392a6a1b70b6cb5942ef814a318c8e882ef0a6e2dfc052967b18cd3b1686d90b485df029463180a505de297c45dc0a516f90bbe26085070a6e2dfc211853b23a20294430883310be45bc42e90fb14be05541778c6b0b8222ecace42ef86ee029429b82ef16fe130428384230a76297c2908ec500fa217c8b7885d10723cec21e8c6512ba256c1b583ad261a499c5c851d1814a14dc1778c069d8b2184419885f22de132c6038ec50d8647e4086940714bd3b16b9a8b6a96ff029463482ef014a2dfc03e807f2e123c9a5bfcb7f014a13040a3810d1d893cd626085050da6528cb874ec594ea32f6285941a96ff051c086850709820294a0d8a5e9043109cb37438da78214ea199c6c123910bbe0528c6906660bbc052838d104201f45d0482185de0ddc96a80a5104232f40a3438d814a0e3466a92e714e90e361bb92d506f63b1403b836100fa018c26180a50846141c29d8861104a0e341a691d0871b130c1c683871e6a171c21e8b7ea3a3130c675870729d53b161bb92d5014a3b1466a814725ce32f2762c4c30a0e108c29d885f22de217441c837725aa0294762977926a53b160a3810d197a05840508ec4866702941998c68997f127c9e143338666142c17784c31b4e2184412837725aa02946338c6326a60d34211810d27ba2dac2e393d50719208628584c31b4e217c8b79775028d0cce1778377014a4b5465e814700c64fe49ee84c306f60ccc53e887f0b8229d4a888861104a0e341a68a7886671d1426193930f12195c53b841d06d60ccc1c585c7144d0cce20e8821104a20e443093ef066532f60868a7526a629e2177c0a52c120bbc6348b7da5ce31c2177d60905de02945be8c68997304c408d814896fb055428584c11b4e217487d925102564742177c0a5197e32e41bb960902aa4b5465e90b510ba43ecb188cc110be45bc38c926d16fa170c177526daeea4f72177ccc1084e32f485a886311162df41778bcb05ee49b2b18d39319760c44ac656238cba29dab04c0a514bd5676391871d2aab0ad40b151b18e8a46c2981c7452c264c0c3c453cb81422e429ccc2f72d594e4e3a288aaa3db42cc0634ba38e8a18dc5c94ba186f65d9a5ccc5230886020423a83550dc60e8c2ed93930bcd11f68fc847d098e44325c9d6090f152276141972090ff10a42138cb88f8b1ff417544c5883a336a105d6c704150ccea2c8cca85df0a3417741c99dda075c77c40a5866602942e087c51746055443f84c306ee22740e4851d206e13442a38415087613141878b9305b2302ca198c0c898b055460c8c8d19320b64b8a851506d61314651489d97460ccc05285c10f8a21fc0aa84c306ee4df45d08b98814b1f145d1887f0666130c1bb889d039240dc9278c871962304c4bc897d0149072603e8155174247b48b1832f0256125440791e710d64e6465584cb03924a628f6c155061e5bb460c850b10d65194b8a885d10be043465190fb22de132c0a493cb23d94a6609396f9065d49de0838ddf809604a244ecba30f8a0ddc9be889d194a588c609489d90fe) (ReplayFast.packedGroup 6 0x1e940fa94df25660284064888d21ba051cb5f812b021a23dc9af88d291ef004400f80192c5522360c687a52e4e25ca0fac07f0f4a23840c69727111a07d2470c19d033e081a0fac19d033e15a42b0891f0be607d2446c07f2d7e1e940c6807f033a067c2b4856109aa43740a38207096204342f983a703ea105447b892324d223323d2c18d2e4e01fcb6887a50036159c010856d2b962164afd841521ba051cb5f8cbf02560434ae695e309e225dc47e97732e2219dc0508791060623849af815501a6223464a48e182b223826cbcd970329238646588df11d64e7447047a5831a01fc94b87a52c7a04d49284d398a2a145c69c5039898240e29afc15526be0582a96c1550982142ca9647a5ae0a01fc0c680ff086e113420a80f50192537cb6890dd028e5afc09581252c9a1e92934c4c124d15936b268c9714de322c65781552edd5936188964ca6c713049b1564daef2145cbbd47a58f4a2c3aa8ad19d2c350e361c695148f4b2c145838aed161a2c44a8a87a52c995deebbc81551b523244642939d19495de65328a6314d605649ce4da982aa36a2bb9c32506755c160c695cca24f063489345fb831217eab6dd6db2e0956e614295b8822f046408b851108cd15563f087e9032e155414b52198af60e040009219069d459626085c10a72459438e5767916e479ca2c5205830604cc3879204aecb135c02bc14f0296015c01f9556ae5b0674b9681c2ae830104b9fc59103855cd69ee807d224a081ab97c46108b604a2aa6c7070e820c4caa657258d720a6a93dc133238205e407e815b249518de290863724f61db2b58c2cb2d61552e029802900cd38d6aa58e34ae431214249838aa513132c9444b9d973a5c8297ec737061e05548f08331092a4bf2b90c4c10a814bd697a90b4a5af1c44386857522e24b5a828c66d27b53e36813905103d63e32b8cc015039d1bee38095c50df55c5e15d823b2cde0a7400e9640ae1f08ec10d570983de559a7bac08701613d767ae8f7503c63d32b82cee51dce07e47744eaf9d5e0abc7bc554bae0a552c1198e66ae0b08e411a8e529c6b3e0c71a954aadb75b6c0f781eb1e495b6e78d81f31e255b362d9942ead8f184c10e56bf8266060c86e495985ee2562b56c5290a0e4ff2b55c5210e8a1db276fcedf20b20ac47cb568f861a4ce2a52c30523790fce24383f3105548f606e94a5031213bc279840d09cb12c40bc417382e605c4249849509ca139c1ff923d0f0559be007800d0476087c2b5829cacd30e041a7565d82aa4782b2bc4512689431e863815b2c09591e38793ecac6312ec8cc562989064622b10c60b22714a1e2609286ac13142c6d355d382b25c62a14c30f285156768e596128bc7178c2eb9200a5c705643a092e30a8150a68da90fb28510f5e3e883d7107e12041fe55778a1214faab2c50916fd450637684c92281545620d9656a94b0624b105133897252925ccc4b91731185622796da8c131304b4743d587aa1822234c4bb08d1027630a809ca25f44bc8998222892f130c24b540b8986502aa19c41b28654e7e1bd939ea8731484a1c54e1aaee55927fec2a31ff952a60c9833ca1c7105c8714139826e04e2a1ac4bb2869528e1d98616a39f14248e79722a5ff127497f545d82b246d487d87412ba5515e1878ca2a85305c40b984e7091d18e631c86b0a847108429f52fda5fa201a3c0d0fb236a1dfc3c084e72b9d22861878807101e22848da91e72952123a9eac5c52c1938d611b8e34a7871c4439853c18dae5b622c9c5930e010d6ea57835b03894ef61a4834507d94eb639b87589977034c64944c5997613146604cbb885232ea9c8c5090a0a3582997c4c923f54c3618b8ecaa5af177439552c7a09a0e0482a52a7886e59a291dc5df24754a6e1a6932ea49b1424938523b8ba615d291cc45d28b9477e1408330a1d704fc106445985ba116286dc5c10d29434e284915aa187117c37f4f3980e6437a697c43119b70ec42074cd78e7a1424b918c21a1a21d625d0d67919421b4c60b4b998a0a119a5bfc73d16fb187c3ac499985b248e24a6c83921f6139c27193bc86bb0d7423b47f7902e21d235bc6cd0e3916661d8842d281d13663e890fb107e217426c83f887f71e243c5865706060f5c0b884dd09ca14ec9e083fa87af1f4487d883f10ba54521dac3b1085e515a1bbc5ed22050da621e945686af03c435842ef96f2170c65740a58e320ddc05282ef206e148c1ab837b16fa434c031807d0b3226844cf8c231706171c16d836907ae04f453d86b700fa22f41da914b2d550f5e81b8b8305b6171c53d83d70d6f338c36992a1249a1c7a1ebd0371706171c29184cb23f611dc361834b21d60dac66c83b122962e821b4c07d206e2e0c16d85c7133e268403180c3017603bc0708a7b1796492c0d387f719c6132c08e91fb08ee1b0c1a583d721d60da41b590c28b33253435b90d300fa01dc0318b7d06ae130c1bd837705de148c05287190b3217e4bb291df085226645cc850b1d8a14e466d885d10c2218c2188839104a222c5bf4b99a1b6289a4cccc21216a336c4308431104a4b1c60f459980fa01dc29184490c7a452c1f484fb076a445c1b285990eea5b3417c494d9732434c07786b700fa2df41ab837b014a1c642fc976523be10a479c46b786ae029435b810d19ae297a35bc0a505de))))) (q (q (q (ReplayFast.packedGroup 6 0x304c4be8979237e0cc4a188171025604bc04387930fae1e9c3fc828505022dd416f806517ae55cc03e93c503661c6436690b91bcd035e6358b0d061632742658a6b0a1605544bd873f0f9e43ec8b7885d02ca5824abb80a1097e105463c805100fe321c3d0814d01f210641d081350262324c1ac80d72cd51cfe535850b02aa226c1978c9d099625f44bc943102e204ac242812d025e5c8c0a6885f00fa45bc5ba816302ca0b5c0188087265a0462208cb0d0e7e32743878cad0e0a12cc24f881118d6494c086870f195a12bc53581552a520c0c3c3940724d21f0420a90fb02e203242088cbaa4a7127c25987050e1e32b44088c6b031a4fe2408c4c114d621ac4308869106648fc408925305b205340928c128e7f1c3c656873f17fe32ba39fcb0d2fb61c3c65684b3093e063439f8c6a902301fc03e8c7916ea0b74408473f94d621ac42f916f0982142c39f91e305ba0434a0a8b74afb71c3c6568a6b1d8a304c91b80a4afb30c7479457d7890a5c8abeac3ad28222112be9c58f0e515f462699304ab37141c20c959aa74b148c32493a4af9f134c1d356b18b365ac28f5c70f23d643a2b34c57b2cd13fa67f4826f1f6d5f36bc386a6a21f0aa488757cb8a1e1b3492457c988465162be3c08321b95f0e098811b238d464e9fc8cbf021a018c8c956d9860a477aafec4bb0a1e57f4b6c4af7af862bda2dfcb0916062c4458686cd0b7d5f161e68681070934ce36b8d329adf5f0c57d4af795ee2bf24a8c9511add5f0ebe18b530dae2d02be1c6cf0da62d0abe0c3812ad92bde3668af6af7f5efc7724f5584623d5268bc5591a2d5efe77d822d1c555ef6b218cf919ce1b5c6134d6f93c2255c36b8a008ea71d4c6b78c550dae356aa5cc133063552de18781550e6e049c7c1c49522c5111622283308b5316a4a53839706ca13242fc4f579eae52e4a5b8fc29eaf3d7c7c1822b1ead5eee36692f3253a5ce2bdcd0471f0e07647d857b7a0ea1c6c837540f8cce503abdad56f0b1a482ab5bc155231a4adc24296b70f814ade28892b6af67135c38781330a6a061492f84ed09e213cc25a93d900ba05e2bd8c1852ef5510e26b9442af5f1a8cbc3510f85be443cb1757ad8b0608e4ab357ab907246d499184910ef52fd6311861d17e92df628b8b7caf53109c29f57a78ab216b4380872ea8c30daca3052d1a5a21d6abd2d19d16fd5e8e3fd9798af434344a88579faeca05fabcec4f116c55e6e0ab9660af331cf4b3057978e7a05428d4c7372351566e33183ad2b35256631f8958a6eb13049ba4b97972e0cc2a0cc48328315e56979810d052a1b0c1695793a1f61fec363c6c72ba55e4612a82c504a55e3e974978d918e5e2e91f938eaf13133c9f05787a2ea1d2c9ec5785a33a4bcc361887aa71f0a245f3535d89824d74b0a48a1900e228444d91b509064e3a971c65f0f01200e971945d10b913a618383ad0a2a055429684e910561f54401883b2ba60bac13b93eea2ab0c3c3c091dc96c3129c24c814c818b45545b040bd817a0314013578388325444b56885c8f1f1c3c3c757818b5a447abbfc58f06c95df61e2837f069d5dee268854caef30894327481b88ca44d440d86d888571a0c1f8842aaedf089410d57578c820fa2b93c39926dd5c4611f8da4aca71a14ad3564d8d06569ab17c6b3052d06be2c382b7006e06ba6cbc02f1b2e019aafdc18929a554b63369243289d4dde0c6838d25594dbe2c785f686e7063c92f407389aa0dcc013807307414d8602683e6a6bf0324b6a5351863254a293dc0dd087a49ea91ed3511d9548ae099814f2c0a483e074912382b605e2764c61d0a2e1cdc915920f10752d8e0c8925e96bf10ec91e4ad981a60c2c0b895512ca50d5609a818101b205e2028c07f09aa147c1aa914f088601441d0811d06e602ec9bb4ad582b247823bbc41b2c5d1b6e08184650d6604643bb86da95a72b4c15882ab20752b4e76782a51d91076e0ed81ed1f4d2a5e1558f2092473e1c76a82ab20792236707838120cd211e1db84128ebb1a2434790a885332d9c5b28b6316d2211c5af41098532479408481488be704140af41f5831a01fc86e81310be604d43ae95d92c7a5afc0a381f52e220034af481288ebb063403f814721ba04c40fa84d52d022234ba8438d83ea063403f84d5071a43740a381310eba02fcb4081288ebb0e340c6807f03ea1d72446c1b502511d7686e813502625afc0a384d52d025c440068128871b17cc0fa818d00fe5b44aec888d025604cc09881352c7a537c07a80ff0192105421b87a50eba29b44918b4f166e2cec5a084b90719248e07f841501ea032447b475d8982063403f96d103ea17ccaec888d026a04c4b1e87a501fe10dc20a80f50192537c099812b0eba14ec42e885f1072173c4918a972a5a4a840c6923715d92a5e5068a6b14ca5b7c531492396124d8c53347a58a0a141c2858a968ebb130407f84150a762b4c58880ff082a130429d88611066217441c8b0d0eba170c5838b0912462c123aec4c10a76217c8ce8ad50f4a1b343ae4ad3898203d4064936314d621844198a6f10ba20e45128a6514c6299c2e18923875a1b349b78b9091ef05549b0853e911b063492847a595ba2b6430e8ad28be707d40c6807f2da215842b4801111c2448c03f84d521ba539c25897570be507d60c6807f252e) (ReplayFast.packedGroup 6 0x217c0b784851b4d19be53583c109d245fc65280cd1962142c26b80d7182619bc586830f1142519c1978c9d05ae4b0c5ba810d00fa501c0a787c1025625fe87d94308cdf29ac1e084e922fe32940668cb10a16055c18487410cde04340b1897b8f8245bc8da885f0efa120c6d344e9995a035c60983c1019a209c65840d7819a32c43a08a6b02ae25ec6528b91082a035c1e080cd196225ec6528b910876324c2268c79206e321c0c78a6b0e820c241938b0d063e3624274497b819a32c41e08a6b0a162e4420a853f10ba25ec4bf945d173a2c346358cac99771bac9044b9194d60f044548ca50a160334658897b12fe2e445868c6b26ba32b2635c4d7218d2e4653588a9194a03349738cb09153063cbbd486582aa0c3c0b287c121f646d4a188495269520ee0a393f9073a55ba32ac72b241216e48c943c1915203346588c6b10223294a998caf0e6e064453583c1235a3274af494d3182658c463c43c1995a19541e08c9c8cab20ec0508cad115231ac0fa8c79098620446529037190e29aca998caf0a2e06440668cb10caa32ec21d8c131926219436782db22b60eb41b58b75115a01f441c8b90907722a463581f5195a2044652903714d654cc65785171076033465883c1193a32ec60986cf2916456a65dc1912d490f0663588a91022329481b8c87019a32c4a998caf0e6e064441d852b14d658441e08c13117e0bc4afa937e92f3130c366948c915320446529037190e03346588c6b2a6632bc39b883b14d65db45eb4811902229ac2858c6b019a32c44bc916f031a22a4656951910ba46d465d8caf27164dd413e8e7e997725e48b788a914d6142c0c68f27195a063441d8a6b02c604349ee814716ea01fc16d8c790bf2304c2e382f31e5522a626b818d14d6142c41d88a9195e058c08693f925864bac64e8115182525f6378928892f325e4586885f0f9e29ac28580cd1962369c2428317286125e645f80cd196225ec4bf8133030605fc0bc830302b61d044bc937f195925e626b96049023204463548a9819a32c453592d925ce04348bd8b0c9077055c535481194d6142c0668811107632b4260966d0a7621748da80cd24fe32c241dc811031a03240668cb112f625fc26b883b161a04cc06e922b029e324c33c807d2b46198c7db8b75204a077c827483b94d6142c29f8a6b02aa0334658885d21f65782408c0c914d6142c0668cb1102231e425f841d192603745868155062e4da40b84811831a0324535807f24a2051cb5f812b021a2c340aa816d1e7a1f3a3fcc74124fe0fee18988bf0ffa5e6a066c0cd07f64d4463546e190d60b7494f43fb94d60fec652850b019a04cc299897b12fe06048e081570cde04340b1916f10be21ac656870f09ae053c26b807f00fa492c398872d08c21634a5385f48cdf04cc0c091c112f625fc9858c790cde01f4925841116ea056c0bc80dd050a324c20e8f188cdf06040a34411826606048e0920f24950fee53580cd030a055c9be8caf0e7a5dec20a80d7a06e321c5af8c93075a14a40c2813306e6462ca6984f3193a31e40bc963306d6032441d83f8819b29ac58680d7194a0fec6359037031e321c9be8caf0e7a033465693452316534c21d8c9d18f2324c22a84e887f7035c6528a6b161a54cc0c88caf2c16497cbbd8c9d0a36321c1fd8c13022a1154535851729a610ec63c8c932faa11a21fdc0d7194a064492f851b190e582c64e84552ef610545359533195e145c58681550a5a1cf4af494d308762f5c63c8c9301560d341d694271081035e586841101ae1fe41fd8caf05e64c940c695e917ae3dbc1098f0087f70fec9058cad0cde32b40c6912727ba051c63c8b752b4617e42e38f251dea077c78d43fb8d860fec5fc8cac87f71b0c3fc88a9102229ac0aa897b12fe5ed437086f127b250ec64e8c9319764b041fd810d083a449c63c48a9898212e465691531939204627884f90e6a13ec3a2874d195e0c4445486c310222fe425c8cad0de23272454c745195e1cd4278920b251232b4a2d8c9c902329ac0aa853312f625fc3618bf9102232b4a1884d72bce474c09594a68ff329ac0aa853312f625fc60987f90f1213c439a84fb0e8a1d2c3a68caf29920c4465695e724164f342f186c318f212fc40897b50bea50c409584f909ae529a408ca6b0a161f3c87d916f233a21740b2875b0a76028430c83c9082a0fac64347f9982629ac285815512f625fca3387f9193a32b4af3920b0b1a1b0c36f86e9062250ec6578cbb26b11fe653584c12c12217c8b7885d21f63b1464e84cb0ce3142c0aa8163021a54a41819431031a04ac0a5466f94d65cec42f916f2ee9035e5868c6b01ae0434535850b02aa0c2c3378caf02c61f048b790fb10be5f5ca18466f821a1fe426b830b14d6142c0aa897b12fe4f6c0b187c121f605c465d866f0ce245c495d47f994d6519465640d798d629ac586850b02aa25f44bc80d7195e0c2c3fc8cad10d646ec42e889b182643ec94792d528622dd464e812b278a31e40aa886b10ba43ec0b880cb286204bc096849310c2209442f85cf22de142c44d9465065e0cc40b2811329a20a043ca47f994d6135cae192c31826327425c88a90e7f1b0c95d435985d645f417240d798d62c3406b830b18d629ac85a885d21f621a491f850b02aa217c8b7816502c6043c08984b9231a)) (q (ReplayFast.packedGroup 6 0x3de63a2855499271c1c6494ecd89964c8a155cead1d9a0a9c1558f78ac830814ba05633830e48dab18c4f909ea12d2275c4eb09da529a23cc4bf08f144062ff85830c4a4404ab555f58a4247a2ac5c0ab2b8d540631d9672a8ab012c16281bca1ab0dac1a690d4a6ff08ec15d96408f2f1424bb3945486db0dac1b68796a69b14a41d683d1900a0f4235bc4bb0b821ada457d34d0d9a22ba935c12524d546de3a0937f236e5462a77d72309064d2aa6bc0250251531e32086aca98353bc0e154af83d63e9aa46d4a70e5d51a61039469041d522e0e990f2a8db04cc8625465863a0352854c2892151517e2f586b0a8b7230c41f93eea8a7127cb7e5435831e4df2965c157271e0434965542b830a4692a13c36b083e1974a809388a79f0daca1a53cb83b240129bbc74102013cfe2e08f3ea6e34b745ed53698cbe4d529acc65f26b14d7e307867ca6b30c349aac74121514cb600681c4a647049423d52c9821a32f28d7cf19235d223e1b5841705121984b70888f26454b061368780a51f049453552539b4e12148cd5199869a0d8479b513d8de244f28c9d4d31799457e20d861d0e6e4eb48abc65d2f5622b21e8c83107a110ce219977aa26b531cb0d511982660c740bd4f0389a23c0c95d50a9a2be1dfa801d4c70eb1379e32e861d21510e1e20b838700c6379a7d5c1892cad3dce361942a86c30d849b881469ec3146c5b14f4f887622a2786c6052d924ee2783d50b295d3c1689096cc80db12ec1a6841706d601b2781c191268a579c5b184f127b21a8c8bc870f2f6a582ca9994d3087617d433b93dd0ad60cf416487009deb17a477a4f0182aa501c8ab816e9dff0304bbf4ef589ae55bc257872b073e0e9c37486e728bd3b8677a81f31dc1174638885d10e613bf616395309dc73b8c8018fab03ae3dca771cee31ec2077c7a74ee383b207ac7d04ea9831a0cf273ec02f2cd118e60c693ce8bbf177c31c4dd98e1e134c2f18730973f3eb40f78f9c90e70eac9af481b8e1e1e3ca29878a8fd31c3cbc3956e8f7f011488c47b98a6656a4b5384f927b10d8602683608db7063cb2b45cd889e4dda2aac021004a057c91c43a98b1a1be42b285f686b7064ca6b43518b161a7c32640698b1e4eba015c02b00d100e61098eff07523c0c2c0835b06f64b04771822500723c042aa81bd037e01042c894e680733c049608ee307523c0c2c0835b06f615540ea8619044a466477d9193008e477478694470b223c1c347871b0b9a21d440b80391d520d440418dd8807300e489a45558db60b1401c8ea887530d6c1bd92c11dc608942ce804f220607140ea82a31dfe15546ec8da503fe3c1c77d8eef0af21a3c2d185cb1e0221cc8ee82bb0fc21fa47868efd0d660ea22aaceff25823b8c02782250aaa3c348ee8f008aab4b047718225220607541ad837b0aaa3bbc1008efb1e0e1a3c38d879b8b9a21e43d680008aab4b04771804f044a16740e282a3220607541ad837b00aa1e6c754802b00d21e9c2aa8efd05763c022aac1030aa91e6e9608ee3044a16748928f008e67147c94446db858a0b1c7548f0d226a0b1c786846505763bf43cd8efe86b7206c9608ee30c3208948cc9193008e3c041ad81bd058a051a1adc22525823b8c30c91992326011c77d8f0123ba3c342bf881b1bb207541ad9125058a16442ce8f071e060e043478351103a21e494785cc86a300bc1c083512cd2118c1df8129003a45321adc1d5044a4b0477186192332464c0238f0123ba3c342bf881b1bb23aa401586db1e0644345cf83df08c60d6c15182bb1dfa3bfc08186b302321ee43df85550e663bbc36c820124a51b6e01581d5044a4b0477186192332464c0238f0123ba3c3423286db103e1ebc77f879b00023bf41c082bb1e0e1644a2346db805608949608ee30c3246648c980471e024774786857f226a0d4c1c086231e0e16440e282a305761b6c77e481ba5823b8c30c82251b4a3c1c2bc91991df6464c780881b03fe3bbc13280e11cf9206e112804123ba3c348cc91931b4a3c1c88181bd1e060a8c15d82c51dfa3aa477f86b300721c6c40d837d01de3c12960c22f1e1d4a960219436a53f132c8f4528f8e363bfa939cf491e861c6c79352538e363c1a714d2531c52089c7135253846608a4771520f9c5e47e678f82291e1d432615d90c8a3bb0b1ca575199a33208dc1188efaa3333c241148f1ca32738ac716822b1c514626964938ea18b01f4862517d831e0292860c1550a162ea2827c7b501613ede881847a9e7b1b0c9044f1b830a462a78cc30f0f013b1624584892181123e45f87cf0e82123c8cd4b91972211a273fc30f28ba47726f3c36b075a4f2c4204d8980fa03d2658c66326a932be3a0877e995b1c3c9524ca582aa47841988495100e20248da916f25461df264ec5172981324ea36951882d345bc0b44c8786265e6a5c8c84510724fba535c6f1265d13a6267818b0a990f060ab8804823f047c8fc40d78a421402066ca6b019a32c41e084e9195e2e446528c13161a035c63cc1810221304e0aa958a97232e4464e8b9d831e462a5c8c0cd196213a46578737078229ac28b80d71826466436b8483061246225bad27310dd19be85a811525e113a653583c101ae304c0668cb109d245fc652850b0cde0604586830f02aa519c64e92c3021a501c3e0916f21f6) (q (ReplayFast.packedGroup 6 0x244c4a284210c12142493e853a928b26f44fd89eb13fa277c20e94590f9b1b343e6885e9227224c4b38345122626f44fd89eb13fa107439e85092a06217c8ce91cd24de1b0c76689549227224c4b3891313de270450084212a061cf4284885f233a586c3ac8b7f13a218644a1851f01864ef2489c8931226400c0ab88932d8a259c22989d91b9a425ca9c85c1138a26d439e95769227224cb6289130a3e23a4a9f89b708a6425a489c8932bc5240e449889f2d8a259c48180cd0ae2157c4a293230df2244c4778a0113c2055c288845513fe40dc4e849ff8e7a14a41d691349227258c2e089132bd625ba489c9451315240e449889f12ba259c48189bd13fe27ec38383090e8240dca3c490392ba224c4b3890314065e344e449038ada227c2b3867311265b144b394d7122619740c7917d1e7e240a489d17d1225535e2b6889f0ace19cc44996c512ce0d14a6b89c70b8242340c494cf23165702a6bc65d03123d1a932c41f24c951e687189cea84b0c24be5533389a24e5244fc89f1e7b1144454489f913e258a56cc3072b19227e4ae889312ce25dc99997d5097e5a2c20e885f130e218441285cf06d62b6418284bf237a46ec44f82dd129225bc48b818100d52b6679e850702ae0eb420e8ad8a84706049ee533392ce4ccc4bb53df9fca405c1159070a667107499989650ada0084111834528e611248b582fd27be2f6a999c56d0042088c1a287510e7a1424a81885f22de46743ac86192666237c224916b119e0bf49efc2131fb54cce1a294850142115c4b25217860a59828b5c44901865d5a801c51f2bc50fe620b83ad06d64fbc80183f8a2c71d042609676a00709ec13682771f313abe42e90fb1d5b034ca264e1583024efa6f3d5bd296257ca6bbc15928491bde3ab919d0ded251629987450a3a4aa42aa491d89724d9226cc36b083a1362155c2ab1d5a0aa41568eae91f32174b4548939bce224c4b3895d11f224744a289d72a5203341818013004a008400d885912c6464425f841d1aee04ac099962b1b274f7ca184d7790b2258c25f85670036073c48b818d067a135c009855f2c02471c4c787411aee070c6c9963b0e0a527a6bbc85912c60d14b3482c9058a25bc32a8ee3089225924ebc81109ae4fb42598638923b247447485170a2259b247cc96711f221744a284211aee51644eb4d7791f22174a11896693af14248b148f99bce23e44bb49459bce25da47cd2ef11f22476284978691f319fc449895d11f257944c7818d0042159c2af801b2416579c90295d70bea1d1403e93dd067a0b2406f946905fe091c07a48f99072159c33f8967112625740c684d7068a008400d9003128a275c902960122a645acaeb84f10e6a571409e833b067a1e1417f80df03a603d412397511aee385447c96df123938560ed92171ef535de2948d771bae4ccc70a521783ee07947d3516b82b2055c46549d78842275c503947911ea055cb56961b08fe5e824a2c9670842157c2b6867f1126379c4ae90030c9606348b595e9128a426c229807f21ba20ec8b482c920e145ae0c680130ae2157c38094d722d5400e0c68345002615b42b3855f2ac25734327961929ae4f749fc8147242e55ba6f3c89312ce14a46f39037031e1b6c8bf8997134a26c41d6861d11b21cf40ab9003235a2672801c51308aa400a6f3cde716c6146c4b24de796c6140ca9989670a520eb4aef84551e061b6ca3c8de702ae214445b898b2c360332aefd60b12dd379e47a88f1077e259c2b685670abe19cc3258de711d53b1632e90d491273b14449917f131551b60c793dc9e631c3cb7d4ec591263cc479e8967060e004c01280210036057c8c885171d8a580409594312f0a1f3a762c73d0ea214bc0ac852908ba577c4c7851b1d8a0eb44b24893912625da798c89328da3cc44bb8fab019951e63a0873d140d51b6184946b131d3cc633f889312ce15b42b3946b0ce63cc44bb51c3830251b2798c185234a04cca3583272386281c47a873d0a2e471c08692d91e6245bc3e5880911720cc43428758a3870614a3583270cba3cc618e8f30912751e400980250042006c449962a93930c24b5f489392ce51e444983271392263c38796010256466c87d885d216a458cb7e9774a2c7142cb3549c9860e259ca3c88931006512c21089c90a0a5b22449c73d0a12224c79e830702b2470c4c74f3d80260094010801b2c55224eb00812b0e1e142438c889322c6217c8ce8f3d2399458e28495590a7e5d9c48148938a121cf4183815922c6466c56a87cf21f61ff48ce885d23ea0ba41758759239a42d429f86b30552180c115857f08321b644498626a8f351aca3c557788325ab442e9576a8f351e426b8535026658ec39e97df0f8246d4b3957df89ae5f5428491e32fbb0434bedc1330302052abeac013004a008400d9190a8f351e44c557878a161414b35577592ce55644e2853f2ecf1054ae5547989ae14d4099963b0e0a0d14ab0898f12de1d04184947921695d06ae588daad9b06048e3546b826658024e4c967083a10544e4946b13895b261a289df2ac227f2762c309091e3b144155227899e489aa43d4871e855afe3a0865d0efd5a961a289e72ac2281ab36c3452cd959ce382898f06121df2b36c9f12ac22772b35c34500260094010801b2642558447856698de23b32991c5192bc5) (ReplayFast.packedGroup 6 0x284492493b8a160cbc8de8809097e45bc63a91e3021a4c2a496c50b12d625bc3a0830926ba4b9c64f8b0918d6470c6078b7105ae2f82492c281050a2f4c5b88181238601f464f80f52e2603640d994689243055c21084270852323c6418c75076243348fe80c905120c14b078b0881a3021c0688794923725ac4b7964711622dc460782d72521240e26b8183277d23e60948027026a22f2472c7c1256d229e45389f0854315b42af82a0919f127c992489f907a2304a1342cba3d20b2c23b4893830e0cf2401c2d922cd1c7e3668754854357c444f82a08d93064cb2b46738326534a304c15502e1146e28d818921d116ee03f90de87ef12fc9f7883911f10fd628383ad07ee5eac3bd885d090614ea1c6c0d32bc10a861a28349088e146c1f341ab83560a8219fd1e72a1906aebea889303561b242dd833f031a5794b62838d0c123caa1c6c567003601f40e9820c867f19cc467896703560fd4449833f07ea142c4b384c1119e108429d885f22de0e322ddc67307ea142c4b381ab0d92130446784210a76217c8b7889312060cfc1c6c4cb0b750cfe28584c1084214ec42f8345067e200c472433f8a161304210853b10be45bc0ab89d513c60cfcba489c5071a1c7a481c18d20065794b6285710abe1be428584c1084214ec430882510be46748b7815702c6240c5bf92f30e3e0bc44a84903938a278c1b585c1070a11947a048e597fe272a2ddc50b02ae058c08685ba8ce706ac1fa88930042006c0c6867309aa579403f838d2bb254ec6c493bf01bd19ce481896703561b241fa88cf0a161304210853b10ba46d4472853708a6148c3eb8673138d1f5e29987d68ce70fd44b3850b0d92130446784210a7617041b588932d8a2174431888b107215b42b386730ada008411186610d360ff412f8fec920706ac4b383f5119e10840c68f3a91cb1d049cb48cf8d9203321fac9770d9206ac44985710abe2394a99932307ea233a472c1ab1126259c48188e492270434361828e92131f2496c48e5aa664c8c47289e302ae145ca9989e303222d8c28d8d8f13fe272a481c1ab120654cc4c5490388c615c4449855f035654cc37c88c98d9a2322467c6f9119306447a448a78d9a277244fc0c30c9921668c38758900746748b7850b02ae1cf4a4297830eb20f2c6e547d7a6a23de2364d7d50356259c44986c90fae200c383898e9007259c449885903561b2428587d712c610748b1898e8faf4d4442c87d702ae130400980250042006cb1589631292107493c926912de043426585ba8faf063442c80130ace157c00d95e9067a074cb9a85f703825b6c48b46c98d9225da38fcbdb17fe24ea38dc3192a691b260d5861b8322257a304c6090b82171c4904609937a170c48d43f593be1b344fe41ab835621641fa45bb868a11dc23d85210d862fe44c544798d9a1bda1fac2a1035625744498013004a008400d83f52322004c01280210036055c435850b10ba217c87d916f02c60434aec930b278a58ac095919a87eb224c0d595ef12ed0fb60c082e382664942150c893130d0a3e28b92d90f9622e48e641ab9126227c48181ab051e148415082e313de270425f8345099623bc23b850b021a4bc45d342e39126257444f890303560a3c1508521068a132c96a91e90d860b8c1f683f50b82258a1fac71f05b225221f6c013004a008400d88a723ce21ac8c842e3920625da150c52113f627ac1a284cb11d6496423b428f9206227c14789d908a625742dd860911265b141a282a1137a27ac4ef89cf0a0a0d349b290850e36412a150c903113e0a3c4ae85bb12ce198444989d908a65b1415085c12a124252150c9d908a626ec4dc89b528b2217441c896729ba15b401085670036088c33b81d31fd10a3e4ae889f120616ec44996c512ce15b42b3828f1372277c2e082a10ce61b244f342a192ba240c0d5889f0b76148c14789dd1a16277c1508535137217041a2801306920094010801b0e8a48e4990815310d6142c42f916f02ca244c9d142a193ba2424183880313ce14cc7bc428f92ba227c4818967051e26ec23c89bc851f1154481895d113e06ac2dd860911265b144b3861b0fae141420e853b10ba218c44588c911d614d48da961512ce148c2948345069215b42b880250042170448983ed07ca030c07288f5119e087c3a2828f247249947e48e970542054c1fa8ff905c62012489c61905125832464c95d113e240c0d585bb12ce1f5c20e86090a7621748da96150a460d2422e8025004223d40af959729f11f5e48188e88c3706ac4ae889f1206186a364c65d2149186e4bb81570a4616ec4b3841d10d6571c43480a1247e4ef4324938f2db225022ddc89312ce27bc4fd89e108f3108493e9458867f1084a2c8861104a217c4178505097e0dac1d6834d2f8a300a0d5c9031126227cb628967067e244c4a2847913de23244e093911402278421095030e7a1e5c42f895722de46748e6875916fe1b54364861b128624b42e285bb0d0224942ab81b30fae06aca848f94925b0d14846846525b223ba23cc5710abe240c449889f12261be4b6284792a7227c4af589dc88f315c42af890312ce224c4ae889f1226251437c96c5068a10844aa89c513c61704a2c908d214e21842328951104a3b6c23c906f00c60d1416292c705ba083c496495592ce224c4ae889f1206)))) (q (q (ReplayFast.packedGroup 6 0xa9c7b84329831a055c28b874b019a0ca490586c31e4e4bcc14d88b71e421f2415381628653055c84487352502260c64f84cb065210a42138c7b00a232227acc4272f42586a7a3cb7f1bb35e8c4564757812e06343ab833b012d1d5e3f48811012e06343c280cd09e22d8c28b873518223c7c7a3868b0d0a308429f43298a2e14fc3ab885e812f0ca484a901309ae1c3c3a282fb10221fa40ab80970e961d34278895b18d225748448c671bb215d484d96311eb22dac8b489c71ef25ee284dc70f0b560dc43948c610d8612fc8e74f79ad623de284ac097180d422625c918ca02713c439a87450e96025c3f488110652404cbde8c6d17f231a2809c1570a2e3e8c086816322de217c8098c69250231b2809cc272e76308a6ecc4c920261bb43944811a1121fa404b8a4b1bb2235484a874b2bce426c46995e70e9645d4408509b91d2239c8ba8ab89bb3292c84487e9212a482c3618a690a12473445b91e70a72234c46a8dd914c1425e610853aa12b29b4a648a68a1135e7404b8a5e8fd31d143f48a6ea10b1d2c3c795e71b9618323f4c4ff0fd21c6c84447e98e8a1fa404b9085065233c2842c74509e22d8c65447e98e8a1fa458850138b1e16348f447e9a10a404c04b87e90f1e1d1484a916f10be58242608cb2a12b1e3c3a5874509e2426a3f4c74b0e9a1d1427d84f909e214cc18190972136579c26b8dcb1312262c84a87e90aea31f440894a7097e10a409589bca1370554a0392b7021a3e8c65050978a161f048b790fb10be1824a1880c9090a14ec06984152ea54216844874b0e8a13fc2788533210a482caf38dcb0b4e1c0484b909b1312379284dc3452c0204ecae250978f0a0cea84ac7451312262c2f150858f0a422427f9535210a404c3a5874509e232a42858b1119660554260927919423e8c086941aa11b060498e5089812e1d146375085812e1d14bce8c6ea097030c9b650138e8a305a7fccff910bd402e8768758a00f0604797500586364182194c18f0651040e0818031267658ba7fcc4cb0ead3fb62d9805e9fd31c3c26791d510f53f561538ed49f931bf483a4fb7a5b251d4bcb4fada49605227d2c6cf051d100620083789f47132c89f4f9d8d9e1b5c64f417b826606140bd4f95802e074a49cd3e71f611d5e28b873509e245bc8ce816312721d5a7bcd1170b361bea7b1c04b2e7d0ca6278925e812f0ca43a28305064e0bec823809720153d669e6956e86530c9c7ac831a812f1d341948f6320e6098413680971fc93d8e3c290609ebb135c8ba93e09eb306043a28110812f088c04b8ea29ea30c1cb944f4d82ae27fa7a5c30f2b9e4d2a7a4c6851bc1049e19781272832203a7a0c6850bfe0f2c3134f3f89ee116c27693c70f7a0e4c1f54f3b844a3dba795c0150cf5117622f845d28a13c2e10481f316ad3bf62bc86269def07fcad24eef88be116c25284990b360b1c753c7310dfd172e40e888310f2154c2e54ddf88b611846ef45a38afa07742d185ca9d3303bc1294e838b161a942fa4bf78dae1b3c5fb4e77978e1b345e04e7380a6019a737c0452e5d126e24c849a9c3f08941158e47224a387a728d0131ca608c47e14e45aebe39141148fd49c935d7c8034e379c6e08cc11b82291eb138de7188e37044e3922718c22b046a38c271ec4bb248d1e1e2578787081538ee0aa960e9c5338a473790890792423a714ce2921360f1c73c4e29878a0f2c7394e2786fa00ea70cce292f7d380e1af94212fa537f6a1d93da87371424260839b27152286366970a891b0c3c45043f3891a0fca6fbc1872a1d37be017921891ef142c47b49fd884a27f24dad473260500ee01d89b49bdb00a4ac44de18a2e4eb2036c50d00d936260c68d889bbb51ccace4dcd8b025df26e5c70f2f6936a61199708923b141c48e4d939a724dfa1a8c60506a1363e1db940e9a730aecb374d338a1634e2607d5c90355300eaed81aa97c3092ca9b4ba78a3e45025cfce51035527f625e929a8f3f12f43cf49df8a525b5a4eec3bf273d2766265943893ab14dc6f0482d8a1a20b24e7c4bf174d272e04094fe80bf526c0e9805f2241271e38885ad2add27167938f1f03ee27146ce8ddc938b3c7c79389c183be3be24dec50b1b2526ee0ac8509175126e6099954f01a926de77e8fb6936b1624a1e819492db01241b383e129ee50da4b4c58321590d7611a82371c4d07f628f835c83d307a44b481fd03f207dc6f7496983d237b47ce81fb1f5907a64b481e903c2078c70141e992d237dc0f4900492d3077c0f381e51bf907ce0f989691eba077c0f38f6283e725b45cf81eb03e63e8a4b6cf4d1e9607e47a8496983ae07749e549678c16450a4b1c1bf037a156ca4849578d9e34ca4aac5832ad525460ae821a9293099c1328ea6928b251411a82391c76395c13d8e18928b25147d2902f04f63a624a2c2331c7a099c73b494392863d4c1338f9492873d2c7b3827b1d0525064a08ef704c23bba4a0c26704b63c2a49dc2a51dc924b62858da8924b0c348d4491b925a328c0ab850b12d225b44928b09060e226c197891b10ba217c87d916f2336574c8f18165025604b40978087021a00c43cc87bb02320b6416b8c9f16e2248603e93c89237142c435853f193e248448d80cc924b055c285813303020c1449d925118ea12fc6d3885f10d245bc91f81650662) (ReplayFast.packedGroup 6 0x1dc2923c25b1fad48e67f5909d04e23ee290cc34723aa06aa00fc01f2b6947f61888313169947be29496eea3d3108c4de4e518dd651da723c0f929d21ab25e4c2291cd52b7e7288adf179208a47334bc99fbe2b7e11b822b1c8d007600e800f018d035e22d80d683932d5c78f8ef90392078c5ef8f428393072478f4a3797862f2451b92e715bd475621e840c802300440118128a1b3113c95650d7822a4a8486b951c9fdb135c2e8917125ae482278ec76b0ece4fd24a1c1432e5e57722b1d617043a216c7b795b1043639242b1801503a6250a3dfd5290e8a14cc0c682f505e64f7403e8f97197e3ac49928fed27ce4cfc26587bf1b11251600b800b0251250e4a289429e13045428890d925413bae76185f29dcb06f4a2a870a9c5b48443964bb5807238ac5da8f1c9c5700e47844bb5844e3baa1aec18d05ea0bcc8ea885b1c9256c4119cbb506ba3bac1198e2c976b3b945da8e2aa3ab084c0c68f0e9c6f0374b414e339c6e38ca7dfc1571f7d404e10d96171fe3026c0bc4fbf8e0e3d563a0821306261f1493f4f0789963afe290932b1e0e57d275ac2371f7d392e7e68e4b046e3fc2711c2b51cc13886710822904623afa710ce210456388a724c21d0436156c9964e459c8a392272acf0723d1390611382331c9908b61168f689c67395471982391ea938ce719822f1c812b4e56990131d69472e04185ef041d46f68b791eea3530ecc9cd518da94e17da8bac5b3294e07ca116cfcf045a39628b3d03104723962761c00d1d853b7e048914c9d9f38e47b482291eb50ade76f82b705660ad475a42b79d9e0adc7bd51638b224492792cf25200140762cd94469e4b40741548ff69de301040de4ee9854e4122773c3ad10593b86a938235046639e20eec1dd1dc23bc20eec1dd1e4a076477441dd83ba079c77348cf919e4bda8a0c6c3252944fe0a581312c594256092814697672ecc2e08b949253233484a8928a26b5ac4b20872aa24306945bc4f4baa6a13cc92e4f398e1e03143c5470b831a495a384c1351e71110e221864907d11026187934b0e121c2c24487370a56145c0aa918325fa3d2c43287cf233a20ac6f086010afe08dc1e184089e9705547a5509ba2f604349705095a136425439e81a5122f2dec5bb8917122a43b4181850922f604344bd92d8a1db060c099979f2639426e0d2909b29922d6a84dc133030649ac5ff8b70a12b4d440d2c1a5159d422693e90b49ff31424b0d842728092db62659094834b1d440b581a5144a2dcc5bb81551ff21cf4b9d8bf917fe21743618b7121f61fec5b68b6b060e1b1c4dd4b6d8e7a0554944851f16da5db45ab8b6f831a57a20d2ca2516e6245c48a815525ca2dec387909b16b6031484493d90f162dc4181920b1b961b7c8e4943b019a2dbc21081a4a1374b945bd915316e24bd4361920aa12b0b4416982f1136d421614480cc9e6303147984ff98e3242147fc8b72a10b2d6c5bc8a25159e145c93888b7109a4a845b8851916c65c7c5b54ff996ee2d6ca648b789f97147ca0e4fa586c611ea7d1c4d5262d3e5e0c6807d2e6a081c2c8820c9f131ab435886692e4d3de614d97250d7a48227b2c18f00fa134431c946d026a04c4a34804b231604a4162833c927f0ec449f4941a396250239dc73b27c61d624fed3d713f9395671b8f651f9608b472a48198662201c40791b523ce53ba314c5810f8620643144f5d860e2c3a789cca7216a327a788c2a505523e5a6cac30506222c026bbca2505ba29b24bfc159060e563a4a0c4d30e1e4c3a49dc2d725152426252860f2421204628b93488feb045495b90d708d10b0616096848fd31a04ad347c38b0200d41a747b98d024e323c2c5591b291d5e10095748e9b5f5c0b7474b86222bb238dcf89054a40fa37dc74b0e9a4724a78460d890a25fa2d5d01708273a8c194c2651f610696069892c818b20443f48329012e03140d2841309fe1c6c3a588fb11fa3d7484a441382ae1d2c3a2873509e24a048448b9f0826327c7d1810d280e1f0487d84fb289a032406996d51929104e3a5829b0e8a13c4387920b2bce4fb47bc9175031a068438793ed09ae1ee4a94878512823c4c49d8f1086531fa440880c5034a0ca40ab8c1517f25cec7fc967886531d2caf38b9f128e45d20d2c09709e22d8c6088097018a13c45b188110e961d140d2810d022a0ca47d18c9a834b025c2d58097018a0ca42788b6310221fa40ab8517194e1b3c209860d2c22326c26581a505720b6c5b9831102c61f0487d94310bc704ac31c41a5834a13c45b1874506521d2c27c853309963e8c2f18b730412083cb32813d0b65183648487f48bc7075426584f90a660694b5381f2882713c45b18329194e1b3c4b989770b7259145b982db24ea4bca194c4f116c61d2caf38b9f12e645d2062c09710221fa40c68329019a1d5c26b874b0b56372c3a2920b0e02579c2788b6309f6104c08691c70df6051c09584b1068a0e64062897318ee18346bb8c910862102a2d5c4f116c613fc38d8b0a8827372c26b95e70e1e13c45b181570e9613ec27c853312e625dc84285e3240218341818c77257e16ac0958d771922104c06481750f861f3a3abc7e91022025c3ab832909e22d8c3a5874521363e8c0868fa5194d426e64d81152f76329a194c7e91022025c1948756a12b532458750139ef6)) (q (ReplayFast.packedGroup 6 0x1b9448d4f7f90d248fcb6c4f1d8f8245bc87d885f24a52e3e92889299e3a245e07f80fb2aba53a435546e59906245c4948b8f0dca3dfc7c6cf8d17a53dfe7bf88b70a1603345bf8ca09f1b0634af48f8c9eff479c4358c9e8dcb1b940c68bd31b230d747974b8f9252142c90586c31b223dfc6d384bf2076482caf3818d1e5e0b244e285df224e2e3a81dd20b2bce1634062870127b245e42b5903b0ced3646af3870f09ae1d1437293db22f23dbc0c695291b223c3c02f904f9df2096c78f4f8d993e21ac5d08f7e925324a40ef95290606327c435885d10be1fec8b7919d02063282494c1df12513dfe42f919d25e632827b8d647138a4482494d6472bce14dc0c68b9f1efe271449488b0922f320c48b850b1946324c64f4f1d8f7a094a48bcf712176413c0b589169dc73b8c2fb4917922e3c740c68d0b85fe0cf248bc90322f600fc8e1818d05c604cc4da84d70e3257a40949135004600940ad922b02f203746858f8d122d42ee7b8904f21630634ae684d7026645ec481963305c6470c809803f2b4604a4011802502b648ac0bc80dd0cf2342c91c4f71831a0cecb5d8ea9031a0cec7b883251206421478e82fea10b1124320916b2aba1ac27b8cf71209f328c822d2e7161140ee26b818d08623f840a781470262547c07f4fe180fe57fa7bfcea91efe0bfa715c2131c55245e48b8ba49ee345ec481803f09ae174429a852328e63dc4b9781290046056c9128fed0dce46a27ead04f0fdd3e8e14493689f270c447c8c85d10be1fec8b78f8ba33a040a6add2e924fe1c1c6ad49b58e821cf46b247f1968a4ba459f42178afe1cf40ab97992f2e0bacb1782170fe125469748ca28dcb148c17a86492cfd0ece8d882f72c261b9437a87450a6651cc31e8523136a2e4c8e484a524860c6c1d994a312a214027bfc4490c8245ac06191b30d621ef4aae8e479c8e094a48dc91b18cd3dc631e96189eb703149ec470381a61c0a78ec96f12d631ac5844effa806203a76fc0c30c8e094a73bc5910b361cba6d6c63d0a4611248a58eff07c934ce8428330996330045fbd1452a2d2f1e42f960897870c2c14490c0978302ec967470b82421c2a5dfc31725c51386182810289bf138426f4bbd830209325d9c65f051245524b1c07f1f4524be193917c8207055cbcb851725e64b64a4292b50205215e5d98bb689bf137c9d547bf82461c2a3b5c36b062e034c6584763a5de22b233ec3152d7d19ae31096928bef52d41278b56830f2fdc73b417da2e21dba09cc13901ba0604099824d02fe0cf4336831c827304e40c3817c89cb45c491241d1a55a07ca0e4d5a903a221c206dc0db07623f820c3d39305f505f60c0813901ba061c25891d509fa0c740be418781ba0c740bf413981ba3f9c21e818701fa03ec01e8139049a19b40e4424d81ba10f4207887109fa139209cc0dd004e04e4b0f80da839319ac21e80dd030e03ec05080fd007a07245af856102664acc03e817905fe054c27e824d01864754358849d095e17dc0a59209021a1b0c33e8d3302ce1f2c45c8989131a434c4b9467d80324642312c01d2a3d08869458f7e83bf3aa40e4c18d246e0bd411081c908924fec31e86ad22c60d740ef807d1f2e4f9c07e41c984420bd40e4818d246e1d443b1867d0c4a2ed476f82328cfb06343b1822105ea48dc8b191251dca012c85886b10d521564b97843d0f7e19f2312c3270cfe077c0ea807d041e178496d876b1f163e4c7b4858105261f8c42b90bb0c4a3d6c2fe821c8ed71dac14987e50fb606547088955211d1dae8188dff0b06255488087df206622147b790bb1f9d077e5ab929100ee01bc09e81432e5e077c3b590091b5a4b1c8ba81ce8ed7077c94881eb03ae07bc7d78d9d20a9077e9488f7b1ed207e40ef929b1f211d8e3b1862b05ea450c0e489d9031a48dc11096af021a54cc3b5892f23ca0ab2497c2f517862efc5e0935317790ab6156903b1ee20acc822476b831a48dc11082f52d5e18ac8a181c90ec62764761821f229a3862110c35d04421dac3b1921905ea177c0c692372a4218ac31e914303922d5c86c82b705ea18f431591430ec62764b7f892f177e2f045de8f1d2c062f1a110c5df05ea063491b90ff0d523f5411089632b5249927ead0ff0d523f5417a818d246e177c0c68ee5028e56a407792819c663c2a87fc35d21b3063491b82f50bbe2f7c77a4fd58bbe0634358923705ea2f7c1ae8ef5a55a2d5a2efc18d27b907260c694df1dea030c91b844f0bbe511c87f863d27f617b49408bb503913bd62278ef5031a07d486c4f119faa40f2156cf111ef60ab482c52f180b6568c07a521983563f9c29880dd0aa93f860058015018d07c60f88f911bd207ec7b44e8d9d46097c7f0826d1d193f9e1a492189f67405c5e4cbc91fc9098e1318fb304ba3e6a131c25b04c63f9a970d2e11f9e3a6c1378fa6a5c33a8c96bc25f1fc94ab695681f11b3a4b1c80481d71f5d4b1e0ec94aea55b3dec7b481f703be37a494dcd9d1ea54a460f88f7b1ed207dc6f441f183e238140f58dfe83e307c4a1f528b9fb6089c80752818b5a367488f80fca4fb0d1c1a4840b03552f0e179835d178543fe224863d21fe1ab42da914aa4f352440e0526fa4ae15d2932c2330391497e3569385044203ea71ec50d1c79496635685a70d61495e29087470dc6) (q (ReplayFast.packedGroup 6 0x6840ce832b1c66112400f41bf8cf653a47f840978f2a118c3878327012e4f6433486650cda3ce4b2385332df652e40df80112d9906feab7869f0bba46e490481ab09ae3fb422e81bf05f612d434d8f2b06f11fce00b8131285d1a6e12896cb04a906fe18081bf0d363bd42da8e348f2b570c38792090d862e7c458897325ea262234dc2511eae3bd200cc4d70ba21c3c8dc946b1162006434d83790cda2ef234dc1330e1e482426b8533096a06049838d8689b3034c26c8ad88573467cb9140098572002234bc56518e90ae615c8443864e0e460c7831b23d50ae626b870f0a6604ccbd997b124ba13b425a839125fd07768ce8b3e801303348448008833f13cc0bc4009864e002479c831b033e0c9c0048f392972580404b93d90cae0c0c26b870f0a22470cb758c11022a25cc5b9815705ae24ec4038809101a20e48b787f30b9e222c0b380a103ba1b0c36e86e7057211ac2368dfd034e120425d834b19220cac63b84432dca32120eec7290b721a5c34d861907924a54642419f80120c9c79c831b064e0bec8e196eb1a8d00263878cbb03ba0a240048795169500263878cbb051200240cf4d479ffe34ce60882d716e500260aa852d0a221154699810f02260c2cb9e8e3b0662032c06788071012467439d87fb02aa144422a873d2caa50440cc8343001134ce0aa816322de5c6a3cac1550a220c144b889751952450c71d965d2e8a595410ac28f0196033c09681130f29077626b946b12e6431a0cfc2a30a22067c5a58be702ae0c147a3873d2e52201c4049745174a1fec8b7979705d6478c10a810f022602c43d987eb2c5d067e26b91c3030251ac86383ed0ac215a40cf819d123e17d40ee4bad834a2eb268ec1a515b9346e6549467182d221e08a888697df2fbc6d34d19a1ce017c647ce99040d31d62b586769893192494a4c4581ba4af25fac5c50d352fce8c491e297a71f048b787cb0ff6202445c9797065e0cc45e991cc851f0c1c0aa8163051e3edc3e0916f21f620248cd832f066204b45e9c291221d1a662138698974b0a2430e900a968b0c2c8b788091a652d0e92e84f302f52cfebcb979525b12cf631d85e10d612ce617b96e8952f18f48a0496b819a254619f896b19ce2a5c1448b3912a24d646b14951830a13448b68d610e7a145c0ab903716be320c4a88d469673339c5a08b391766358a59cc28909a240dc0c78c8322da59546b04a9792d63554285833f19ce434c2138efe92d70cfc4af896b22fa13440c78b39167a2d7c21d8a970a3a151a59ed17d167219e4921828920652ce6268818f22da40dc6418b0916525c341448305065a2fd44044b29831e13449e84a97968a40dc6418515168622a48af843b167125be0aa83072e8925ae19f891a92bf0cfc6334951883648e4b0d491b9236326a45ac7fd1f152166b0d978b11710ede1db8616867f0cfc533485389aa01fc9ab47f18b72258a2dfc135029d0cfe19f81df0fe20cfc2df935122aa320c0c189b506760c0c651959b12d625bc93d8c8e8fe30cfc2df818312be326a2dfc5bf03be0cfa2dfc33f0c3616fc8228c9a8b7f0cfc0c6895f1946063419f85bf1ee2579a2dfd1551906326c2e685bf193e1304a88885f233a3284b3a8f8c8b7f108c63a433f819a214c3f887790b7e455464188592162356c64f88c509820cfa42cd5330e82060c18992e9117e1ff4bcd95cd17e5214e3f8915519061de44a88ca08fe316fc9a88ca28b7f16fc42995330fe22cfc9738d528fe3214ca9985bf0ef24554641874110b22cf421387f10626566c4628b3923ce58fc5948437064a41f242cc8532a6616fc9738c9a90a703342df9155190614543a08853168618743b1875890a706348aa8c8317a6534c54b8bd309a20c5445a842510b23584a5685c1098644041418853174a4dc4b408c4890b31d0428a885897a74b9c3a085151aae2166903861d10b12a5e9a2843b194231d47648c8e916b14543a08d1b1a3218743ac91872ce116fe06685bf031a45546418515116a109c29f885f22de4724ae68bd2916b54cc64d45bf831a055c8aa8c830b7e357c5a28d65136a3fe46ac94d31a3a1094188861d2c3622b445a87fb1072222c17596df1a9210ec9a28d6321b61704130869c8b7f0334299818d22aa2a5c26894d31e062d8c7b284ed2ef65a9c20a843b190631142df8b40988b32842fc8c832c3622b445a883911163114b4f96df1a8d311630e902d0d2a099c7dd4a97831a45546418515152e109c29f885f17eb4674b0d8ca0952f455464185151aae18745fa961b1e5e3d1417888b72d22092462287c905363bb454b91e2a487490c331865f1a89490e9d48d5e92a3586c8c38950a47322b433089dea44b1c3c8ead55b2b7d2fd6641865117ea3d128e8d2e9156d47260ab9748a36719b412651a98b4e1cc28bac0c91b112e4eb38945d117e1f0445687fd02051bee37d8b92a2ab3d841df90d31935158e2b18fcea297107c86d514382ae145c7a351259ede5b1c9ec43fb8e820fec974510186264742788d0471daa3c4415a90ff853e41d284bc5090e7a425a86cd7a5117d434e3728a66a1835e4c42e50bb9b8212d277fceff271d3cce18e8f32a0770bf4803492990d6339a48bc641089245ac0618181122e5e44320844922d606049858928971f1904099844922d6030c0c08b8e8dcb) (ReplayFast.packedGroup 6 0x242888463064e0c7cb1b83af020203445d786eb12b24b7c19585e90bba346c1af84090516420c83b846519491026a258b7281a3117410a867f01a104061d7821708ba08540ea93f7175e117439b8100875f085c004963708ba08542888463075e2ebc3758cbb25be1c142f48d1b16162c0c58287410972598a1d7c45d0ea2085c0049637064e0c7c26b821508c60ebc68e87370a22118c58584b9216a469c40c897b2462217442f88610d860a2c38287fb233a20949888ae1167e13943de916a875f19fc0ea85eb00fa1b1c10782fd20be381c3cd837b07021ef482d40d1861e0554295851108aa304c8c192fd0e6e1b54432897112ea102445f88c522de467441587d302c64eb404586010c12044c08782370786189c06883af10f91b1e2f58d6289cb12e44379231160a1b0c382849123721cbc58185b908464ae222ec217042a002422e86db15fe32ac25c8b1302aa139460c952b191a1b0c3fa872b0bd231fa272c4d7089213942f491b900fe504a272c463064e1394361952b183113966248b550e5511760048215042e135c23183270d8e1bac4ac92df27ee39442f48d1b1b5a4dac28e84390d4a488c0d5845d09c936b619393f712b20cac5898155191a5d248b7885f19565f2463f4d1b8c7a4a545aac4fb1b591b1e10a86db0012085c5aa96371956055428890b511360cc442e8cb721f61fec39e86c696ab085c0048b1295ff32ac68d8b55110e2bfa68dccb71956221c68d4d6380fa5c1a5dcc7110e1a54024fac28525f9085e004821513ea085a503c2d716f527d64fa8463064e060409984d702964efc03b8129004a2ee2502c281172d27d619393f712b20cac26b92df02660c9c0c093bf1b4a0c74809817f01c2386210bc2151f56085400489f5140a19fc10b8be9196d085e25c88872e46217c10b8887183128162318327140a27c40c08bb8940b32ac1868d6293eb27d45f4897712e631aa4fac4d7001227d46f08a05140e431a6f0c4b900121444193972310be45bc18e818102664c7494991c693eb00244fa4d639ac630425f7c43d01ba0eac20742178612055c39b852b0a2211548b787fd233a20aca4292d9239a37841e18216842b08548bf8bee87a71b0c1e94bef97de033274cc26d1e312fbe74c80092f1e0a242888eed09722fba776cc5302ae462495b4e99a112002474c8cab23fa3e8a74cc0092f1e27d64fa89f918d518c629186309d23030c9d2407980f251a24f4c9eb13d231aa6fec65d26a9354e09a806f029d2f4e29191f6842f043c10b41018612460ca5b810111452ef639b87c10f9637f24fbd2af05992726bc78d6c842b002410a89f7031e0c9c4e4831f2c6e32dc5de8b11019a354c1488b78977b063c26b83271e52063c17d968105f9272681b8b5f196e03340ab8741192e322c74889c8977304cc26b93bf238e01dc0089464969b17149e749f793ee08544f980cd206e00242888b13191a0a3cb2a810d052251b45bd4215842a2d344f98baf96224b9c6544b4d842a27de6a380cc93e7135c0c081331e5e04448e382c9277e482439587111fc2157c2b08c6a842b002426b8511042a35b46b890b5175e217442f886916aa43ec8b7923f060e466c8f18331025604341489415177108560048baf019a00242888b4d2d6e0c1c1478113021e2f4ca3f8bbd13ee27cc10a4bbd897242d47ac8bbd10bd2d368448b4c975f135c2888181238604cc7978111238e043416282c9277e3c9c8f18eed0e5601bc8b7959f10be3be485a81d9175d3a468f788be82030404087910e9a07111c6814e5f9e9a32626fed1b511723d243bf4d878e5a44ac3984d638a221b5cb1494629ac30a2418682df2df20cc26add49908d5354e1878155194a4784086812b238d346e60c8c111826346a6a3c65f061a1cdc85442df8cbe0c3485440099aa63cf46a3811500120b7c6a9851108c60c9c0c7937d0dfa0bec7968bf30ea5355e1b78e5e9aab0454a38493b861624ea624c52318920be43b84d538012351c08a851108c6478c8b7885f1e25351e00482df18292ec61448285176134de336928c977b1cf40aa852d0a2211543fe919d10565e5c17591cd0eb2022cb1782311fa921ce87d941110e6574a4f6d0fb15b10b7e16f943505be00242888cb31e7a40dc0668c890c8f0c1439e8ba483bb45bc3fe81dc8c6b191c31a4985869a2cb24c0c49f0966505216fc9ed054600242888463194e3c4c58784b910ba217c18590fb22de2e5c8df8285001214440aa9407286218240b2810f022626144c082df025e48d24f6cbbd13da348617b900693db27b40048cb2977b27b40048bbd060a12e42888da710be45bc1938b97030234848f1810d2ee134861408bda977b04cc5fe82130302404c7874917922e0a045fe4ad58ab21784b3249ed80120c144f6833108c6203c8f38f1293db2b540048917060a12e42888da710ba1fec42f916f233a118c0c083ed02ae1cf4175947f23c6473459f825b014211940d987bd25e23bca48bc46313da27bc14482851ace2eac48b807d036606041f6927b1a6e083c0a38d211a9a16e4086836b082e486a56ac751064e40ea4b7c4b9172d085618285110512450cb2a8ad512de085471d4703883e1c0a5d4c74505ee520249dc28902aa2ea204bce9123fe3f0a004c0091e7a025a3cac2d7159d025e04b800888bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47942ae807f265e3e9200cc1270db6006219ac70f018a5bd200cc127173a049c8bf812700320024584844328ae055465080cd1946145c97e8bbd02c60a44086946d16e1049e00c8127066a1804961810d09b2191c29486d5131a139236ac30f122d191e47d84e5aac20d14a0b44d9a586043437492d5274e14a469984e52dda136465544e5aac20d144859416866b0064093800912261394961810d066a14a4961810d0daa2c4a272c529258604342728caa89b305547c1929885171b0c8b9417b89ae1bc4092928f2cd2051c9fc877c824f049c00c860102f626d432384d90f2a0a2c2598921021a24923cac795113632aa26cc60102f6049c4da84d90f360a2e3e08c1305151f0669994b719511e6e26485eb0e5e1b0c8c18ca90517142c246830f066224443e0885d280e369c08684bf051631f226cc127136a0064300864709b21e566558c190f2a277c16b957889b30064300817b0c8e26d41938323024e0554264807d0bd6083c106872f0d8632ac65b96370f360c041248811021a500414581d318fe16c425f84d92aa632624efc50b02aa58dcac749dba37a1f3a492c30f122e1c1418781551952145c90f934a913712cc30a8921021a501c63f916f097e2f1a3cdc67f0f2a075403e85eb041e381c82f879b07060e041bd905d20b6112488647958a16055444d832f140e3062376c1ab087a49f22eec4c90dda17743944127803226d4300817b0c8e2c2c00c892516265874588850b15da1cdc3ca8126924b1324589830d162217ac8d386c30e5e1c1430a9231097e2c0a488ce9928511e0e20b9372851701fc2f487a10515191e19391531e6114fe0aa832f192227b4403428f86361e3a0bdc0190c0226d4147817a866b501c8b7885f2c120c2c2428f00851f0a3c5e180cc851f0a3c28580cd15da191c1448795066a201c40791b523ce14fc4e78427162224945818b0512220142323c07d1622142c2648647160a1e0c29f89cf082a4834581478390ba46d44928b128c8f142c3c1428f864e3cc20fec12303f905ee06680190c0205ec30084c91952145c147810d0c8e321414491fb0d863d420bdcb471696145c39e8289060a05ecb948ba5021a1b0c9978b3293871984b9949b58c0221f6378916910f925ee0868917a80e3c048b7891690233c044088917890a2f1a489c91301991806004860092272c245e18c9a823f1324378811e90fb1bc40929669251e4f24aa2872a900b19b49ec454d89921bc4092854d2cd11df6aa2872e8a9b4a3caa34019801200642a6851b031250ac7d5918b03122d7c3bc8c830cf2490c6c6877d2f1e35723bec5150a561cdc6a38d4502ae0c241d6923c8a9b006400486010a9a4b0c08686d52ac20d143bc8327030225cc18e89b88dab0c24285874112f6478a2a6c54d064e0bec0c08779064e0c24bec454d900a18021dccf9112f653bc45a88be82a713cc0a9915882730ee409c41518cc6516c76541118cae38da026c5151cbe033200cc0191e3600647d5800902a201346af8c8316be352420d942b1aca14540ab89b52c3622b492189de809b06245af942b1f5657ec38790e909e21e2427684cf0a9a47ac19381111e5e21ec17e86ef058e1cc4adf85a71a32361a00cc00900321df43a896a519464b0cab0804d03021b523bec019064e21f417d81810ef921f600c8009100a279c4f28c6a8f07109c29f885f22de20bc8ce87828033054400480190c021d14387853508b6132437492c32ac243dc39492db02660e5a432c9c307ee276a00cc9f3003231e240cc26f1f6120160998181024a471a3c1d64b0d8618743c187588feb10340d54783a63e4a8c1a5911a8d33187434c41518a3605423bec327063a0c1479446c7a29e244c23a466f8342545a0a8c3bf00120c9c09981810cde1d4436381512d4a553c36ac327063a263406a46c78a52246a337c1810c024a3c0884601864e246a294c4c90dd24aea0bdc51717e505463728d5882035e6ca3a91c8801300240a8818f09a24bdc0a8818f0221034632e8b9080130024080815109a2034481b818f02f61144927860116ee27d4659417b82020c3c0aa80d102f62ec48f08331092a201c8da968f019905ee0a8818f27ba0434272400982a2134408080d100120c9c81b818f02f60c24190874105be2d3c228860115b60a1478b417b82a2063c2688009064e14a4228854709e60c740bd452982a22d7c268818f27a2040406883050a511806b40807d2e9a5d8404680fc8a5303345d88dfd192913966b080cc842f14a49fe415182a22fa4272415189ca034410b8c4f0e820c2408a851123c61f043fd815122de20248da877d065e120c154952a89cb034410b80090a2235ac3378c5c891f448c09c445d88464062204c4f324290ebe4fb82ce842f04045f4810101a2085c5a4835f82aa0c3c3a0848f1cfe1ff417582610efe097c46287d32ba5085e08080d106121d040ab852b0a22115416f8d67042e0cc49aa88070cae198c4028bef1a99085e0688916842b1354a414101801232d4068c2150db6034422e8217042a0024288810128960404187815518224adc3e090fb0ff646d4a1886090e82125417582770f050406b1b8101161646fc16b8aec851701fc22797ce82032b3c9f684b309ae17442f5846300fa083c106814d00963e5409440d1842a1b6c22e8217042a) (ReplayFast.packedGroup 6 0x1f4107411780620024489885d21f603641858609019205540b78869247e477c56c885f22de142c03e811717a2059421e92b0822f04ac089807d10261254249800912262184412883310be173c17184c1065a0c9c0d99469041e002c2dc85ed2efe1c74391916b12361b3463e94d1191500c606c80091226217487d830b0c12032c0aa816f025e04b4434923f05c6477cba381130546217c2e7916f0ff6142c2608b5703920bdca3f91e317ce00c4086825f05d60b943a1829503360a5c16887ef0d860fbc3ce8341022d0726004891310ba43ec1858609019605540b7812f025a0b8c434923f2e8e044c151885f233a45bc3fd850b28fe478c5f384e10062097c493892b2d3906e613d8f9e81b3036408cc009122621a491f938f019903661718009122621748da9615022621a491f885f233a45bc3fd80d9064e0c6c1828b1311fa23ec08c91df16222ea4570411b887a21c407c92670f41044e004891310be45bc42e90fb0a160364193811b039206e489892e723c6466c0898c19021a04ac03e945302990726004891310ba217c8ce916f0ff603640dc91310232305a0dcc009060a24ea08dc009122621a491f82e301b2136492d4113922621a491f82e312760cbc16e8b5a801300241af83548033016c0e4400980120d5453c801925aa055406c832d05c60c9c185811b03aa25dc4b9897112ea326c28881b9019a0a245a2938f23c2583c08991e283730c6cb7e83b30df6185498496b50dea06e42f0859e822704ac2498495025a04bc40580cb021a044c41988250b761e4c63b87a70711046e196815505c65c0c1858b7319360a1425e865b0da2032406980cd19224c9c33684af10e1006608d807d09160cb418582e31a2a055400c8c11019a25e4144926112d614fc24284cb259a16e42e0931718ed122e196830b05c634544ef853e82370c9c196830b05c6345406c831b0235046617192550205002653c86e1065a00241aa8ca9065a0b8c28b828905020a140668bd516e606cc03e85dd15aa51a41078c9b001616e42f684550d9a0d9463b916b190a2284036884510e63242004c6e105460cb417183550a5a0554185897112ea32a428b8e3b2cba5d1419880cb019e12142458495025a201c404880b22de173c8ce883302c61cec01887990f261eec40a81190d9a5b9c004871d08ce1ce42bc85bd0f851b861aa82e3065a0c2c608965b19510d561968b0b01b303641aa92f905c50d5606c892f1f7e0b8a195c1ab01ba3f9c607411b96e60a1480040d9865627d41958a7903020cb4171801902360d5406c806b27ba25ac086851117e603321aac181044a56e478f411b844a0c9c17c8d151e4503669ee811b13da126403e8cbf2e9a04cc8e08535173e2384013835501b213cc27f80f501fa11248f681b3041e1a8c3c4432b925e244c42f916f0a16478c08682e3233a21743fd84c1064e529437082d915ee138457f818127ba34841954affa8465d2a270c4e105c52bdea118b5a925f0604099832d17aa2bdc4979731195124be182832d05c624bc197970327ba49ac08697bb19352bde196815712e625dc099818123820b8c1938c112a4622f448d4adb83023c9a567c51724e129e61968caa93ef1cdc5be49f59efe244a4e1c5c7070924f606197548dc30a14370492f85c6201c40487fb22de4674270d25509c10e260328388901b144428a8c82887310e499946d185ba24f2196d2dd0659180636880fc88b312f43668d5a865b0b8c49784591e7a2c441f68b5f206e134422c82e3019a0cb44f68d071a225d2c5ca841b13e90cb62e08289060a27b4ba5832d101a222c4e18c96871312f42e093830711116630089f708b1281e32090850186391a4fbc15505c61b34288830b0e7a49547a89793115911663009037031e3cf422c84d105c65f74bdd445985c61b3458280cd2c9622dc459884d10665ce422c810d27ba2b3a300cb9d003218020cfc19f24b927d62e1965e937306044dc49bb860e26ea1fac41907e927ce289915e8f731ee46b749ed83024f424f3c6ef2a911fa62bc87e893cb08dc71849b7a8aa26da370c6e105c5277e0ef939292cf0af48f247c387961f0a121c24312cd275e0178dcc936b15f46d44979ae2a0b8a49dd1bb05c5249619f8a7883fb132c0fe4435886a363a489c86b05c5006638c8018922319a4332866d035615d2485d3db0cca19a482881ab22e10db61a1836c916b1594bd345a98ab216a23e3c5130f8d226e19389d690af49f4be6471f830248aa004c71f0011204620b89788f731c6457b46d58b421ee2323c5c310ad136616c8aec87131704261838885c7002400c84d9173a0b8a300cf3d12d513664b58f3d05c7180400c8009193e191c1938019060a13640c08f33173e132c28597db021a04748f1916f10be369c25f960505c626fa26cc811064e0c6c00c864709b22e7c4c18ba289b3055c182850b0daa512426c481189b200647ae850b00123c746598f911b4e12148cd88b50f9d1f060c0879b826650323c1c3ad0f05177609284cb0bb91e5625f97228efb04cc0c091c11f591b5600c8cb48c8f03343238019001225ac26586012fb6142c965464780321804285893b161d180600c8ca68bbb50540d9807d2e9d136600c8b0e888732fc3974335995a049e38785dd0de21b7c19a410982f6135c14d97250212)) (q (ReplayFast.packedGroup 6 0x7460840d1844a0d7417f404d81a20c040d382b30099069e18080d109ae06340268225034e3e5c03e90c5138e32fca9484a700bd069e00e8301009a089417f81df1dca2dcc0d380cd051a3da2068c301031a0cf400e8ca7009a0c0411282ff031a034422185df00fa0cec18184df2656458c78394e70bc60cfa26fc2250bbe47940c6833b00fa32fc7cb84df041e0ab419f85ad08de116c02f4443844a3b94bb18f7b034e2dca159c4d7031a089415985df00fa18e465f813528d2012c73b81c48567135c11282b32a623bc45ef8442856747648238f8705660ac483a82c31da9137e08a85110e0e1b4c3cf91ab0b7204bcbb144d9a6563952236c3171b420e32180c2d1003b013400e953303220894685419ba53a228200ec0d1009a007496e82250012066c81b86db0ca2167c26f8c07044a0c04004846d19d2334c08a80ab1da21894733446d901a055439b8759116e1f240048c6718c60454a8e430b820e547a0cdc225060200248be9037031e138467c8cd1231602acbde86fd09b239a43128ed2803b0344026819b22fe137c004801d15de2c8c58d85170e6e518c36b830b022a120c25d88ad116e2c548da884d0ef611b41a586db163e197458c807f2cb100761128301099e002481b86db180619442cf85bd0156007473345bd8012318a2cfc59f0c3e1884669459f99ea188c667419b809a4b745ce822500120c04bde86fd03363cb200ec01f003a18943be419b801206145778b211646584458d40d1809a03440cd8caa892f135c3748ebf1ef20ab213dc0bb117a04c409a8bc083370554112819b2a66064413d91ad27660cfc24b8c5f187a19cc30d862318660d84328942c892f06449a28415235a0cfc9d99533022a1b243398f4f092e35c46a18d2b1aa218847734497822a125c055951d0c461f1a24bc6d71a7a57f4684427baa66167ca99960b067e055408a832d0c3609ec86b951d1ae61f2c45c968684f709ec81b8d4284f740dc6a08d3d25424a749e04271831a46920cdc49722fe066c24b80091856055467e851709be33ac08a86d702ce1f2c45c93c12d0e33dc9138cd483370024055903719a903460268225001203446298c2b2a660bfca5440d1809a0344655405780ae05fa068c22503360344b05833f022a54cc17f8f79208e3b5481e82a9054a41d4a588f8681a3066c068833f2a661bf4a99832d044a0bfc83a40d1ac16066a026c04d17aa09ec2f0804d04e232ac36885bd208e3de481e8c11055241d437480d1067d16f62de8caa8da309c402685e119560bd42de465ba55a44822decca92d4216f4608427b809a2f542f0804d04e209ec19f865b189e03446b5465bae2a314c18a88af2ce2314445f88c11186173c412883f031a07d40ef8c2d189a1c0c61f8b8d186a27f42344615814245d22f1d4930a220454369879f195631dc08c85c11952077c066427b8bc201341388c11099609ec17a8ca71956411c16d8b730bc64a0a13dcca72d4232ac608827b1951026604c80d681a3055406845e1809a0b422dec8a328ba4ddc45682af10dd0e26a2e88ac85c7030cb8e404da5ba0132068d45d11c9013613882e3009a0e240c891ad067e4ecc2de8c17022a19cc30d8f4f019a325c64580d118f916f60c891ad067e4ecc2de86c90ce63d3c60580cd18123b24606438984e2582c19f81550712305ca918cb2871305541c48c15291251f22ded4630dae120ca3d459f98ba064462f960b2e6d0136138804d05c514fe328908e809b32dcb05833f08aa3d8430d8f4f009a3232171c00905c6301a270d17d184d137e0c791ac89b345f46734497801245f467d42e38012136417186db092e31ba171c4d905c6002418a827b18d913660048c70892f00240669037031e534c7a78c6318c2122e7648c6487df45f463643898dae2dd495b435f84be3a8a1a0cfb104ca096c1338ea31fca0a5ea74907280f3002c0da807882a30c4c0a8427184e20a5c1a08b0b17aa0d5617a8892868309c41688297aa664aa414b432f8e0e1974197836b09bd0cbe383852b0b82227c1b58496830f0bfc5ed832f0dfa061c83a432f8012582c5e5432d8dae1b4c6b9430b8dae21ba171c00918dd0a5e0048b0084e30a5c1718cab161632a4608897312ee145c189815704f6329c8bd890321da043401f972f04e2033491092e884e3479426b83130e6e0c2c2e886c322b622b43fd91b505d64d2c3bf870504c209c402f8fa686174e9c89a82ac85c70a5c168c00918d10a5e0cd81912ee6064430d830b052e033416882e3182a4ba49d988bf2a2a302a168c4d1196626244c582d085c7064428b873705c645ec8d6810d1e960cfc8ca83030dae120cafb933885c7145c97488bf233a456cb058f9c852f0c2c1718c1706260a5a171c70724fe22fc2e782e2852f04643668296861713444c6898f06160b4465a430b983232dc56788b7109a0b8e950829685a31c7c2744297ac160cfa13dc6cf0231072639e90e2833700245808161863a2d0a08dccf30c3a334208cc5172491045e0db8ad4822741cc06cc9391d4500c63ce95d48013046401880091226217487d80d906161824064815502de1254434923f23be2b6442f916f022e044c5e8807d0236195c3368f1917b9044e089800912262184419885f22de0b8c26081b3167202840b0810d27321b0c38e85b9025f) (q (ReplayFast.packedGroup 6 0x39ac01487c3000a165c8869067035241bc446857b13ea1ecc0568b470fb241ca056c225047e02b40448fe48353405c3e186d10a6e1a94aa184531fca098483988990806080440c41958b2e0674937865280d328f420c8a3e80a7405c00295411fca1f0c1258047011a0d7a002d0171c1e3e1c0f6805306f601a47358c01138e001483387dd2ace0654ab940699c1e014c80b87c317ee0dec7c381ed005a2d1483380692ad606a40cac58720ea1e8c76a82b1208d01a63ee87ad1631014e70790171f0e07b4029906b00d239ac60080f9032a41bc1c189b5000a1f720cacc011cd6405c7c381ed005a1b440ca8a851452001451d842713aa1f743f38a8d01ba06a414994bb0bd62844548971f151d06563e1858b03da00b43688423083a10a41bf88dd11be28ac05b8a3d152a2a6c83387b30f6a18bc31f80dd0baa17ac96d87db0fce54b454f8a13153a3b540d7829315421424b13406980a641ac70790171f0e07b40348a29041e014c8358e0f00d21b445428427151a405c3e1869f20e62fdc3e18b3f1475014e70790171f0e00b43e180531cd630040ca906f125e26d20cac7c300a630047358e0f202e3e1c0f6802d0b1624bc0ca9067286e4b6c007887480a7383c80b8f8703da24e407290671d46014c3cf906f111a2d0c1128d968f3f405c3cf824525ad1f0e4608e6b20e2405c11b87c320d60f244728a3d0d5a496412a825912aa3bdca74841292ef09947514955918239ac8389017046e1f0c83583c9147a096447286b10b221ab470780f900521d5c05b8fb10f6607848828a2b13ae06d42f6836320cd1f0e3e1898b1c1d21be35189848f8710544608e6b20e2405c11b895510de0dec3e19067072641bc0fd88fb91f62b9c751486f918239ac838897710dd2556735802920e2405c11b8f8703da5eb4497c7dd0f6a44b475188fb81d63cba460c8fb202e2304aa0892f1fc92306707901720e23e1c01681ed046a25543ee87ad11822ccc1bd8b1896ab096c7d84b4b9f0254325a4c6050d5d2d1e35093b8968b07b46cb805312552d0e7c3857d1c1e014c80b81ed005a419c4468e731b2e1ebca8b88552afa2d062da90728f3f162c352864f2772182c3cf9072967f09143dd4b39ac423a8a599d06b00d22c66739892a96131a04abd4aff84c241cc57bc25f04b63a8c7d881ff2ae90016014800495cf00a489693b51ce500163da87ad015a001403348739fca21cc13282611f6226248394971a02e39ac8358ae7044a3ecc6d2954320de1abc4b89385010e3a8a573c9fd0af641bc56cd71115ab27cc7f24acf936a29e63ee87b5225a21ca4fec035078e511405b49f583f621dc3d5957d00ce39cc83980551d46480c7d8493786f61f0c8388597033a00d41a5906b07460f1c05b87b3220a0d3c2c2907513e63f943059543047e194c2e985ed126e45847ee49f384b63ec412f85ad040227b688f8ea28f8700d411b83cb0f86441c05b49c79cd6405c01a8f87180207b40ca8d970fba0014aca498d806a244c4c687b3220a271c837857b06fa0d3a4e3c69f2e22228a4c7cf87032a07ac8234613811225c483789850c25263648980b6931703cc797498983fe560a4c2c5a7040a49024bcce6b0052405c7c38c0103da1624a8d80b692ef41ac01486d10a6e08dc2c083cb016e1ecc3db91050f56221473e8f4120de41cc351845308063a8c82381f71bd921d676a89771f0d1f660fd82611fca182c1c0857b2afa21d443c87d90f5a26d4aa58f871d4608fc89c4977aae606bc15190ff124525c61be897092eb02dc884964c92e30f1c2bd956c927715e41e597c0927316549d7406987060dfc837806920cd24be12f892b9d46249e0718f2e92270f241e39071254a419a47dc0ed1e5d0fc61f88aa691cb0f243488a9a918303c479748a38c263f9244fc0a120e209641e5886e90e703a4751486fa21a419a40cc8191d45213e8c396e6902b100c87346d1a00e1b420bbc1771e5d204e795933e9017099c7d84809ac462a0a3f7c30514bd1bd618286f48f972234837419f8266067a3e3cd011a1a109469646d18da23cf453447bb84c23f923d0caa11526105c556479f84ee3f923c9ca1314220d3450b4739966e26145a046fb95420d34549411384b6097c13081128deb0c4c54146d18da2365480246d18da254cc53446d18da252a453446d18dea1b4450c8373031e534c28c87388da31bd45078a2106121b4237ac6f5157a2a6453d964f15711bd626886f506e6063c05294d30a321bec54d8ab115822a341a6870f1c06419a37dc3730a32063ca6980a50dea1e4c54f86fb158d1e4e1b985190a063d3c0c794d3014a1bd46df87930df61e76554815913fd1e4e0c780a507222a723bdca7f0d9a24923a1c9f315511bd637a83070da11bee38784cf0df6380c83890670c3a2ad239cca1b1426287c50b8a110c3a5d6483886fb14391c7e36692748df71c3c26791d48deb283c53a8a8114fa0c0454146e18a264eb2368c32120c1197632e8a451536188c561465d8cba4dc43108a9e8cbb187ca20461384c241ca2f1c2c7058a11f22f0c6130e9d11e6383873708f1138600485150a2e334a26fccf9014a2c8a221c18f00fe1134b1a41678a225ce442788490f9622cc0b384e72dcd0e2620d97aa86030e24b0d42b389a2069e0998ae6809b07847a9401d809a) (ReplayFast.packedGroup 6 0x476c4da402b9f0e405c02a802b0d6241c48358691046a00dc03282511489019630894db0b6900de80b906f03de41ac34882350b0600141df90732c9a1b542d0888106f60df43ed887720ce25a42e49047006e5edc1738ed480ab405c0178340807741cc83580051d46336c1f8402ba0e2405c7c38235000a0efc0158e6b04b200cc01d8fb1005e41bc34781ef136a55a43ee85ff0c061ed48398fe5016a021487e403b8066405c11a800103ae29e44b4402f9b3a0002015c0ef0001001e7d880e912ed000680b8005077e383c01d800700020894032906b005e39ac5e4860b005641bc0fd838300aa44e475140558052021caa593b5015d00ae7078005202e00ec0038001044a0194835802f179200ac7d8826720e64e144bb402f877e0f845f0906703aa0dfc0178def20dd00be01781d504023ec402a80670f4e1ea43f08817069e153c0cb4065844a00141df83d907ba419c7358bc9005e019483993851d46021c05787b3220a39f483780d90651019600283dd1cd60f6483387d920de202c015c5ad04025c648884001800e00ec7079017000a0efc015906b00ca39ac01480b70f661eac040906f03f60e0c00040818076405c0408ad481b31a7c2d386050eae080444c90cd0ced020600380050076405c707802b00ca020434f823f270a0652040d01720e61eec11f962101f10196707802b20d600141f0824b17c2419c1bf8065074628ea032c2011f62099c0729072805700141df83d907ba419c735802f016e1ecc8828e7d20de00ac7d8826720e606a456a402b8d4a0f64833819d077e16b41008e8322920dec216834f035616144f990751fca182c8e98fdc800f00ec7079017000a0efc83880811cd600a411b80b70f661edc3f588770f5622141208fe501b241ac1f486910b3a013c2a98007005641bc2bc81fb2afd00ae7358237005200141df80b70f6e22143d987ab04823f940158fb100aa0784032402b8c22169c10097190445001e8359071202e41cc356964d04ce1fa42a8857f1f6241bc83a85ad04025ac4b4282c10bea411c76a82a3207a0dec0fb80070055090611b860313e641bc3478efc81b30efc11b80d920e606a483781fb29d237b475141a98d46169c40a81959d460ca42d385912636080486685f481b3594c13387e90b0215fc7d8906f20ce41d42d68201009e0e4c9b796850de24fc2040d0710076405c040822527be16d470781a920d600141df9073032a440c0ea80d920de15e41c18b0910f2210c21581edac2e3a8a0d4c00507b62d040cad0670b02383c00283bf032a41bc0fd888d1cfa1fdc5844195ab5e0366100880a810341c480b808120d61a4406c8a450d5a1ac401d8195202d0206838803b1c1e405c00283bf07b6419c2c080d9010241bc34781fb111a172c73e4081a02e41c40409073032b56bc1008fb101cb16d412d8fe481b3030c002408187b6419c2c083bf2ca6220488282671cfa3ec483785ad040256bc11e8fe504be27b201dce0f202e00141df8f87005a07b4040803b1cd630044bc9067016e16543d987db136a55acab9906f0b0e41d407280d920e60d440ca811382263f920cacdc1270a538420940d984c203647f240e5868a405c01d8f872d46093c06c90730b4e18d435c91d72079036613690ef1d4500ee80b8f8703da00b41df83dd07c241ac833858906fe00ec1a782252a2e207c3d78e731671020670790171f0e07b40168005077e41c411a89690fba1ed404080b71cd5020600283bf202e41c47c38583046a383c01681ed12d21f7c442808120d61a4431385fd0c0653647f24081800a0efc80b90711f0e160c11a8e0f005a07b44b487df110a594c839808101ca3a8c12f85b51fc902b65aa8fe4810300141df901720e23e1c2c18235005a07b44b487df110a594c83987dd103a0f6c8338e7d20de169c04087ad04a22054ac48ea2810319fc35186270bfe41ca002c0050f8602b42cb804101b2065404081c0832b02b400287c3202e08fc57f8fe481b3065473581a920d6036483780ad000a4434489906706fa2a120d4c005015a01043e18597202e09045a381c1035241ca120c005015a1f0c80b823f10e506be0e081a983fe202a06cc0ad202e00143e197111b4a55147f282250496419c73580d920d625c41bd898d0c2503660d780ada02e00143e18f87015a41ac0ca8e6b180200cc0d490672a8a4a94837837b0d2626d40f794ed0fba1f7c83987b510aa44b42d180d883533e1c01983c7016e1ecc3ed898e832b405c00280e11d461f0c8a292d6815b3e1c80b800501de39ac6008033015a0e74567906e815b3e1c00287c301de39ac0198c01202e4a948338069931e1f743da912d00a73a8c0738f2e800b383c3e186d1202e00140298e6b035241ac201824120de0e8c0fd8345278e131c8d083a706e202b40ca80690c162f22056c40306f600a43e180ad0f661eac000424180a606a43e1901701f218bc1209621179109060d4906b202e1f0c317824120e61a2c707800500a639ac2018937148a0ddc833462f9c1e00140298e6b035241ac20190170f86165c0ce8225047e24dc7f29067068a4f1c13090730d3e169cab192570c89100e8869067078e0dfc54241a99c1e405c0298e6b000a1f0c0d4837b035e41bc0fd844f2a863ecc47d41af8f86405c352954315a906a6707901700a6)))) (q (q (ReplayFast.packedGroup 6 0xe645614403973a16142c0903711523cf48be844d0806286a2c2c58125ba160e8be851a8b035ec401580e9030911661798ac6834f1b345b1850309a211648ad810d115a069c8da96e3141915e66418a9f152a2a6c39b8443109e4e82120c0091422282c26182408aa72a449368a5a8aa32b1c0048cf88a9f2aac0048cde8a8b33d40048ac28a372c8c0048a1e89bf0bf48b587bd140d1276179801c8887143c4b0442d8e820baa159c00914e25f2c53341f783ee22dc42682b32e710dd6004873d06ea17045304341941e146c1a044038806104cbac8a1287070e0c58b442b8a3225f2209cb1b0012285a201cb15001228421d3c4bd0a221b341d3861f0eaa22dc426846700fe31fc1a68c8c874f0e9c8c943f18c4219ac845834d17290a5e288841508760fc430f89f7115a22dc41b945d052e2cda1f8d19317e23b245f543a7aeb22fb21ccc41507310ace08682b287332b1c5658a91065e2aaa1c4c51308d220b442484e311661d621c1cb1516425d6458d437795920c5450e43758e3e07da0a8c74102a10d8e2ad94f286bf1d043e24301860229d21a8d17d141d0d3eaf9820f040e0e4c2d690f88683283c53a8a8316be1874370873714ee20241c488ac8653002442c8a12826b300c2678009019a351c4798aa1031e32fc65c817b029e051c55b84b1026a043409082c90886009c3978a930b72109439093d315590b0633090d4852f2cec39c931285271874370422f911e2aaa0c2c185045d08f605284df162a2c6c58b8737047909864ab8c3884831cdc38385451331066e0cd9674847b066c0fb422f89a24efa0fbc50f2dcd06565648663155105de0048a93151e2a44a128a88822712f423c400182ee044c8398195202e000487787ba832b41cc0ca8ea28227405c409811282ef16ac7d890170002096c8778fe4810302040bb41ed8c1608fc2cb927883831274257955a815b02b447341af99e6002456041a99a1e347c69a84171a95065e8b88e2c82ef41a4705838120c502c667f87c6815b00244cf4059868e0d243fa402da60205ba014c40b0f0e0dd4a274001815a00048388009005a02c480b805903aa08040ff906f1c1e1a3c0bb80671cd608dc14987e50fc61eac3d894e91d463dbc014901720e208dcaa58f7506f6065a0bbd071016202b402c820120de15e480b868f03fe383c0ea8001001241cc0bb833d04da3a8c0718e6b01d608dc149906b0fca0e0c43b8b0882ef02c40568059040241bc8399071005a1aa480b868f208e00040048ced03523a8c1359061225e40f40d781b3184a0a9c48b8177163d06be0008009179608dc4938e6a835341cc0cac26d202d02c601680b10c225362058c195202e41cc058802d202e41cc13681ec832b3e1c8389017046a00b4000800917960964048867b000200247c39071202e08d45e5825920e609b449540b184b209b475180e3067901660568867005b00b483880ad202e1a3c837819522523a8a016cfe50002002483880ad035e06a40ea802d03fe405c9ef8e0f067a065475180e31cd6022401482930fc61ec405883c901d641aa016c1a91fca02b47c3901704c241cc016820f00b24cfa016c00100123f940ea9071045e160c80b8203005a383a0d7c00100124f7c5e58195125609520d4cfe5015a405c0d4957506bd06a64519016833f08f4ad840979d1a025a072c945280102b67d8901701ca02b480b4197877e227a0cad2d7202d04f625f91e881cb099413382971d4500b6016911c81b30104b4240b789e2225a059cb85001228ba057cced00122ae2043c59111290206040906507063822040c37d06fe3832034d6c70f11019630893b080ab021c49d40538c22439c95382228077089410e4037833a474cb65402f834a28ca015c185033d001e9e38393266100161bd83628007189c8848089046202d2000d017000a00ac0018001000e165c020823f270a0192003caf71fc900160018cb11f0e405c02a906f03de001c8358003000a0efc017402b8006000480b90730056089465880410b2e06ba015d01720e61eec0039073005600dc357800320d6405c345823f148900de001800115b2405a015c00720d6000c80b8005077e3e1c015906f03de00be01b8e6b07c2389c833402ba02e00ac751802f065100ae80b9073101600ac00040078076000480b8053000d01960e08ea303fe0ca2029c0030076165c0008041202e09847f2823f035d00ee001800507ba300473583d920ce00d40008069202d00ae10197808007000480b8005077e41c4015806520de02bc835803b1cd608dc001907313123ec41328052800715e43f489751106000c3da80b28077405c0158001010241c405780650d62405c837868f0002038401d40afa02e00ac00080af000f41cc4c48006815f41c4002800100ca03bc7359017046e41bc1df87e911061ed400283bf01d23a8c04380b2810326247d8825b1fca019e11e85b480cb00ac0ce8001000a16446d2820500ca095404085a700ce18441f483452aba5c9c2ba86df099238b2040c06500560004b2082050b2201040028dc11b86020435683e92aba0e642fa85f90b5204f45354081a02e000401582050b220014003839d0b5a11242fa4067873a21ba032d017005600046d2823d1fca0814ad08b54805741c480b8005077e3e1c11a805520de00ac73580378066) (ReplayFast.packedGroup 6 0x4d404f81a70e1e43a4bc4934509e21e2432b86a329a610ec10b8a17143e286c50890d51429085e9a2843b29a640dc267809f2f121c3c87484f10f121a8c912917909da47ac2a482fd00be439c33b855b0bea06cc64741a7831e462c09a809f034e534c10b8a17143e287450d97591421085ea69918b0a92085c53f8a81124a29f4bac8a72842f2d7c10b822f15662a3c0d782c1155108be5af8217048608bc5948d7684872a8c558888f151108be1ba80cc842f2b1c561822f1521069e0c7918b026a027c81b8543276e069c50b8a1f143a285450887930a1a1b341d68417114201b49ad884b0b72195c41a83cd0c32114435341a7813e48bc8c084f109e6127c250878902f206fc9f3904f1e1d061692a8a66826b40dc531409f8a6e069c04f801c823311a4416884909c6523a04fc13506f6027c08c829723160cfc81b81a7268a10540c2827105e2085cb2b843b0ca2090c1a682931052423a149c34d097635445ed80ab0525090e81b8185191904d60d38537003a027c08c829723160cfc22a9037034e20349a28415030a09c409a82f1232619cc21d8d091a562cc468980ab0c46055439e934c834f06141388119013e40dc5508acb0a260a5c9a2918b082a0cfc0d38a5d0dae090c54986fb1c7a212c41a965708762b1498a8aac8487061404f827115960a5c8c5833f034e297436b8455206e2a8428981351442090c2198ac5155a1874b7941a7813e046414b918b067e06141388acb206e2a841788a490c46069c10b86fb2cae14fa0d3c119052e4d142678300830b14dc0d3818500390a4e7b98654830b06140d3834104e2046404f903705e210ac10b833f08aa0a5c14994cb02aa4d1420a8515232602ac364843b069e1cdc311934d18e50d3e2958d251a2218841d6874107a10a4e08c8297268a105404f842b067e115481b8341042e0bc40c281a704e204d4149834d2cae19441a78ae9211d0d3e5a88bdb0caa188405583d28527145459781572cae10ec59589ff164d06160d38537003a069c1a7818504e2046404f903705e210ac4068191268a322c21d8c81019a0a4c5e7434f830a069c09a809f206e14dc59a801d05e20fec5724293a1b219f2138c09f04e204620d3c341026a046404f9037030a0a5c9a2918b234a0cfc1a7829306a2069c81b8119013e04d41a08185052e4d148d2834f0526462c19f834d05e2085c328865d211d0d468d28a6e852710545488a8d08761cdc1499157150d069e21d81a714ae3b14529434fa68a10548d28a8514262a7c39b843b0ed62a521a0c673013d0c0641d82c90e561cb41ce8cbe852f064404f4243a5f6046209ac119026a027a120c73d078104d6274890301d200aa04fd2dd013e002409a8c7082c311344544135a06e027c00481190db6063c7a794d318c60024637800918c2122c066409f823245fc17d811902c22b2c81b8aa1030a2b1430e88f311ea2a0c09a818f06e622a4be1842b00fe492c27784f3082a03bc0748ab71526027c4ee82430ca9061636d811882c3058408c8a810db629f41a09037060105860b0818f030908f65618bb3143d085ea1091f10e55069e28981a68337144c96883cc832b38446ea83cb1c25062e1e5901e830b0c3499441198a6e062c0ca849d031614dc00e8217033640dc0c581952c16203419f81930ce604641788185047a466419f423d9806582c19f81930ce634a44df8d2309a222a48638296830b11546b98d2726e23d3c1a681570e8202ac0c28d4e842f186c0ca419ba06e04646a08195031614dc00e82f117d6186c1fd8d3a832b4b740c58009023240dc6688cfb19f200240c78f3d1e9e534c0d78cdd1d92330a0c2c417042e20c44204119a5ba14dc0c5801d206e04640c282f1032606540cd8f3d10525a620fbc0ef1cf1066eb05833f03265eec0868f3d028e0e9c69e4195ac160cfc0c9867326e234ac6a1834d1e7a0d8432886591ae1061608c818b001240dc6468cfd030a33ac0c78f3d29a633dcbac8cc6830b14dc0c5801d001240dc998918b0a32178c226845101e64a440cd8b888233062c0c281932c160cfc0ca86cd02320c0c19d41958316061429b801d05e23efc9b84185831640dc0c28195031e3cf48c5896a833742e41a741958e6e0024231818f03ee534c11e4185831600240c28b9d19d106160c58009135e26c481b8463031e22a4a69823d082206120c5d037032a062c96e8a9d158e144c52c8ac9033619ccb058a8f1566069e1a684bb0dae5264233419b958e0e64564418b833654cc0cd960b0316066c0ca9037067e19cc0d38aa115962a4cbac8f3d1589069e339833f0b0a2a7c2a98f3d1585062e0cd8195206e062c8c5833f0dfa19cc5af81a715422b2c54987a118965d6484f84511589069e0ca819b0316462c19f8b5f0ce640dc79e81a70af2154c561419ba5ba40dc0ca819b0b062e742218351048245f45104241831e534c05282408337065495482fa832b40dc0cd840305e2116454e8a470ce6582c2898623151e2acc1a68195143a0ddc0ac941f148d06565af8aa9082e0dac0ca90ce8807066c81b8ac9153a4b742a883999e7a3d3c3a181ae833740dc2c0840305e60bc41cc86732c160c9c4928585154229240cd8a928b0b0c9c49286cd097a110c8ad88ad116e46d442684672dc61e4a1ccc6730326134479e88a91e9e)) (q (ReplayFast.packedGroup 6 0xb24904434f89ae1cbc36191ce8683266c6354337820631b215cc50905710c0619b8bb48527582442f919d2aca0332081c06d02060a4c170c00914d10b06004822e852f53a4129429382061c64035818484ff112426f418580da31a2081c18502060024537418582061c640358c6e82070614081871900d60bf4284973b10be467492a873d10d248fc42e87fb21f60024260925b060a0b745cb827f142e0564b95427f80da17740d2418582065cec42f919d001209cc0c241038e3201ac52f81030e3201acb9d8bff1b2a3e42081c71900d6040c39e91770ef609ce0c08153826649aa081c71900d65cec5fc8bff10ba217c36187fb22de4674081830318ce45bc28484cb02a64232138c449298d08ce28495650842525a0fbc22500d60bf2045c6230156145c29d885f105e4674a048c9c80d70bc40358bdb011628e208dc6c30d9a07da045c08b05e21c2c5708933126a37da045c2f100da022c5fe8271031a4f740a38f271e3e2d5cad189c081170bc4045818d01fa2d5c080cf271e3e27140fc8f4281170554296851705e2063408084c104e221ac89393dd028e217442f88610bf22d64031916f233a20946c581650e762f5c4988bcd1eb22fe4a08842907161b14365808b06d90406178806d17a901ae0358cb300d629bc035810126a2046c58840fd831a0bc42ef807d058a5b0ca3480fd01ea0054224914c8237063417882330426046a119c18d0bbe01f408682c52d865a34934411b96f209fc77d885b2b6256cc119410180da32a4035c06b14da046c0359351031a54a41818b0f0e7a055c08097991912200422487c90fa65214ba1860884e304340929407232e0cfa08dc06b0236085e06681570e7a5db428b9565116e479c85a85391306322419f805118f5046e035806d194d01ae035811b05e201b439e822f0a1209849a8818d2a524f740a38303034a568c0e882c7057656cc6cf8da516da165c82086b1067e03bc366821705c2392a08dc06b0e7a046c1174261821a0494a62833e845f01b4534411b8a1245dc08c86c30d9a188c30f833f0e662a6a035c11b0a2e0bc4299806d02ae4d440c695290606085c19f845b099601acb538d1d136e074210bc73d1bb25b9a0fbc733067d046e08d886b17fe3e440ecc3032a51046e0b582f10a6601b40c6811b08b60494265806b224e5a9c0d289b703e658e410e819b842609fc7638fc103b23e6208dc11b2a520c0c0b5833f0d9a063439e851705e201b4109979b0ffe1fec42488ad2e721d6c08686190c46449c9ee8c85034a112413f86b124be0ea47e6411b8236033209ad73b17fe3e4a08dc31122850466610973a813f09a41398fce80db01b404f8f03023501b608d9533023604d4b05833f0ce6027c79e9037033607dc10b8f4f11523d9420a80cd00da316c6938d4f169a2eda036c8a9082a027c08d8f651e9e085c81b81351e7a066c0fb960b067e203433985490c3a01b457d8b2d022a0e22036c61d045e01b408a811918f501b66188b651886171403642179e7a033410b8f3d023619cc7b285f90336582c37e86471742429a10bc11b0336582c37e811b2c16232419f41f7ac160cfc40686730a9207dc61c8d3f1a762cdc6828957022a12ec23588451e9e20e43818d3083ef582c37e86731eca17e45cd8c8b042e429a0cdc11b026a582c19f867303263cf481b82f1033607dc7a788a9082a0d847b282611966055c19f8455101a188c055873d269a32520fbcf3d03ee0332130c5f923262d648f941f79e7a046c339903705e2066c0c98f650bf2582c1b08651067e07dc9b8864707e107de08d88a905e204d4b05833f03261b34bac861d2156464c16480ab03ee051a0cdd03719123cf406690371916046cb05833f05e240dc366819b0c3e2f3a0cdcf3d206e046c17886510ce6582c0c990ab05924e1c9ee8b9b2145046e96e811a82c3033463085c118d9046e17d92dd03363cf409a809f206e063c1b98f4f02c222a48c584f1082a046cbc493d910f63fa444a82c927b9046e270800919e633442a8811b19ba330c4b583ad06d60d3425d90d5105a208c32b810d0b8a1e244c08b86833745f438c8f3d026a066c5ce896a83371c6479e81350012027c81b84630b0205840c7937d0336146a121c22505f908be0ac84550dae27fc621421799061b3413041a786364cf20cdc383163d04d609a809f206e03140cd81932c16069c28e82f503be233c8d2835b1e1a1db4a7286770ab252ca0d3c19b2c16064c09a809f018a40dc0d384cf0e1e1b249ec934508763fa443d87310e0245e463a41a7ac160cfc3398f4f1e7a069c5318a61019a29b436997590b8201b455541a794b2294452d8a4f2eb2295a0cdd2dd026a0bea0c5ce59031640c209ac09f031e4df404f81351e06063c04f813523d6069c0b5831a826b3cf40c794d32316069c09a9037045e0bc419f865d042e3d3c286845503361e74560419b8a1a1154366819b2eb25bcc543419b951a2a9c1a683ad082e1cf40cd4217826a063c8c5822f067e143481b8f3d05e2197432894d3013e11645618a91156a12f421285c1042e5bdc5554217884a0d6c21d84f1042e421c8bc90f8845f063c0d380a514d9085e2e084252e0243d20d3c09f031e069c28e854b08a210ec97b84990e8a0bdc29788cf217a1d449b890371e1a38aa0d3c18f2316) (q (ReplayFast.packedGroup 6 0x5460bd811b022601ac016818107da054c195830900121cf4284827f02ee12fc0a887072f96527c2118c8282a306044768a9d24f60544554417b823604cc0c097c3238e048426b93bf026600248e0806f2321046e089850902f6046ca258a0e8237044c0bd802d0236044c0bd88d911ae31aa0bdc17b022607720bdc11302f60ae45e5806b03020fb40a98b8f18c65ddc636417b822604cc0c083ed02f6471c0cc8216823729fc37a93748227063415c82f100d600b41638bdd05e21cf4284870b0526071c38384c104c2177c8938b570592171c37b81130d86046c19f8b6d24d63b3409896a8859328ec9728ae285270bc414942c7857201ac16382f1005a2f72163c509051b054c19f82f107da03f45ab828d179a2f64162c5c702250ae611282fd031a0ae215ec1cd03a10aee16382c50e5645a46d293c8857300b419d8325044a04cc8099524852701b414982b30bd636946ce81d103490aceab7872b05924fe2149c4d7197e56ac0a3422f844a08b442d8ee122ce549a116c22d1c823b3a057c1830266471c16492090e0a1fe4109822522d24e9c809967d144901ae057806d00d600b41178cf1139235a2117c06d00d602bc55e82f117b635a401683fb1ad902be016806d00d602bc65541f7862a002411e8cef08c62e4a057c06b045e01ac057806d05a105fe58e8009143102be06680af00d601b453482f100da2f544fb88ad28ba2c2a057c06b00da05fc057806d00d605fc1788bfb157227a40fb423d94f6338c4578cee82ff00b411e865f06260c748408679030204cc06e817e847b01ac178818302a60cfc11e850f0e6e01b43b18b7f2dce2ff211ec06b22f604340c18153067e143c178806d25d222fc8b7919d16fe4b6452141f79f7e359a035c02d00d607dc11e82928523201c24690fb236a137426d95d0847b0a440fb806b052a002411e42958a364b9c5404291805a07dc0358291052733f40048aca852307dc035854500d607dc148874105be2a02148c0090a160a4467c83ed2a9a3312148c009051f26bc4d88c6a83ef01ac0168cb700d607dc06642338e0e0c4c7aa84dd236d07de1788bdb07f629ba0c2d1c10656492a035c06b005a058401681850a12512c004828f141906160c28509035f512c0048a0c830b0c240048a6d04e60aca0b0c00914e101ae0358161030a033411982f1035e07da119c87d04660a3e46988d518d50a36499893518d5061601682f110fa0cfc25c81848467426c19f4217821a14f20b0c02d02c231c40eecb0125ce297a0b0c06b12b6040e4ae8c6a80d701ac016810302c2077406684c105e21cf42848f5903ee08ccab288ad116e46d48f39671271214e45828b070cae166458141f794724b9c57041dd961e4b9c53641c795d64b9c523416185e20584260818594e20a4c5ee41619592085c6024103805a01ac5928c7126ea31b2035c02d019a040c178816100d606120d7c7632ac906162848bdd196a2dec1f6861f051a332c63f4161819a0584035c73d0a124ba445f88c5233a479cab2853900d5058639e8cb504c2177a081c50914be31c463684c107da09cc0b0847912d501ae178806b2dce09cc19f406b87da2f92034c4dd09b6485a016c069058200b2034c069005a00240358b9f11a622c2035c02d001201ac034810314de0c9c6ca81af030a03320d7c50900120c9c50d8329251e0a244b78412830b14244bf89bb02b20c1c39e91f5052243ec3fd919b05d21214096910f239d01ae034870f06a20612034c02d064e040c2a8800903ee291c39e830500d228744dd8159050a28c42ee8ab3218242d2034c50900120c9c0c083ed04e62a3c55984bf00d2217442f886110d220e44178825247e4e3c0d78b8f23662a74554834d070d01a625f853b0a72108c0d78b8f153900b6036802d05e201ac9058069058e0b2490295e70bbe2eb4ad6912503363bd2034c02d00d621f419f920b058e0b24178850500d22e7c45891252bce1c3c9f695ad240a01b40c69529238e0c0c77a812b038e07740cd88cc83bb055c0b789db1c31071e0cd8d1c80d300b4178806b24160b1c1648dcb2bce1c3c26b85df224e361c44a8d170f1e01a41808ef4805b00b419b8b9f12b622c20c2c4d72fb500b60c2895b12ba0cdc38784d7057a0d3c036802d0e5e1b0c37786f1058e31bc0d2831b038e56a40f941c78a661e4427c873524025a9c15c85b706e2066625c9598805b0d3c18d834f051e0bf419b82bd020606640168c6e83331bbc40d402d80da06946ca85a70cae16e4151802d058a021c15d85bb0bfa04ac58085090a4e1cf40ac816f0f9e43ec3ea87fd233a21741748199239a1d64b9190b50d6615fc23f848109061b6441588910686155c0e385a4805b36540ee8b010e7a05641ad82d30b760a54095802c83bb0d6c0ee42bb83760aec3608574851f0cdc1a7828e83bb58940ee435b821a0d6a0eec73d03ba0564174880123ce1f4c3a641dd963e283c58a81dd0852217ca81435b9602245c52f42bd869e0c6c19b870f09ae279c1a7853300fa0bf40d9820f040e23848e585d92d7a5804490920105920af43c886c127ce50ec78290e71b2a368c6d5825f1afd0d3e19b946b00da0d3c4cf8c6a869f0cdca35834f135e31aa1a7c35b066e51ac099870f0a9a0d0425c834f18d60fb42b085690be90d6e8e1833686a3) (ReplayFast.packedGroup 6 0x5ca71830301d20cf40879469048e03fc20a853b10ba217c8da85cf22661d4c053832d2d823172087c6fd0bf2072c0f48299055a091c07f84152682221c5db40e9849a0cf2058c6fd23ca0434094800b00960ab4a349291053100fe01f963302c100fe0c181330a1600fc0e3926b01620cfa01fd17b0546240c01f84d7030604cc29a90c52382354c08780e902f2056c10d818481d314d426b8183026643140878d53065647048bd8903007e03a408e88bd04375cb42b085691fc207cc48a416189ae04cc29a917b120600fcb978161030643148e08d532b9a074c89a821b01c205e427f815b02521ba487b8fe10e55038607081d1045a2d5a0e3c903030604cc0e3817902b6251c0c241c78a6a04cc26b81831aa645ec481803f2e5e53ec19591c101d2251c45e40e99206038407480dd065604cc0c191c107da43148bd803f09ae14d429b801102525d9416782930a4a071c1f482e72efe1caa0e3c4d70b265a6c87781c70e2213ac39741c78c6a071c126855b1fc20b32167c4d70aca1c340d7429380220384074803f2e5e0a4c1678d0f05a2178404e850085a30b4489a825285a309347788ee2859f4fa41f4809d06ca1ef4bbf8edf25010a4e2c9969b21de44543a78501077a071c388948c838f15d431a858b049a0b32058c4b9030604cc93597c3005a45ec481803f09ae14dc86283ed030a58cc6a981cb034615842b4819d034215bc2b983651fc2071c14986750b9e217ca2c8415059a05e427984fd081e02c41f3904b07c90b3607081f30bed0b26bad9270858f17a439241398e82142c1dc4137887a0b1c258813702710b1e06e91c1091d073621485c12071043eb5381cd08b6043a162c02d112506ee016855b03760aee31d94da857356a4ad686a885675edc82342958d86043414042418a2e090208cc5090231058e11b8162852700b4a9e41a980da411a058c0b10351034601680d0852300b400e4007800e4432147c02d06710a36036833c850300b416a427f805a0b3a130c02d0599093601682fe847b00b417c4233805a0bea10bc3e1127107de0168e6e83bb00b46e141cf85463c420e3c02d075d06be23087f2833700fc4a14199895624220b1ce1f13c9058638892be8227060493d410f8e2222d205bc3cb0c51029e32f8cae80633cbc016c06d005a0bcc018817680d312cca5c878a806300b417b8031014e4b54ae182f300121fbc05b84c100d22e5c1408a3880d301a4016803100120bcc28287a511c60eca05bc009148e2acc25c85051409029e0538031001200b417b92d5016e0c140878b5d00121d049c0935d117e137428287fd242e2902087c009021d02de01692d5014e00c400480b70662203c8f390b5156e1114559410f8502291a053c02d0062002403493f705ee4b7c15d80a3a55a2892034c02d25aa00c400482f7016e01a455884b90a0a029c5cb4069816e028c01692d50062468c0188009005a0bdc403880f0ff6479c85a8ab3148213040348da6814700b4ae192d500620bdc05b8009014e028c19840b7860a00c2053c00905020a2452240a3900e203c8da91e7216a47445584031805a0bcc52f8031022600b417982f71796028c96a80b725ce029c4ef95c3021e47248b7885f216a24a2087ccd119923abc43540a799d6029c66a40b7962e029c20940a382ae00c4285802d077e18f422492d50dca12e485a885f22de173c0b280a108ae02dc1a58a9708cd00c6018802d25aa0bcc17b8bcb0146333c67280a7a32e4722051c02d05e60bdc5e5811302ae4b5401880a725ce028cae18951216a217c8b791c918c5028e66a80a319d5029e58f8b170826028e213958a8063033401692d5077e1b9485a885d21f6066c0ab811305e600c46ca81710192034c8668c6480630a8c01682f305ee2f2c0b092d5077e1b9485a885d21f61fec0ab850b10be45bc0b280a70146058c087819b0062218441281131b2a318421485c10972142c0cc4031934e26ac1098311289a5e6c17280cf0061066e089802d05e62c020ccd4312aa212541c2846522c9058601682f32b8631c4016811305e60772089c02d05e64b541f6819902ae142c6d3885f22de059401682f3030204cc17b8bcb202647e2088c181082a131406e83b101ee01dc9f440fd93262644635406b8a16149c10987410626055c3fc842d09121c1c40087fd1986479c42888bf2ab20eac3bf811119b900b607e806d195201ac07e802d196d02be187829080d701ac00480fd14dd01ae03580fd03360a52035c06b01fa31bc07e82f117b6044c3fc8707196501ae07e806b17b60bc4147406b80d6089405782fc822708cc56340fd81fa01b40168113195503f6089806d14d201b408980fd02c200240d78b1d00da07da0d7c1af00da044c0b08abb01fa29ec18497cb04e62aba0d7c0fd022605840368009062609cc11e40fd80d6044c0b080fd033700b40a8c18d2ee503f60c683ed02a603f419f850f051a0544287806d15762a2c1628a2c82a31cdc189815080af04cc02b931c82c30584036811302ed05ee4748009134105de1708c6882c3044c03584d70ba20bc415d802d00da063407e95291aa60acc0e783251dea0cac0998c6b2026066c48f415180da321c3fe88bf1d961dfc64886570499046e20e8cdc8227046c0168161023600b40898c708237054428481af0235))))) (q (q (q (ReplayFast.packedGroup 6 0x35406680630e3a31f4214922882b700445888031099603ec2608120829711d4b69805081f714dc008803101f6052c0ad915303fa482caf396472d0a196a0a5c0fb0296056e659803109961b1c09084bf18f5052e01891531e72031438795e722f2482c008851f0a66155418193d9174e052c0a9c18d1fc225ec0a3414b8d8600c40fe8ba70a3e00440a1890f031a3f840288de504f64a5c44a815f012a36220a1c0110a1614dc9798b0d116e479c29c8b03288606940e182bc8243473c145853c82375d746d34111a5ce32da084c18d02aa177c147810d060622ec30a817081c34334429406b818a14cc0ef870f1eb6135c90595e72c8e46e49ff86690d3e1a8c0d78110806301ac0ef80310212038419f410980d600c4084411189ae3aa40c68d53049a03f4b1e82970c010426008853701f63d6c334920b2c8e063407e82bd03be448207ed6b101b2051a07dc01102a101ae19f803100d642d442f8d5522de03340c694071e3e043414385df16b503866aa948925ea305a035c0cd006201ac07080110a6e03ec57082130506158a07dc2f5000103860ab833f00221ee40708b5315fa063408a8f351e124d0456e80a1082a5d82070c4b90022142cb0392f3116e479c426853b0a722e6420a842115e20d2c6ab8af480d701ac01880c50a6e482c26b8dcb2bce4f6407080c522f206347f095cd1aa6051c000814f1ede458c99f87671f2e04c477a951f1c65038603580c522f214dc38085730ad615c433b818d1fc2354c000814f049a04c4b1e96ce81ab0bbc6594031831a00c2035c06b067e03549738d5518310356035833f00223554576406b831a00b400883250671017608a935280af159c2b6867524f9008e21195028023008c004895b00ae060402e813703561e6c008405d8302054c008c3ed00d6015c02e8011004600246338181026e130401181830b7a0584b45406b8302015c02e80110e32008c0998009171e2f2c11e901300d646c4b2186fd1fc501ae0c0813300ae2e3c8098023047a00245e583bf0dca112402e801102ae03540358f0901425d84070406b80221c6402b8023001201ac61540e18c7a4bb4a98952e81ab1c64b218fc880bb0604018401187da04cc0c091c100ae008c004801104e604dc0d5805d135222f202ec18100ae008c0088273026e06ac099954f0996042402e80d5066a008c18e405d8012256a008c0230012038407e8c6d0302015c09b81ab0046002426b801100ba319c01180090b7a4d4c630405d83020024086811501f6266c3be401189ae060409b81ab004604cc29a83bf08922e3c372823d022a3b5400881110e1e3d6c02e90ba822300440c080e9063a13cc27e815b01aa547c9b040fd81c2008c0048c0681c3008c004811b01c203f46618ce726a6334207ec0fd02224d4c4ce83408223265c4ca8c6a81c300b409981812382015c0118b8f0222135c86291c72f8604840a78d53039656dc0a180e902f2580490e819d01c1050e0c08133218a135c6a981cb001213cc27f921918d606740e889188237008c0048181026604348e38c6c8223008c0048cc30302015c0998449171e2f2c809806b042633ec7ed91b30235015e1f68169004604cc0c091c10286002461289a51346015c0ab8537029622f4011800919821c644b5967b1e12045466780a12682148c088416987da05a20c1c00918c905a602b8143026606048e08719004600240b4896b12ba256c45e41698012008c28581610a7231820b0c00910be173c9508c06829708cc0004143805a03de29b800081a3068c0ce827e80af008c0048c6d01a2015c3a2810280bb04cc0c091c10b5e01740bc815b24961df4a8f8945080203da087c53908521714bae4103830204cc862870f09ae0fb439891791b0d015e011800912b6008c004805719f633cc28592e9118a479c29c83ed1985015e06880230012040c02b40e98302446202bc4d7030204cc9df814b00ee03a418e805681d300941a29561025103460118233200d008e9a88022814f52547904023807e077c29b8023058a029c65a8c19299232da053c50b19260c4c60a8cb31aaa04e2011c1df030604cc48182c5218a008a037c06f099622f40a585690ae60de438b819a8047568c03b806f07da060c09b832b0a6a135c8bd91351d521744b9781d1049a0de4087819b0046056c08e8bb908224214356852526bd00fe066832b0266060c8e080e9014e00fc285853701a25f1c31c807d27ba082c25b84cb021a005ca3487bd009623e4a45815b0ab215940bc81c50dfe037417a8e911a1e114c29d80ff02d2217a00bc00b002e23e2068c0d106aa029a068c03f07da17e407480d12b463bc40f98f0b07f62dea068c0e90306051c5c5833d252203445ab40e9830648dc05340b18d024092053c2c5007e060c09980a700fa01fc07480b081f704cc29a815b021605e414d80dd0aca1af40d740e980fa01fc2fc806f039601dc19581330306470429a833d01d2050c0b0819d048e070cb9684110ab2157407d871701ba06ba0b0d1e5021a01f403f85f900de072c0f9810f023a1bf41568298821f01f40998915030903a60c1833b060604cc0a584cb067e1bf407494c102165cb2074c1f3056e2da45b388af16c902c62fc824d202641bca8b8b58814f060c099850b07da053c0a384b7099604348f2833f0162) (ReplayFast.packedGroup 6 0x14cc5cf80c5067a1e2408b807912ce5cbc19986fd08e211bc08e8d532776555c203405394da298453184c129aa598a017c053002e037c0ef8ca9005e005c0c681092a52526c18184d71aa6174402980df00b64d4409b83ed22f6240c1bc819b0e0a32146558c770392324202dc02f002e014c06f8151173e25cc0354053802e00bc0ef818d01fa018c0298a24805f03ec017801d00b500be00b81df26a2037c01780fb02b601dc75440fb80b6005c0ef806280b7016c06fc1930519016e02d8a6880ef014c804823b04923f5c15c806f84b63eba02dc0ff03ea063400b80770996016ca4d80fb0649016e26581f5031a005c0ef88d500b614d409b8133277e4544037405b805e016c0a1407781fe048400b81df03ea063419f80df01862e3cbaa916b25e200bc03b87bd2efe07ca07fcea9002e077c2999351005e016c07f833f08b6132cb53805320123ebc11d924681ff016c00b818d021207d40ef84630dfa0d84525846320b2413436b8ab481f704dc099832b277e47040374023959629745648a931542142493890d10045037e23180fb01be06dc5278a5926f2294206fc0df01fe04445478423153903fe25c815f0da62a4448e8a9e81bf2a4c550832d1239016e52582db14d900fe96a8030802f5c1406f805b002e00fc5378ea9002e016c01f802d1496142400b805b007e0fb409080ff2386289453880cd050e197c0b440ff94e205e4536405b80b6037e00b8ea900da0a44534405b80c629bc7548063005a292c00b832500c6063406f84d700b643140958ea9002e03fc39e818d019a5d441238d89019228340ac81750faa231c9168a7080b73aa400b806300da033402d802e81ff04e4538405b8a120484143900914e2016c32f81e5021e37ec03f8a6081bf018c0fa821314d9014e0e895a32521005e754802d018a063400b93d909ae372c90595e7240a354c1058fe1028e053c258813121c2037c44a80fd2da2014c1d09225086e094c0d586770ade58f206fc4d7029e04c40a38d53005a01b42f797510492091c0da96cf01fe03d409484531f96037a00bc1f5031a3aa401681d70bbe01f4b5c8277048e02e4a34801b002d075e0fa8ea9005a01b42fc9529063200bc10d815b201241540f181fb03ad086e754802d00c629b4109821a84ef07d40c6802d018a01f46c48cbf0f124f9c8799179041909ce1438bf484e32efc4524241886e57b210dc0631495084e53780cd14c21424164420b8e2246a20fec5212ca105f631f876f12b21ab402c92590d6205f42f586110d3507a6098829e83b7132c88b950b2d0a4a7a0ecd4e50445075e7d795a31c09072e71e829526a5071e1e295f882b7056c65341b794b600c462841a58d1a40420c2c5d9278501c603885be830746145364179acce49320b8d0fb062e4b04af04169821e298207ec4d701fa1cac3969641197d05861488f2e82bf0b6c922402f975a018c017415b85b630420a9cfeb204e096c7dc414b8a0e46da0a4c55b036e0aea0a1ca6914da1304a6a8143250e29ba0a1ca5d14165acc527413d8022007209cc315141904861898a7080b73e7c43395a900b63f1480d82771d2504463cb8ac681f7288c5168a31145659ec514404d822203ec0ed804c822303ec6f481d71be103ee6ff81db1ed103565d580111461018e031801102222c42031c18d01aa017c07d85cd0222048464580310a1613042658c7d0622108c09e92690a7604ac08688610c7205244128b7900c6171cb9040d581f6017c088818d0242142c435885f22de322c8e491e317b604340fa85df01aa4aaa090c11100be32ca088c1210e7a044402f80fb0022149c09c84c129920464b9d853d15e6187442e885f10c2043457c916f104a52141e583c30792090424385cd0bbe2bc44e18acc82730484088805f01f600c4265801115f62cdc39e81571ff25db45a78aeb0b9a2cb425f8023084614f48e7885d10be425c08686c3055e1fec8b786190bbe11ec1769485222e561a090c0fb006204842608bf90a7a1b0c0868ecd0502449c88641218e7a055c088805f01f6004459b976d16de2baa088c11100be03ec018846300220484b9d94c90e963e42090c73d02aa00c42318c892eda2f640fa831118f63e44011411181f600b4018812509960634893913f067644341818ecd0d86044202fc01100be2c4402f80310202454c06293d90cae1c3c07d8139173e4ffc09091b910ca274a09cc0310202454c79c8303018a579c6e5917902a5017e08080fb0e7a055c0189153018a3ce4181870f0992116c00881392416579c6e586c322f24bcc02f88ad0ff620e4175821102862e7c9ff81212372241448383f91201050e01887bf028504e601891531e720c0c264873f02234bcc8e7860d115904060808111020200445884101802214dc09c867f113606340809120827303ec09c92e7191a3fe4066413980222c4c018846303b204e2090c127241504260618641089245ac13882e32ec2445c14b40fb806203ec38c84cb0982147c285815702b64b9cb04812110be45bc0c68109089232dc8f18165021a3cbc05085df08ee0934baa86411f110426260960910c22094419885f22de00c426581210e32142c084814b019a31f42e0842923c60434a054109831a1304b048861104a20cc42e90fb0e3200c428f9289024a042484a86c3229e)) (q (ReplayFast.packedGroup 6 0x6e608851d2a6645fc268818f26fa40dc9278547258a105421d80fb0012297452c8a4f14a62944a198a568027235400980210a420d142658477021a006c018801111f9006e01280310036130400b803f004206ac1a288bb014202ac5e989648063006c00980210a4200943eb953313f21c1c00b87f9007d00960a888d480430084018800911e100860188009004a0d1c0d5834906d20cac010801b002600e447a88cb061e4dd4991817a806300947f380c90dda195c1a381ab06920da41958021003626c44d988ff27160c5c46287d30c122362012c0250042006c01c856d0ace157c32580570be200c44c989b1132e48cc4d240318012157c02b80250ada192c47588f111be18740184057802600e412081aa8063006c01c85670abe17c4a9f90a2804b00e48018012804300840128017007e15b42af86532a7600c44f888e9139a188c0558e788063004c1a2806d1bce04da010c025002e004c0d583450ada0d1c2af851f004224fc02c960b0c9a23a41da8160804b018c46a4021802606ac1a283490ada157c28f8138803700e44c3401380263d3c0d5401380ae00e40d58349006204a40ad8013136226b44ce89970d9a24744c9801b035a05e200dc0570062004c4d88039135a2674366815b132e15c42af86f90ada192c90989a48027002402b88f101ba056c094801317fe320a009c0dd0012004c0af812902ce130493e84150a76217c8ce92848027004c0d5866d00ae00e432b80dd001204a40b385710abe1be41a2815f11ea42441cd830d038d004e09480dd098200240ad80130cae006c46f88eb05122d2c34c401b80120452009c00900ae23c4094816701ba002400980250042006c99084c124fa10543e6853a81bb056c094803900ae278450089d1097203747ac89fa81bb04a401c89e1007206ac3768fe701ba2e7c32b890d235e280a0b3c0570a0a14244f1415b877e056c0af81290062015c01c80090dca26c436689ac82bf015c01c8013004a008400d88f111de1b34990415b807200c402b85710abe1be41199074825305ec018c03111a9045602b88f08063005c01f8057006227c401c89ef114e0cfc2b8855f0df2004c012815b005a04a44a981c5254204544248eb302ce22cc11c875482b7015c018803913de229c2b8855f0df241d202bc03902e62354004805713de00c44d6405791aa00240b9815f02b6015c0bd88ff136621ac0aa885d21f62efcaf089a501923f9a02bc8d502e6056c00b803f0062077c02b89eb007206ac2b685670abe10c421b89cd0c9e54ec2f895390c4202ac73a417382b6300c21c81aa82bf0cac0adc8d50ada157c0a8801702ea08745cf864f2a76056a0a8c00912b9016607880e300b100e60b98017004205442b6855f0072193ca9d815e807305cc00b815103560d142b685670abe10c402c927d0cea05d432683e901c600e20bac5230fad05ce0a881ab02e610c40ba936b054105d60d58173086249f40a8856d0ace016433a80c9068e31140bd8175134a236447f96012b9604ac4c9842911ed05d60d581730862054400488eb051205ec81384292e8105ce0a881ab068a05cc0bd81750ea2257400488eb11be59ac2138289203e409c1a6843711b505e64d988d91362004497288fe82eb157c0a8856d0c96257400488eb11be23c4144861d206105ce0a881ab0ada157c036843b26d6016493e864b268a038ca74810082a305cc5cf832b02a225720b9c00911a905a64ac803e8073005c01f801b004a008400995b7007215b42af8b9f0c9a3d120afc21f02b7005c01f80130abe0404719802d0389053e00b824c828703144024139a77a0f9c217864c826f15b4010821f015d043e26b93e482032b7c12a803e81a3091499a40af84ae54bc01f405f815e0c3c85b403f827228e40048bcb007e017c01884c908b604dc1a281010dd21484087802d25d658646f5840901a212ac88a9210821f28e40048bcb006200fc02f81010022043c24b8a3680bf00c4294805e826f043c51c8009179604dc0188bd4826f04dc09cc10f17a904de01f9561026e28e2087c06d021d00fe0a1803f1472061c09c8bd4828704e43a8937117a904e651c801115c22f6451c8009179600c426584c12c12217c8b7885d21f619c209bc00900c62f2a01fc137147200245e58bd5007e018a09bc02d021f28e4004810f1e5d045e18a835f2701044698690bf02e5043e0c88bca80b7016c0354109999a002454c40ff80122a5207ec99f0022235a07dcc1b184a30ac60f832f184d02c65688009141101de03b902120521a0c815407780ee1a34343902e80ef02c4811406ba1261a2c34890a080b71a24349909880a70b5c16c8a30805f1cdc1fa402384623f3a00bcb6f00b6005c06f801d14d1005e0c68017005e01f449e81df00a630ec65f93ed03ea23842ef810d00b6018c0118a4f14b62344528806b26a60c0c18a833f1372282a035ca59149e297452884c10e0e1cdcb314053802e077c031802f031a01f465f93ed03ea238449e805b0046014c5638a91153e23c426087070a0e59ec211833f29d61e6c50f4053802e077c017818d00fa32fc9f6893d03ea018c02d802311aa014c0908017005e063403e8cbf27da23842ef810d141a060c3cd833e80a7008c39b8509062a014a02dc017005e063403e8cbf27da238449e85df03be) (q (ReplayFast.packedGroup 6 0xbb60048a6c854f0a940068d9305a600b4167827b00420bb411b82a685db0a2401042a79cba0a9c71242eb9c9a08ac73c42e99c5e3d1411b8f1e85a70b4c3b3823885a70a94006976f005a0b3c72241fd8b4e07f2160cc690022297a09bc2bb01f1043e3b692950a420b4a06cc58d2319002e00b82330dce1ba4016972501ca1b0c01082c12d6203640e1810f0016567c18d8d95026e3fdc80082a71d7904de06e802105d204dc70081e11f510ba603682e905d612e40bb42ebaa560082174c06d12350b06016972505810376010812d01ba00248c78b808583005c18d8d9520921c6c010425dad6203640a641e9805a5c920e9d1e503d2471a053c0a71e4d065e342909c81cb005c0728232813f027c747825d1d35039600b803f00fa135c07f802d00561ba43b487610dce5c9418d8d9501ca06140cb946903a6371c6e2823b041a1c9c2f782c10c1e14041db83bb035e009a160c02d00423bac81f8ee91dad09261be857b13f9082e5698020805f2a0c5408a7514f600bc53b41f580c253ea0dad4c3215905960048b6a825b282402f8a2681ff053c1248021005a1d9c0b040b5806a005c1a98465103e1edc05a80090dca338a067c67f084e108407f80ce81bb01b456b805f1705033e41084211991017e160815900be03340048327046208cca66973d0a0e29941648a6280bf017c0b5832706360b040048021005608cc8ae81b52dfa29b453387051005017e160800900be299cac88a7080bf017c193802b09ca08ca029c00900a5032e036817680bf0024193802100da05dc538805f14d901a608e8026804300b4036806901ba008203bc1ad09f62012034c0dd00d201da054c011149901a6175802d03ea30ac119816b034e0bac0168311149a01a461386570152471430440a985d600b41888a4d0a1608cc1188069184e07d461581590982252c4a780d3019e032c60f89df0592006c60e84272a1a26f442e885f10c604b43fd916f1116059405487990fda0d6412f96e102361fc460d41f585d600b40fa406985d6037401682e900d230ac0fad2e7149901a617482eb01ba00b4188870f03ea053c3a293db149a245c26b8069021a082c2dd89211b0d07d617580dd005a08cc387802b27b64c9c6ee81f50cae307c60e83f7183501de03b801105d600b452642e980ee004417442eb80120ba60168a4a80ef03740168aef0012282a035c69d1f02150202dc07700b61a3c035416394fe2a040b18a82844b397471282af1cf5051ebb4825080f308940a3403f80f200fa009c013007d05f60be803e85cb089426c4149829200fa171cd03007d0b86a5f803e817b02f401f4017802e00fa0ddc1bb007d0b7e1128d9e85b7089432e42d7927a00fa109c213007d0b5659e803e811b089404642d3844a189200fc225003d036e11280da85a308943c242cf844a4072166c2251c910b265c6803e858b089488841e383c600fa15dc2252c410ae68b5803e854b08948ee42a1844a4ee214cc22526550a5e1129446852b0894b634293844a5a22148c22510b506ae0d5803e851f08946d2428d844a56ba145c22527090a261128ffc85030894a7a427b844a52c213bc2250b690966112886c84af0894872417382e600fa12ac633007d0926124803e8497092c01f41c5844a0712123c247007d08fe11f803e847708ec01f4219843200fa0d9c1b3007d06f611281bc84a708943284251844a194a063c225018d093e12c803e849b094c01f42458c7600fa120c24f007d08f6112864c847308941264231844a08f205cc0b9007d02fe05f803e843f192401f40c3818600fa0a3d4b10b36367c0a3411782b2045a0fec61102cd004e00981fc817b004c05e4029802600a20cbc013032d00de0098036843b004ca8941278026049a10dc0130f81084e0098bb8823f004c08f41fb80263fb20fac01312810666009819883cb004c47c41e380265402089c0130225077e009863083af004c9f541c980265eba039c01300e5071e0098636836f004c91d41b580262e8a0d5c0132c79066e00993cc8327004cb024191802653f20c3c0130bcd060e00988b082f7004c5dd4179802645c20bac013240105ce009864482cf004c2ba40278026009a0b1c50f2db900960128017049a3aa20b0c2ad23ca0ada0afc2db18d9056e0668c6f0c3a318a0a8cb170012284a0a7c14f046504e685782ac826f297c16b8a24825336dc6cd82a51b69045608a8129054e058c75b41299d6a390a08ace21045608c41538e4e81f7391408a82a701f504567fd8e5b04523f4207dce211d71037600b803f06ba0932031c63f007d00ae015806312b502aea55803e80c70024469405783420674b5194b5007d00e61288f57007d00ae01c802b002e0d7401f4039829e00ae00b866f007d006e00d8af900ae31340368a57001230949548f610056005c01f8c57186e585c3288623178a3f7a00dc03914ae055400b803f0036316402b8c4d2a6606445b1977b2c163d8462b8503082a311c61b86230e6e1154055934d1e9e310200dc03900ae31343398c2f2c16311c0c994cf186e005c01f806318aa015c6268a570156006c7a78c5710223102031c057189a295c0048f031849015e02b803880b31564a834057804a018c52b4039984a002452b4031a0123f5c1159056804b063400b8d91007d0086611800914a9) (ReplayFast.packedGroup 6 0x5c02281d50d520374b3280b281f703a407f80f78d52033406ec0dd214a428c342902c806700cc0da40e9804a08c2072c6b10d5a0b540fe40e1804200b40b040dd8eba40c4340868f2065007600e800b00a70024029401d8012411c02980f7003a01640bb405380a6301a05bc0b70201032e305823c818b012c80b407bafa213dc9bd400b804a002c062807b005a06040e940c58196009403d802d005603140a7800b1216040a065c02509ae00ac00580e903260414085400b80f608c4005407b80f6135c016802124121cac8b4870d01963d8c09c40cb804200b40a6964105360aaa03dc4d70042032c03d872b22d2053410282b680f7053c065802501ba08c407280ff00f650040c284d7005a00ac3b481790ec21b9c36e80e10216009c0ae83bb0432185c105819900c90386016829a81bb032c010802d279204cc09880e5053e03ec56940cb89ae037403e80cb0e4e083c07d8e1501c9032e016872b0bde00ac06e870d030a053c2f281df02f627644a2819b0e1e4e9c03e8cbf031a42bc257802100da470c06580eb08a6211c308933f064656141318f248197033403680e1022a017c43f80ca81c3561418f907c81bb053c03e944309ae1cb4173956101ba06341188e1500150376016894509ae4efc07280fb28d1036637186f302cd028e05186910349028e834868f201d027615f927680e7135c099825c80c3116c8614045805600840e28159058604a40228061013a04ec0a080a308b611cc08e8123294e03648a3844f00e5028e00b81c502b2028c04e813f008a1b0c94880dc813b00840e281d902b101860a781590ec203fc01081c5058604a43b4802d00c1011601081c5029e056416181290ec21da407f802d008a0186006972f02a101160108017029e07140ac82c3014607d409f82070b5a050409d81290ec21da42c6802b0be6011422d86e300d2059c030860f063612d43c68716808b0714051814f0be600840ac82c303ea050409d81290ec21da42c680ff005a1bfca72845f0d6a140425a8045013a0932022c13f008a030c07180f1077a101407086ad217107d601081d98586029a051c021038a053c0ac82c303b207dc09487690ec242cc01580a303ea01a2051c0a3043601f4103421b838a07640fb814f02b21da401082c302521d84016951f020a140405190b304065394015821b09aa050485c82d702260ef210dc2031c29028e03680170022028a0ecc1e9004207140a78159058600b409487610ed203fc01581f504363b0c0ec421b88b6054403441f5805a0714015821b128907a607f824c802300440bb4159838a053c01082ad005a03fc85786bf0eda14841858ec30ad6088c126415782ae05645074069824601a20e2c021056e07a4105417f808e16440e24151a166026c126413d83ea12d208ac17f084e054206ac21d14bd021e09e811501aa209c51a401b8122006a025cee1044a08dc11490711fe6008407d90ab055e012c69c8086855f08dc838802d01f642ac01082291fe607142ae971720860aa482b42259dc20bac735802d004203ec73d8225038a1574b8b8e5d05523982112c021009634e4112426184c2248c00d409b813643c214ec00918d9061626b8184853306740d0803884ff0f7412942398b3e002416d41898a9e107c11c4111862e04420bac92304c202420afc4fb2abe05d208bc27f0121014e029815f16d5045608a8b8281bf2e1c5c4811715a1021e82182af1db90196b20873080b32e7406f84cf1e7a3db48bf922510f61c3c03683912bf606245af90e909e24f6434b80590e0206f43988065010e4f7c0d941bd837a0a92119c83f07fd06f630886050071021e79e806d27b2225444c80870ab60a9205ec85d054d02de30886a880eb02dc03a82f1222d01d60de845b016e4f1c0ce8dc1005a0a6412380ff00ea3cfc106407589ee1184276839500ea02f41f541bd816e07fc0278b6105e25cba05bc2f10466010405b8083037902de16982332c820a7411d8da31dde377c1bd80b6853b08ccb20845f08b6129424c829d0b363a9a14ec23300820a74041969a853b13e427687751bbe005c24c82332c82116c252872905e6118422f829d057908ce6ef82f8816f03fc00b802108be1184119829d0ea20bbc17a82f70c0602da17cc4a721bd0bde6bc8d7d055e35ea17acd851ba20abc6d942ef9b92360c1578db0857b0bbc15e42f3af7a374a169c4a309320bcc1d28591052e0b4a179c4a309325904077839e85e300b46e042ef9b0236f41578dae85a7091c6e042cd8c16165c1284281857a2932054c34b26cd024615e809101523cf461140a9857a02440548aef062229349738c2b1e62309c435885d21f651340698c1f13be30a40e0cbff1f2102a604882bd015102460e080170042024416693df293a3eca048c017004232c400b80210072093c0788091050107060108f2e8053201427d866d10ae102c0e08028857b002452542a78a0e5ea2074c02501d10a96a6c8038843b0b641764191805606420fec1a103f9068e0d186b902cd079601581e483ab075415e402980520872120cfb30481044606986630221093e71a824e84b3529c89b423995220024662416382c6249208ac011144d03ee11c8115054a003401682cf004209ec3b382592e1e03ea08ac2a70c320b4c01682cf004209ec2cd82590229)))) (q (q (ReplayFast.packedGroup 6 0x946704205804a31920e1c02519b106960128a7a82d3009452f4115804a2a0a07fc025180d037e0128b00816f03fc08a822701bd022614880628077022431683e1007606d2044c089001500e613b80388113022401c83db04ee1ab2044c3db01121ab2048c1bd03e901d622d80750f79003e05b806300421b9c0b4809103365ac40e1800f034902de01580630bd602dc0fd40fd804a03f20fbc3a30305020e04181828223044427381f683eb0bb40fa41fd82aa142c1eb816d090a124ca37853a83ef034c088838d08da138c3e88491046507d60128c6c83e707cc0b241e9883e0dac2e084c30e062274330883d10722094444838522960d2c30c82e283cb160400041df8366078c01c41dd804a0b020e4c02525520b020e0c165035f0a140374183830600946304159806a03741e38158830700245304037830600da0a1c1c110d5049e28e92c480e71a940084065820e03fc1bf814e80a73eec1c08fb480230564008837f006900de01584d70e1e14cc04881431eb619a433291b927c21cb42f581c90d3e049c3968053035e00dc569951f033500de3968073006e5a1403295bb01f105960128165144907660128320814b009405241d585b202d20e9c0a10335030e053805f80de030c02f4141852206d2040c14121d604ec2d9400380060202051c003014502de00180b6839f000c14c4175800605d20e3c00304c1071600187ca8157000c05540578006015a009c003002505f6001817c8293000c0a441bf80060b820dec003056506d60018fb2834b000c0e74101800604020d1c0030441066e001824e8333000c8d8419380062f8a0c6c0030549061600182408303000c7324179800636ea0b7c0030ee105860018e6282bb000c74f41598006419a0a8c0031fb1053e001900c827f000c6dc413980061dd2097c0030ee504b600190148253000c836412380063e1208bc0031ef904560018de28073000c01c410f800635d2086c0032021042e0018f5e820f000c807410580063c52081c0031ca503fe0018df881f7000c75040e98006386a070c0031fb5037e0018df281bb000c73540d9800641ba062c2370095030e11a804a816b000c82340b3800616aa04bc003012d02be01880ae8163000c83940af8006087c06180ae8003000c00040a7800632c204ec00325c1022600180c500ce4f7a043c06f000600440f08fb080df000c80b406d80063ec2030c0030379017e0018f8680a716340d1404b800641c2022c0030a42035c24d81dd05ca366201ac00320d500c60019516805b000c6ed402380064f7a010c0030edd007600194a1022d005e0018f2e8023000c707400b818a000e005801101d2005c01080d515b6000a008c0e9002e000c03680108007002c0018a0d01d2005c02f8a5f000703a400b806d001231a400480e9002e2c0400e802110d6217c2e792a1001203a400b8c67098232f4086815501d2005c435885d21f6000c26580231b2a05ba011c12b0299007607480170539000e0018023027e03a400e803d004200b405c81e5020e029a011c01d000600840768eaa803b000c022802d048e52740188003048e00b4a4e82cf003a59040228021056a012c01a802304563fba01ac02d0006527412382cf004a008476080350511012e0108003048e00b4a4e82cf003a0ad415480251dba410c01ac243020e432408740238042000c123802d293a0b3c00e82b505520a5c2ad8559004a0114015822b0d1e3aec7e98243020e432404e81c70199000e0018045005a393401a80411cb2096c71f81ff2d0a39ec011804a806b000c73080211c720ac47128023827e38ba00ec0451fea42ac11590348007000c0508045045a000c050804503d1000e0598089005a021c88b80412d0a0284011964100da000c09f801d001600d4030814500a601bc23d868f079640d405a8ec080a7008485382b51db500d6059801d0c06000c0448041005a021c0e18577222e0284011801700a6018200ec0a10082008c001813f005a021cb4280ff004242ac0588edc800702cc01696410142010401180ff010e445c0e18577003a3c7c7a28f431e6e180c34780350796000a00ec087014201040118017005a007403040b3808a00b402080872d0a3fd405080211e1e04fc75d80b1856a0182043c04503fe021c7e78f9b04ca3a3c0738f0e810f07fc0438fa704de3a6c0738f1e804700b41498022810f096c0ff825f1d16039c77c4053808200b4b428053027e01bc01a83cb2216189a037c02121220ad476c4061808a00b48048fd7045203fc126804100c2070c2ac825b2b4a3eba030c1ff00dd012e0108e231c49008e022804b2062008c72c40458162021c030800b01d208ec02281f32b0603ea058c08700c203a411d9290810f002c074823b008a040a030c061001603a400b8211010e037c004812c810f03a400b806d00160184010802d010d018603080b3026606040df406181c201842ac80d901ba03a411d810503e602c2082c0e101ba03a411d820881c30374059867b002a040cac0406180c203a411d80e080c303a40a780b30cf61d14299800b047603fc016876900c20542058c00b01d2005c01080b1025a017c0aa8b872a462e02081c0e9047604ba06ec00b01d208ec02240d9816618440a780e901fe00ac06c96aa8167053c3a280e90f121c54005823b01fe) (q (ReplayFast.packedGroup 6 0x2c1648211084e009c0b28023050e195c08d4027836600fc0e588530305008eae181f525aa19fc4b5816b044a144425e80090016582442e885f10c243ec2e788250c1250c406480d30926125410282c9219608440c194d10399008606981fc8027002c009401f8042013c03a93c7221a16747b5801f004611f437192c325aa076c263819d0016053438484ad0262009c01881ab020100c6005809b043206440c3820d0b6203da011c06f08fa1b8c0ce800b02e6131c96a81db04aa061c3af8063029a08340998eb10b62076411580cd20fe1a24840401fa78e4b54027859d1ed6076c8868075033a1e8c011801f006a04e200fc13b09ea1d2400f8030806b008c09d87a3278e4b54027859d1ed6076c88684c700ea06740058035072643ac009816f09ea16ca01ad3c7033a1674005803500c6092c011813b023a013c88680750042033407c81d70076373c00584c704b2004a01ac18f004500c6040817a80474f1c96a804f0b3a3dac0ed910d098e01c40ce93c700d21e8c96a804f0b3a3dac0ed910d004243742568023006203d404a8098806332fc89d81f5033a1d243a3818724e5008e9e3819d00d2002c05c40218086008403f93468043008403f92a4801700c400580ed0005002e0a0800b004600d40cb80bb008d00c601e803100f2017a01ece2b0063024401880bb058a00c43218003011202ba018c091000600f40688030812302441744079806a0a5409c827b27ba01e2048c291241d022603e82de80af428c7098381211d011e12b812e806b011c290852301864f1c01a8057011202440c1809306fa0584062814e8127043406281808123148c01a804700ae000c277851d01120ba4073841526f600ec046c6b1019902260238523032d015e061828f0005011e06187650a4600d402381b52a86003c0fa8089036a105409b40478186165c3b28523006a14742778047011a015c00781f50006022614781bc80af105406682a1081e00ea01ac03500ae02840054057806a02842918765000608bc2cb828f036a0b7caa193a7012100d606e800301de00d2014c04b02d6060c015879510ba43ec41c802900ae058c08a80d3083a0dac3c183fd0c12086c135827504f2112474a8fc72ae23e8202bc02b006e07d47568135041500de38780372c8e55bc0ce92ad02c900a6025843d00ae07d4110821d0051015e0258221014a0224b6a80e300ae024a044c1690056060c3ca885d21f605ac04480c9014f0894304408989f619b40b4802b10e212bc3c883030285012e0158509062e05ac0ab9592805b3cf4066402b94de002410f400f814e003c01580890dd20b1c0c193f3009617aca2f835701de00b2025c00f0dd65b2c0b2929100c2012a053c02b01121bac06182cf001500ae015862b03f5022601080630186029c0da80890041029ea4e93f717c1028e26a8182812719b4a828223087a1ab42c5815e811f083c032c1f102c9014e506800901bd012e07786ac809308240f9404581f6375a01cc0531be1007e0c386bb072d000e09f8039000601241f082170b2a0d9c263801f018e03440478093008a012c03284a906e20e3c0a380d702b9011612982d102f60112032c13f0072000c10b8367098e012c4e5896d051a029a025c13f0072000c22782168007000c000403b819e042420d81c300122a92001c03b007204fc03280a30006162c058825301960f8c02592c5030502c6032803b007204fc05882d1228a02ba058c0a326d600e401d817900064b14b7840a380ca00ec0668039027e03c41ee844d04fe4694168818303ea5bc42e0914503250196297803b007204fc0ce80470b2e019407883dd089a09fc8d282d12ef2031c0c1817902f60d8c08790b280cb04fc01c8be10076033400180a30bb6169c0c180b100c9028e001803b0072028c26684cf2de1028e01c803b1eda4e54129404b80ca02dc0d180e106fe089c08b403b807204fc0398183089e08ec0614039809604fc0a8803b0462033409680a30b4e08e406080bb0482163cbbf83df21f2036c0bf803881b7012c051812d0b4e187c0e7811f0de2036c11e81890506041a120c151046200440c1423180760544118804a847b05ec94a4231800210fc2669395046100ee0a8813f047200ec00880c3030608ee00194bd051905460a88449047304fc0cbc0c32a82008a0a8c13f01e2012c00094cf06e6147411840e182a20dfc070413f827e002a0bcc51d000105765a48250828f13c4303817b028d04fe0da815d026d043e087813f070205e20aec15d0002111caa1822e82bb065c11c844f02ba060c061910d00e508e607c828b0d5d065e2c5860b057603e43529779088e0002058c0350d1602c20aec3d90d4a11040e28182805b521c01640fb81f60e040ae412d832e1a44341812c832f065c0834237820e04341be814e80e701cc0e240038746000a11ac44f030508ce99b8182840f20e420c80d32ed64d0c4a683f282c72ab400482068007000c0c14025804a058a0abc02502ad035601280d48463009411c4189804a0622116c025050100be012802e819f0094067415b804a056a056c02501590426012810882ef00940bb41a7804a069a115c0252b0908a601283ee844b00946ca4223804a22aa110c02518e1087e0128c6e843b00944ad421b804a3352108c02518c5082e0128a76840f) (ReplayFast.packedGroup 6 0x340428039054600cc00e857d001e040c13680e8803b042c03c826d04ce3a1c70b8e81225e01d4023801d0f463a12019c089054600cc02b80451ecd015e0f7857d001e395a019c07902ca020c00281230afa00cc736837d1ce101160fc81ef1eed00e615180390106059402b804520563e3c0f5905280af3a2474b81eb1d3900e603c800500720434136812880733a247528e1d0b12003a011c02300710116136902c807703c40cd4039811e08fc07b40238112184433d94e902ce02e42d880f900760084036804500ae00e4132802281330844110814b00c5016602c80cc80e701cc066409583be0332049c0e50199007600e80cc8123084c066403f807e0332021c0430199002e00580cc81170524066408983760332040c911019901fe92c80cc80f7078c06640778d460332036c6a1019901a634f80cc80cb199c066405f8bd6033202ac6690199014e2ea80cc809f1ab4066403d848a033201bc6a5019900d60ff809c804740b480f8e5900aa37fa00cc019004500b635780cc804f00b406640218042009c01b8035000e0192013c021006a001c01b820e8043001c00b80f1033600840069695030900862ca8068803f08fc04e4007800240dc00080070002007c88b859d009e001401e80210f46009c39581f4804f007c88b859d009e00f4002800100421e8c0de40218106017c0a684b30e6201dc0d4401f80f24f1c43e81f5003e00ac0d98165004216740278005004e01b4029812502660532036c0792a8a06cc0368164804301e40d98165278e049489e81f500420b74037405380de05dcb9d8869247e5d1c0294021a78e14642ce804f000a001c01080cd0b86415203cd037000101b6ad1806d01b2079c05a400f801e06c2019c00f00650096007802480ef003c06a4075801e0922017c00f005d0156007805480e3003c090406f801e05a2035c00f157d00f605184cb007901a61ec800480c7003c0d2405f801e08b2018c0310199016e02d805d8d560332014c1bf01f1008e0148022804300841194059846a07da01dc2350199008e011803a80a3041407982368017002c0be404b859a08fa023c175038d010e00580aa807f002c031403d86f60d9201dc39f030500de1c98182806b0e540c140318bda060a016c5d3030500a62eb8182804f131c0c1402386e2060a00cc4d303050026108800914c5003e00c8f3d001d00862258182801f00d400c8155001e002410e81770a16008c110803703ea21ac42e885f040e08440cc802b005201fc028800312be02a415c401980420332007c021019a009c0c180091e7a00b41028009042a00d40b5815503b205dc110850b25ca0c5c015800f03ea546442e80192c9205c40dc8780805b3cf40138183005a00c401ac00903ba014a018c1ad09ee34dc064807703ea10d426a8009043a05dc9b1812b260a1c4c0db8962804f009c0bb8031006a0dec0f280210012033410280530cda00240d38028806b00241104031804e00b401080cd0062002407e81128063014c3bc81d902ee0c5c0aa8021019a002425f804b2c12002c164885d042210f40b8845c805b00241024027804200b2011c6630221008600480210442008c0bb81dd0076014c1088bbf0179008e0108031004e147401a85fb00a500860188027024e00c4013800902ee07742858053004208141b7803b04220a9c213885f10c620bc445843709aa01fc4b183a10b720d2c00f80230192432c9bd865707561a541e7861903a5008e004802703ba014c0bb803b04220a9c430883310be45bc213892d11ee0c0c242849522ba008c0fa403b801205dc0ee805300420814013800b059100c601392dd007600c402981550306009c005800902ee008425f89cf040a217442f886110c60b2487d916f1066222c108803d03ea008c24a943102da09a413e96e0807b002429495c312be017407f403b8062014c0c18009044200d41388176806b0024110831702aa00d4223843b042208149ce80d3092a1dda01ac02700124dac1144031804e00240e4402783ca009c018822500a600ac0048017031e05dc01092e5040a0884387803510ba43ec3049431019204ac03d4035843a42d4153895f00a20842013c0530012009c1148176804f00c426a81f500a600ac33f800900421304102802706de10dc03f80c90742103486683d526320842018c22500a6055401585170012060c0188177097e273c21489bd10c2554424a8833104a00d40fa85c10d6e45941c2895f0d861b3c1a58ecd01fd00d60298225006205dc0c18429097e26f409580270192002401082050a6200ac9728221006a195c1368d2f0e1e135c0c18429097e00ac28b867f001208440ad808b00d64f542dc81651242431403e90eb041e04f40d98dde806b014c0188177044a060c4e78863111610a425f89bd025609cc0b292c9124100c60c1822500a605540158009006208143308703083e518401a883f092a07d446192d300b20882018c183044a014c004843b206e084421280310cfe056c0ec822120f2197cb4b911320f500c60048030806b19849a781e9042100c602c8228804f142c6d3885d21f605ac05340238012008410280230b7217044b181828047002401082050a16055401187230e3a555407f402188421984010402390d621745df80090442217c2e792d50cfe1c644b584c10a16))) (q (ReplayFast.packedGroup 4 0x6c0ea80790422018cb3d94c912be004c015401f8022059400f808680470084011901f2062062c1e280f1204d008e12d81e11bea067c0ca40219f7a3ed41e283cb1f7203c471f401f80f2059400680110aba001407980ed003e38a40d78210803f00540f680e70022027200ac00d00221574002856b031a001e00381d102c9001e03c803f005600dc30c805f006207d42618cd7021201cc0768158800b01e401080072a8a00a402680bf02ca00140184011801a56b403c800d011600c4101801f006e005405f8010803f00341008019003b066c078804e80230014008401980d2018200ac5ad002a447cad280f8802b08041018028801b003400c80ed030a066cb4a8015003a007c03e9580803f006407380b2803b0064079802c80330034047400f80f20262006c007001a071402c400d81e6039c0ce800f001a159477b801f0119003e046823f008200d4b4d400d801a03cc07680e70202061430c803f00f606cc0038165001e00740118019050a0142011c02b0e7a07d416e92630232063c035401d80aa025a007c00f00aa00b2007c007007e18640a2800f01221cc2007c079044201c401582110a2607d401291b705961464031400d8112008c006861102ce16c40798049047e01fa006c0790046039c07680f30112017401f96950096) (q (ReplayFast.packedGroup 3 0xe00b8005000603b41178005000603b4079828f036a0a4479d805a800b063c03c8011001a004c00d8005002a084410e8063000e0064010801d02ce007c714804f01c6019c32b80650102027c017800b001e07d200fc0f101d601dc4a4818a803b01e400680110026006c00a8211043a018c0038019000a014c03f816501e6008a00cc079007e00dc03d804b004e108c0a94007801a006c00880050032001c00e401b8ab600f42c8818c802b0704006801300be00c40fa84c3002a06740d081cf015a010c30c8cd700550056029807b03aa006c04a81b30076024a009c00d0aba15942b98015003e017c01881b303ea) (ReplayFast.packedGroup 1 0x24b74015806f000e001445c923f0005001e03c800880074e3c0014005ac36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34986 : (runProg 6 (evenMask 217) (s34986,get4 s34986 0) p34986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h64 h72 h76 h78 h87 h88 h91 h92 h93 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R Z7644 u88 88) u92 92),(R u1 Z3 1)⟩,⟨Z1019,Z4724,Z1019,Z1019⟩,⟨Z2028,Z5503,Z2028,Z2028⟩,⟨(R u49 Z2687 49),(R Z6840 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3813,(R (R Z7816 u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u23 Z1203 23),(R Z5155 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2212 43),(R (R Z5680 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2841,Z7068,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),Z4218,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1571 u78 78),(R (R Z5248 u27 27) u91 91),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2328 109),Z5791,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2997,(R (R Z7323 u16 16) u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R (R Z4501 u27 27) u91 91),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1853,Z5376,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z6198 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3236 u64 64),(R Z7456 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R Z7673 u88 88),(R u65 Z30 65)⟩,⟨(R Z1093 u93 93),(R Z5072 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2057,Z5611,Z2057,Z2057⟩,⟨Z2750,(R Z6905 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z247,Z3860,Z7843,Z247⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5171 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2230 107),(R (R Z5696 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2869,(R Z7140 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z499 76),Z4300,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5274,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2361 109),Z5808,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,Z5403,Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z6416 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3327,(R Z7506 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R (R Z7726 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1129,(R Z5096 u78 78),Z1129,Z1129⟩,⟨Z2087,Z5634,Z2087,Z2087⟩,⟨Z2776,(R Z6959 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z286 72),Z3883,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1342,(R Z5187 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2248 43),Z5757,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2942,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z604 76),Z4356,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5300,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5836,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7390 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z932,Z4612,Z932,Z932⟩,⟨Z1949,Z5437,Z1949,Z1949⟩,⟨Z2645,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3451,(R (R Z7568 u88 88) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u23 Z1152 23),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5663 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2797 23),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4164 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1483 29),(R (R Z5210 u27 27) u91 91),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2307 45),Z5773,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2976,(R Z7293 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4479 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1779,Z5347,Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z5860,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3191,(R Z7428 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z995,Z4684,Z995,Z995⟩,⟨Z1988,Z5476,Z1988,Z1988⟩,⟨Z2667,(R Z6781 u88 88),Z2667,Z2667⟩,⟨Z3498,(R Z7602 u30 30),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R u1 Z18 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5057 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2041,(R (R Z5589 u27 27) u91 91),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R Z6849 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R (R Z7822 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u23 Z1210 23),(R Z5159 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2217 43),(R (R Z5684 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2847,Z7077,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1576 29),(R (R Z5252 u27 27) u91 91),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2332 45),Z5795,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3011 43),(R Z7328 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z4506 u27 27) u91 91),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1861,Z5381,Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R Z6261 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3258 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R Z7678 u88 88),(R u1 Z36 1)⟩,⟨Z1098,(R Z5079 u78 78),Z1098,Z1098⟩,⟨Z2066,Z5615,Z2066,Z2066⟩,⟨Z2759,(R Z6919 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z265,Z3866,(R (R Z7850 u64 64) u128 128),Z265⟩,⟨Z1311,(R Z5175 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2235 107),(R (R Z5700 u27 27) u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7175 u16 16),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4306,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1630,Z5279,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5815,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7362 u16 16) u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z904,Z4578,Z904,Z904⟩,⟨Z1889,Z5408,Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R (R Z6460 u30 30) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3352,(R Z7523 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨Z1139,(R Z5101 u78 78),Z1139,Z1139⟩,⟨(R u72 Z2091 72),Z5641,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2780,Z6967,Z2780,Z2780⟩⟩,⟨⟨Z300,Z3962,Z300,Z300⟩,⟨Z1352,(R Z5191 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2271 107),Z5761,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2952,(R (R Z7247 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4424 u27 27) u91 91),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5304,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u128 128),Z5842,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3139 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z960 u27 27),Z4624,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1959,Z5442,Z1959,Z1959⟩,⟨Z2650,Z6646,Z2650,Z2650⟩,⟨Z3456,(R Z7573 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3764,(R Z7782 u30 30),(R Z165 u12 12)⟩,⟨(R u23 Z1156 23),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2177,(R (R Z5667 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2818,(R Z7007 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z386 72),(R Z4172 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5218,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2312 45),Z5777,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,(R Z7302 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4489 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1784,Z5351,Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z5864,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3203,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z999,Z4694,Z999,Z999⟩,⟨Z1992,Z5483,Z1992,Z1992⟩,⟨Z2671,(R (R Z6792 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3553,Z7620,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7655 u30 30) u88 88),(R u65 Z22 65)⟩,⟨Z1042,(R Z5064 u78 78),Z1042,Z1042⟩,⟨Z2047,(R (R Z5593 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R (R Z7832 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1219,(R Z5163 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2222 43),(R (R Z5688 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2856,(R (R Z7109 u30 30) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z476,Z4250,Z476,Z476⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z5256 u27 27) u91 91),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2336 45),Z5800,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3033 107),(R (R Z7332 u16 16) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z822 76),Z4554,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1869,Z5385,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,(R (R Z7482 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u1 Z40 1)⟩,⟨Z1105,(R Z5085 u78 78),Z1105,Z1105⟩,⟨(R u72 Z2079 72),Z5622,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2768,Z6933,Z2768,Z2768⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,(R Z5179 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2239 107),(R (R Z5704 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7196,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4321 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5284,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5820,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7374 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z908,Z4584,Z908,Z908⟩,⟨(R u109 Z1918 109),Z5412,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),Z6506,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3373,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R (R (R Z7758 u64 64) u92 92) u128 128),Z87⟩,⟨(R Z1143 u88 88),(R Z5119 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2095 72),Z5645,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2784,(R (R Z6972 u88 88) u92 92),Z2784,Z2784⟩⟩,⟨⟨Z318,(R Z4140 u78 78),Z318,Z318⟩,⟨(R Z1356 u92 92),Z5198,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5765,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2961,(R Z7261 u30 30),Z2961,Z2961⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4448,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1755,Z5308,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z5852,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3158,Z7406,Z3158,Z3158⟩⟩,⟨⟨(R Z986 u91 91),Z4640,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1967,(R (R Z5447 u27 27) u91 91),Z1967,Z1967⟩,⟨Z2659,Z6694,Z2659,Z2659⟩,⟨Z3464,Z7584,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3792,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u76 Z175 76)⟩,⟨(R u23 Z1161 23),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2200,(R (R Z5671 u27 27) u91 91),Z2200,Z2200⟩,⟨Z2830,Z7024,Z2830,Z2830⟩⟩,⟨⟨(R u72 Z394 72),(R Z4184 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1556,Z5238,Z1556,Z1556⟩,⟨(R u109 Z2316 109),Z5781,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,(R (R Z7310 u16 16) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4493 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5357 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z5871,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1003,Z4704,Z1003,Z1003⟩,⟨Z2006,Z5491,Z2006,Z2006⟩,⟨Z2675,(R (R Z6805 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3561,Z7628,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7661 u88 88),(R u65 Z26 65)⟩,⟨Z1078,(R Z5068 u78 78),Z1078,Z1078⟩,⟨Z2051,(R (R Z5597 u27 27) u91 91),Z2051,Z2051⟩,⟨Z2734,(R Z6889 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7837,(R u65 Z233 65)⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z5167 u78 78),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2226 107),(R (R Z5692 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2864 u64 64),(R Z7114 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4274,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1608,Z5270,Z1608,Z1608⟩,⟨(R u109 Z2356 109),Z5804,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,(R (R Z7337 u16 16) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4562,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,Z5392,Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R Z6316 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3323,(R Z7489 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R Z7695 u92 92),(R u1 Z44 1)⟩,⟨Z1114,(R (R (R Z5090 u27 27) u78 78) u91 91),Z1114,Z1114⟩,⟨Z2083,Z5629,Z2083,Z2083⟩,⟨Z2772,(R (R Z6945 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z276 72),Z3879,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1333 u30 30),(R Z5183 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2243 43),Z5753,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),Z7223,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4346,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5292,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R Z2456 u64 64),Z5830,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3111 45),(R Z7383 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z924,Z4600,Z924,Z924⟩,⟨(R u109 Z1931 109),Z5417,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R Z6574 u30 30),Z2628,Z2628⟩,⟨Z3412,(R (R Z7556 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R Z5124 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5649,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2790,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z331 72),(R Z4152 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1426,Z5204,Z1426,Z1426⟩,⟨(R u45 Z2299 45),Z5769,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2970,(R (R Z7277 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4464,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1772,Z5324,Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z5856,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7419,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z991,Z4656,Z991,Z991⟩,⟨Z1981,(R (R Z5451 u27 27) u91 91),Z1981,Z1981⟩,⟨Z2663,(R Z6766 u16 16),Z2663,Z2663⟩,⟨Z3489,(R Z7598 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3799,Z7804,(R u72 Z179 72)⟩,⟨(R u23 Z1166 23),(R Z5151 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2204,(R (R Z5676 u27 27) u91 91),Z2204,Z2204⟩,⟨(R Z2837 u87 87),(R (R Z7033 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4192,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5243,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2323 109),Z5786,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2993,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z772,(R (R Z4497 u27 27) u91 91),Z772,Z772⟩,⟨Z1833,(R (R Z5361 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z7451 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1007,Z4708,Z1007,Z1007⟩,⟨Z2018,Z5498,Z2018,Z2018⟩,⟨Z2679,(R (R Z6820 u30 30) u88 88),Z2679,Z2679⟩,⟨Z3581,(R Z7638 u88 88),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R (R Z7646 u88 88) u92 92),(R u1 Z4 1)⟩,⟨Z1025,Z4728,Z1025,Z1025⟩,⟨Z2032,Z5505,Z2032,Z2032⟩,⟨(R u49 Z2688 49),(R Z6843 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3816,(R (R Z7817 u64 64) u128 128),(R u76 Z187 76)⟩,⟨(R u23 Z1205 23),(R Z5156 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2213 43),(R (R Z5681 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2843,(R Z7070 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z414 1),Z4220,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,(R (R Z5249 u27 27) u91 91),Z1572,Z1572⟩,⟨Z2329,Z5792,Z2329,Z2329⟩,⟨Z2998,(R Z7325 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4502 u27 27) u91 91),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1856,Z5377,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z6206,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3237,(R Z7457 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R Z7674 u88 88),(R u65 Z31 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5075 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2060,Z5612,Z2060,Z2060⟩,⟨Z2754,Z6913,Z2754,Z2754⟩⟩,⟨⟨Z255,Z3861,(R (R Z7845 u64 64) u128 128),Z255⟩,⟨Z1307,(R Z5172 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2232 107),(R (R Z5697 u27 27) u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2872,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z500 76),Z4302,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5275,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u109 Z2363 109),Z5811,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3077 u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4574,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,Z5404,Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3328,(R Z7507 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R (R Z7729 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1130,(R Z5097 u78 78),Z1130,Z1130⟩,⟨(R u72 Z2088 72),Z5635,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2777,Z6960,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z289 72),Z3884,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1343,(R Z5188 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2250 43),Z5758,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,(R Z7238 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z606 76),Z4360,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5301,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2479,Z5837,Z2479,Z2479⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z933,Z4614,Z933,Z933⟩,⟨Z1953,Z5438,Z1953,Z1953⟩,⟨Z2646,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3452,(R (R Z7569 u30 30) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7776 u30 30),Z141⟩,⟨(R u23 Z1153 23),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2155,(R (R Z5664 u27 27) u91 91),Z2155,Z2155⟩,⟨(R u23 Z2807 23),(R Z7002 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4166 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u29 Z1484 29),Z5213,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u45 Z2309 45),Z5774,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2978,(R Z7294 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4480 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1780,Z5348,Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z5861,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3193,(R Z7429 u88 88),Z3193,Z3193⟩⟩,⟨⟨Z996,Z4688,Z996,Z996⟩,⟨Z1989,Z5477,Z1989,Z1989⟩,⟨Z2668,(R Z6784 u30 30),Z2668,Z2668⟩,⟨Z3546,(R Z7603 u30 30),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7652 u30 30) u88 88),(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),(R Z5060 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2043,(R (R Z5590 u27 27) u91 91),Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R Z6850 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,Z7823,(R u1 Z201 1)⟩,⟨Z1212,(R Z5160 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2218 43),(R (R Z5685 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2850,(R (R Z7094 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨(R u23 Z1580 23),(R (R Z5253 u27 27) u91 91),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2333 45),Z5796,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u43 Z3016 43),(R Z7329 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z813,(R (R Z4508 u27 27) u91 91),Z813,Z813⟩,⟨Z1862,Z5382,Z1862,Z1862⟩,⟨(R u113 Z2549 113),(R Z6273 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3260 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z7679 u88 88),(R u1 Z37 1)⟩,⟨Z1099,(R Z5080 u78 78),Z1099,Z1099⟩,⟨(R Z2072 u8 8),Z5616,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2762,(R (R Z6920 u16 16) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z267,Z3868,(R (R Z7851 u64 64) u128 128),Z267⟩,⟨Z1315,(R Z5176 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2236 107),(R (R Z5701 u27 27) u91 91),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2889 u88 88),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z512,Z4307,Z512,Z512⟩,⟨(R (R Z1646 u16 16) u30 30),Z5281,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5816,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7365 u16 16) u30 30),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z905,Z4579,Z905,Z905⟩,⟨Z1890,Z5409,Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R Z6462 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3353,(R Z7525 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R Z7748 u92 92),(R u65 Z69 65)⟩,⟨Z1140,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1140,Z1140⟩,⟨Z2092,Z5642,Z2092,Z2092⟩,⟨Z2781,Z6969,Z2781,Z2781⟩⟩,⟨⟨(R u23 Z314 23),(R Z4124 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1353,(R Z5192 u78 78),Z1353,Z1353⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5762,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2957,(R Z7251 u92 92),Z2957,Z2957⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4429,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1731,Z5305,Z1731,Z1731⟩,⟨(R Z2485 u128 128),Z5843,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3143 109),(R Z7399 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4628,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1962,(R (R Z5444 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2651,(R (R Z6649 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3458,(R Z7574 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3765,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z166 u8 8) u12 12)⟩,⟨(R u23 Z1157 23),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2178,(R (R Z5668 u27 27) u91 91),Z2178,Z2178⟩,⟨Z2819,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z388 72),(R Z4176 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5219,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2313 109),Z5778,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,(R Z7303 u16 16),Z2985,Z2985⟩⟩,⟨⟨Z724,(R (R Z4490 u27 27) u91 91),Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z5353 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z5867,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3204,(R Z7434 u92 92),Z3204,Z3204⟩⟩,⟨⟨Z1000,Z4696,Z1000,Z1000⟩,⟨Z1993,Z5485,Z1993,Z1993⟩,⟨Z2672,(R Z6794 u88 88),Z2672,Z2672⟩,⟨Z3557,(R (R Z7622 u64 64) u128 128),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7656 u30 30) u88 88),(R u65 Z23 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z5065 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z2048,(R (R Z5594 u27 27) u91 91),Z2048,Z2048⟩,⟨(R u113 Z2725 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3845,Z7833,(R u65 Z227 65)⟩,⟨(R Z1227 u8 8),(R Z5164 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2223 43),(R (R Z5689 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2859,(R Z7110 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z477,Z4252,Z477,Z477⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z5257 u27 27) u91 91),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2337 45),Z5801,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u72 Z823 72),Z4556,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1875,Z5386,Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z6296,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,(R (R Z7485 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R (R Z7686 u64 64) u88 88) u128 128),(R u1 Z41 1)⟩,⟨Z1107,(R Z5086 u78 78),Z1107,Z1107⟩,⟨Z2080,Z5624,Z2080,Z2080⟩,⟨Z2769,(R Z6934 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z271 u8 8),Z3876,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1322,(R Z5180 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2240 107),(R (R Z5705 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2902 49),Z7200,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4322 u27 27) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5287,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5825,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z920,Z4588,Z920,Z920⟩,⟨(R u109 Z1924 109),Z5413,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),Z6518,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3375,(R (R Z7545 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7760 u92 92),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R Z5120 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2096,Z5646,Z2096,Z2096⟩,⟨Z2785,(R (R Z6973 u30 30) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1357 u92 92),Z5200,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2276 107),Z5766,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2962,(R Z7263 u30 30),Z2962,Z2962⟩⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨Z1756,Z5310,Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z5853,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3179 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4642,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1969,(R (R Z5448 u27 27) u91 91),Z1969,Z1969⟩,⟨Z2660,(R (R Z6710 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3465,(R (R Z7587 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3793,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u76 Z176 76)⟩,⟨(R u23 Z1162 23),(R Z5148 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2201,(R (R Z5673 u27 27) u91 91),Z2201,Z2201⟩,⟨Z2834,(R (R Z7026 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z397 72),(R Z4186 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1558,Z5239,Z1558,Z1558⟩,⟨(R u109 Z2317 109),Z5783,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R Z7313 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4494 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5358 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z5872,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),(R Z7447 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1004,Z4705,Z1004,Z1004⟩,⟨Z2008,Z5494,Z2008,Z2008⟩,⟨Z2676,(R Z6809 u30 30),Z2676,Z2676⟩,⟨Z3564,(R (R Z7629 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7664 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5069 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2052,Z5608,Z2052,Z2052⟩,⟨Z2736,(R Z6892 u30 30),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R (R Z7839 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5168 u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 Z2227 107),(R (R Z5693 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2865 u64 64),(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4280,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),Z5271,(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,⟨(R u109 Z2357 109),Z5805,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,(R (R Z7338 u16 16) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4566,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1880,Z5393,Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,(R (R Z7500 u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u1 Z45 1)⟩,⟨Z1126,(R Z5093 u78 78),Z1126,Z1126⟩,⟨(R u72 Z2084 72),Z5630,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2773,(R Z6947 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z277 72),Z3880,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1338,(R Z5184 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2244 43),Z5754,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2930 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u76 Z592 76),Z4348,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5295,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2457 u16 16),Z5832,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3113 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z927,Z4604,Z927,Z927⟩,⟨(R u109 Z1936 109),(R (R Z5431 u27 27) u91 91),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2634,(R Z6582 u30 30),Z2634,Z2634⟩,⟨Z3417,(R (R Z7560 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7769 u30 30),(R u65 Z126 65)⟩,⟨(R u23 Z1149 23),(R Z5125 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5650,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2793,Z6988,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z333 72),(R Z4156 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1428,Z5205,Z1428,Z1428⟩,⟨(R u45 Z2300 45),Z5770,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2971,(R (R Z7286 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4474 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1774,(R (R Z5340 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z5857,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3183 u30 30),(R (R Z7422 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z992,Z4666,Z992,Z992⟩,⟨Z1982,(R (R Z5452 u27 27) u91 91),Z1982,Z1982⟩,⟨Z2664,(R (R Z6770 u16 16) u30 30),Z2664,Z2664⟩,⟨Z3491,(R Z7599 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3800,Z7805,(R u76 Z181 76)⟩,⟨(R u23 Z1167 23),(R Z5152 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2205,(R (R Z5677 u27 27) u91 91),Z2205,Z2205⟩,⟨(R Z2838 u87 87),(R (R Z7036 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z4206 u27 27) u91 91),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5244,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2325 109),Z5787,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2994,(R (R Z7320 u16 16) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z773,(R (R Z4498 u27 27) u91 91),Z773,Z773⟩,⟨Z1837,(R (R Z5362 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6058,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3232 u64 64),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1008,Z4712,Z1008,Z1008⟩,⟨Z2020,Z5499,Z2020,Z2020⟩,⟨Z2680,(R Z6821 u88 88),Z2680,Z2680⟩,⟨Z3589,(R Z7639 u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R Z7647 u88 88) u92 92),(R u1 Z8 1)⟩,⟨Z1031,Z4730,Z1031,Z1031⟩,⟨Z2034,Z5507,Z2034,Z2034⟩,⟨(R u113 Z2708 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3817,Z7818,Z194⟩,⟨(R u23 Z1206 23),(R Z5157 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2214 43),(R (R Z5682 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2844,Z7075,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),Z4222,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z5250 u27 27) u91 91),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2330 45),Z5793,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,(R Z7326 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4503 u27 27) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1858,Z5378,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6218,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3252,(R Z7458 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R Z7675 u88 88),(R u65 Z32 65)⟩,⟨Z1095,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1095,Z1095⟩,⟨Z2061,Z5613,Z2061,Z2061⟩,⟨Z2756,(R (R Z6916 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z256,Z3862,(R (R Z7847 u64 64) u128 128),Z256⟩,⟨Z1309,(R Z5173 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2233 107),(R (R Z5698 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,Z7153,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z501 76),Z4304,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),Z5276,(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,⟨(R Z2381 u78 78),Z5812,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3078 u64 64),(R (R Z7357 u16 16) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨Z1887,Z5406,Z1887,Z1887⟩,⟨Z2600,(R (R Z6456 u88 88) u92 92),Z2600,Z2600⟩,⟨Z3337,(R Z7508 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R (R Z7732 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1131,(R Z5098 u78 78),Z1131,Z1131⟩,⟨Z2089,Z5638,Z2089,Z2089⟩,⟨Z2778,(R Z6961 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨Z1350,(R Z5189 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2269 107),Z5759,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2947,Z7242,Z2947,Z2947⟩⟩,⟨⟨(R u76 Z609 76),Z4364,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),Z5839,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3134 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z934,Z4616,Z934,Z934⟩,⟨Z1955,Z5439,Z1955,Z1955⟩,⟨Z2647,(R (R Z6626 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3454,(R Z7570 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3762,(R Z7777 u30 30),(R (R Z162 u8 8) u12 12)⟩,⟨(R u23 Z1154 23),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2175,(R (R Z5665 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2815,(R Z7004 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z383 72),(R Z4168 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5214,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 Z2310 45),Z5775,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2979,(R (R Z7295 u16 16) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4484 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1781,Z5349,Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z5862,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3201,(R Z7430 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z997,Z4690,Z997,Z997⟩,⟨Z1990,Z5478,Z1990,Z1990⟩,⟨Z2669,Z6788,Z2669,Z2669⟩,⟨Z3547,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R (R Z7653 u30 30) u88 88),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5061 u27 27) u78 78) u91 91),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2044,(R (R Z5591 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u113 Z2718 113),(R Z6851 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R (R Z7826 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1214,(R Z5161 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2219 43),(R (R Z5686 u27 27) u91 91),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2852,(R Z7098 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4244,Z459,Z459⟩,⟨(R u23 Z1581 23),(R (R Z5254 u27 27) u91 91),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2334 45),Z5797,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3028 107),(R Z7330 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),(R (R Z4510 u27 27) u91 91),(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1863,Z5383,Z1863,Z1863⟩,⟨(R u113 Z2550 113),(R Z6281 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3261 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R (R (R Z7681 u64 64) u88 88) u128 128),(R u1 Z38 1)⟩,⟨Z1101,(R Z5083 u78 78),Z1101,Z1101⟩,⟨Z2076,Z5620,Z2076,Z2076⟩,⟨Z2763,(R Z6928 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R Z268 u8 8),Z3873,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1316,(R Z5177 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2237 107),(R (R Z5702 u27 27) u91 91),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7191,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4308,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5282,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5818,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7368 u16 16) u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z906,Z4580,Z906,Z906⟩,⟨(R u45 Z1892 45),Z5410,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3357,(R Z7526 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z70 65)⟩,⟨Z1141,(R Z5117 u78 78),Z1141,Z1141⟩,⟨(R u72 Z2093 72),Z5643,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2782,(R (R Z6970 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z315,(R Z4126 u78 78),Z315,Z315⟩,⟨(R Z1354 u92 92),Z5195,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2273 107),Z5763,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2958,(R Z7255 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4430,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1742,Z5306,Z1742,Z1742⟩,⟨(R Z2486 u128 128),Z5844,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3145 109),(R Z7401 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4632,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1964,(R (R Z5445 u27 27) u91 91),Z1964,Z1964⟩,⟨Z2653,(R (R Z6669 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3460,(R Z7576 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3769,(R Z7788 u30 30),(R (R Z167 u8 8) u12 12)⟩,⟨(R u23 Z1158 23),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2180,(R (R Z5669 u27 27) u91 91),Z2180,Z2180⟩,⟨Z2821,Z7019,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z390 72),(R Z4178 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5235 u27 27) u91 91),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 Z2314 109),Z5779,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4491 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5355 u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2516 113),Z5868,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),Z7438,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1001,Z4698,Z1001,Z1001⟩,⟨Z1994,Z5487,Z1994,Z1994⟩,⟨Z2673,(R Z6796 u92 92),Z2673,Z2673⟩,⟨Z3559,Z7624,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7657 u30 30) u88 88),(R u65 Z24 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R Z5066 u78 78),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z2049,(R (R Z5595 u27 27) u91 91),Z2049,Z2049⟩,⟨(R u113 Z2726 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3847,Z7834,(R u65 Z231 65)⟩,⟨Z1254,(R Z5165 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R (R Z5690 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2861 u64 64),(R Z7112 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z478,(R (R Z4266 u27 27) u91 91),Z478,Z478⟩,⟨(R u29 Z1588 29),Z5268,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2338 45),Z5802,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4558,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,Z5388,Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R Z6304 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3321,(R (R Z7487 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u1 Z42 1)⟩,⟨Z1108,(R Z5087 u78 78),Z1108,Z1108⟩,⟨Z2081,Z5627,Z2081,Z2081⟩,⟨Z2770,(R Z6937 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z272,Z3877,Z272,Z272⟩,⟨Z1323,(R Z5181 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2241 107),(R (R Z5706 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2921 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4324 u27 27) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5288,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5828,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,(R Z7377 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z921,Z4592,Z921,Z921⟩,⟨(R u109 Z1925 109),Z5414,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3378,(R (R Z7551 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R Z5122 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5647,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2786,(R Z6978 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1359 u92 92),Z5202,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5767,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2963,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z622 45),Z4456,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,Z5312,Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z5854,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7411 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z989,Z4644,Z989,Z989⟩,⟨Z1975,(R (R Z5449 u27 27) u91 91),Z1975,Z1975⟩,⟨Z2661,(R (R Z6730 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3467,(R Z7593 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z177,Z3794,(R (R (R Z7796 u30 30) u64 64) u128 128),Z177⟩,⟨(R u23 Z1163 23),(R Z5149 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2202,(R (R Z5674 u27 27) u91 91),Z2202,Z2202⟩,⟨(R Z2835 u87 87),Z7027,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4188 u78 78),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1560,Z5240,Z1560,Z1560⟩,⟨(R u109 Z2320 109),Z5784,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,(R Z7315 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z750,(R (R Z4495 u27 27) u91 91),Z750,Z750⟩,⟨(R u107 Z1827 107),(R (R Z5359 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z5994 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,(R Z7448 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z1005,Z4706,Z1005,Z1005⟩,⟨Z2012,Z5495,Z2012,Z2012⟩,⟨Z2677,(R (R Z6817 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3569,(R (R Z7632 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7665 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5070 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2054,Z5609,Z2054,Z2054⟩,⟨Z2748,Z6896,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R (R Z7841 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1304 u91 91),(R Z5169 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2228 107),(R (R Z5694 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2866 u64 64),(R Z7132 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4284,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),Z5272,(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,⟨(R u109 Z2358 109),Z5806,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),(R (R Z7339 u16 16) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,Z5396,Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z6356 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R (R Z7502 u88 88) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1127,(R Z5094 u78 78),Z1127,Z1127⟩,⟨(R u72 Z2085 72),Z5631,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2774,Z6955,Z2774,Z2774⟩⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨Z1339,(R Z5185 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2245 43),Z5755,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2934 113),(R Z7230 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4350,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5298,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5834,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7388 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z930,Z4608,Z930,Z930⟩,⟨Z1939,Z5434,Z1939,Z1939⟩,⟨Z2636,(R Z6594 u30 30),Z2636,Z2636⟩,⟨Z3418,(R (R Z7563 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7770 u30 30),(R u65 Z127 65)⟩,⟨(R u23 Z1150 23),(R Z5126 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5651,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2795,(R (R Z6991 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z335 72),(R Z4158 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1431,Z5206,Z1431,Z1431⟩,⟨(R u45 Z2301 45),Z5771,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2973,(R (R Z7289 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4476 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1775,Z5343,Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z5858,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7424 u88 88) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z993,Z4676,Z993,Z993⟩,⟨Z1985,(R (R Z5453 u27 27) u91 91),Z1985,Z1985⟩,⟨Z2665,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3495,(R Z7600 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z3810,(R (R Z7807 u64 64) u128 128),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u23 Z1168 23),(R Z5153 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2206,(R (R Z5678 u27 27) u91 91),Z2206,Z2206⟩,⟨(R Z2839 u87 87),(R Z7055 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z4208 u27 27) u91 91),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5245,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2326 109),Z5788,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2995,(R Z7321 u16 16),Z2995,Z2995⟩⟩,⟨⟨Z774,(R (R Z4499 u27 27) u91 91),Z774,Z774⟩,⟨Z1849,Z5373,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6094,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),(R Z7454 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1009,Z4716,Z1009,Z1009⟩,⟨Z2021,Z5500,Z2021,Z2021⟩,⟨Z2681,(R Z6824 u88 88),Z2681,Z2681⟩,⟨Z3591,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z7648 u88 88) u92 92),(R u1 Z9 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4732,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2038,(R (R Z5588 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u113 Z2712 113),(R Z6848 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,Z7819,(R u1 Z195 1)⟩,⟨(R u23 Z1208 23),(R Z5158 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2216 43),(R (R Z5683 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2846,Z7076,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4226,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1575 29),(R (R Z5251 u27 27) u91 91),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2331 45),Z5794,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3005 43),(R Z7327 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4504 u27 27) u91 91),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1859,Z5379,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R (R Z6258 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3255,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u65 Z34 65)⟩,⟨Z1096,(R Z5078 u78 78),Z1096,Z1096⟩,⟨Z2063,Z5614,Z2063,Z2063⟩,⟨Z2757,(R Z6917 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z264,Z3863,(R (R Z7848 u64 64) u128 128),Z264⟩,⟨Z1310,(R Z5174 u78 78),Z1310,Z1310⟩,⟨(R u107 Z2234 107),(R (R Z5699 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2887 u128 128),(R (R Z7171 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z505,Z4305,Z505,Z505⟩,⟨Z1625,Z5278,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5814,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3080,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z894,Z4577,Z894,Z894⟩,⟨Z1888,Z5407,Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3351,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z67 65)⟩,⟨Z1138,(R Z5099 u78 78),Z1138,Z1138⟩,⟨(R u72 Z2090 72),Z5639,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2779,(R Z6962 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1351,(R Z5190 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2270 107),Z5760,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2950,Z7246,Z2950,Z2950⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R Z4422 u27 27) u91 91),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5303,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,Z5840,Z2483,Z2483⟩,⟨(R u109 Z3137 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u23 Z943 23),Z4620,(R u23 Z943 23),(R u23 Z943 23)⟩,⟨Z1956,Z5440,Z1956,Z1956⟩,⟨Z2648,(R (R Z6628 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3455,(R Z7572 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3763,(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z164 u8 8)⟩,⟨(R u23 Z1155 23),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2176,(R (R Z5666 u27 27) u91 91),Z2176,Z2176⟩,⟨Z2816,(R Z7005 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u72 Z384 72),(R Z4170 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R u29 Z1488 29) u30 30),Z5217,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2311 45),Z5776,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2983,(R (R Z7297 u16 16) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4488 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1782,Z5350,Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z5863,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,(R Z7431 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z998,Z4692,Z998,Z998⟩,⟨Z1991,Z5480,Z1991,Z1991⟩,⟨Z2670,Z6791,Z2670,Z2670⟩,⟨Z3550,(R (R Z7611 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R Z7654 u30 30) u88 88),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5063 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2046,(R (R Z5592 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u113 Z2719 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R (R Z7829 u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1216,(R Z5162 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2221 43),(R (R Z5687 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2853,(R (R Z7106 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z466,Z4246,Z466,Z466⟩,⟨Z1582,(R (R Z5255 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u45 Z2335 45),Z5798,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3031 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R (R Z4512 u27 27) u91 91),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1866,Z5384,Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3262 u128 128),Z7480,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7682 u88 88),(R u1 Z39 1)⟩,⟨Z1102,(R Z5084 u78 78),Z1102,Z1102⟩,⟨Z2078,Z5621,Z2078,Z2078⟩,⟨Z2764,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z269 u8 8),Z3874,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1317,(R Z5178 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2238 107),(R (R Z5703 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7192 u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4318,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5283,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5819,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3102 u92 92),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z907,Z4582,Z907,Z907⟩,⟨Z1913,Z5411,Z1913,Z1913⟩,⟨(R u113 Z2613 113),(R Z6498 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3359,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7756 u92 92),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R Z5118 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2094 72),Z5644,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2783,(R Z6971 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u23 Z317 23),(R Z4132 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1355 u92 92),(R (R Z5196 u27 27) u91 91),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2274 107),Z5764,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2959,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4431,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1754,Z5307,Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z5850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3153 u93 93),Z7405,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z985 u87 87),Z4636,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1965,(R (R Z5446 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2654,(R (R Z6672 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3462,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3773,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u23 Z1160 23),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2197,(R (R Z5670 u27 27) u91 91),Z2197,Z2197⟩,⟨Z2827,(R (R Z7021 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z392 72),(R Z4180 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1492 29),Z5237,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2315 109),Z5780,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,(R Z7307 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4492 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5356 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z5869,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),Z7442,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1002,Z4700,Z1002,Z1002⟩,⟨Z1995,Z5489,Z1995,Z1995⟩,⟨Z2674,Z6801,Z2674,Z2674⟩,⟨Z3560,(R (R Z7626 u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u65 Z25 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z5067 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2050,(R (R Z5596 u27 27) u91 91),Z2050,Z2050⟩,⟨Z2731,Z6886,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R (R Z7836 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R Z1278 u27 27),(R Z5166 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2225 43),(R (R Z5691 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2862 u64 64),(R Z7113 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4268 u27 27) u91 91),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u23 Z1592 23),Z5269,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2339 45),Z5803,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3047 u91 91),(R (R Z7335 u16 16) u88 88),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4560,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,Z5389,Z1877,Z1877⟩,⟨(R u113 Z2555 113),(R Z6312 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3322,(R (R Z7488 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z7691 u92 92),(R u1 Z43 1)⟩,⟨Z1111,(R Z5089 u78 78),Z1111,Z1111⟩,⟨(R u72 Z2082 72),Z5628,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2771,Z6942,Z2771,Z2771⟩⟩,⟨⟨(R Z273 u8 8),Z3878,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1327,(R Z5182 u78 78),Z1327,Z1327⟩,⟨Z2242,(R (R Z5707 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u113 Z2924 113),(R Z7215 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4340,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1654,Z5289,Z1654,Z1654⟩,⟨Z2435,Z5829,Z2435,Z2435⟩,⟨(R u45 Z3108 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z922,Z4596,Z922,Z922⟩,⟨(R u109 Z1930 109),Z5415,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2626,Z2626⟩,⟨Z3380,Z7554,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨Z1146,(R Z5123 u78 78),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5648,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2787,(R Z6979 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z330 72),(R Z4150 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1424,Z5203,Z1424,Z1424⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5768,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2965,(R (R Z7271 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4460,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1770,(R (R Z5315 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z5855,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7414 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z990,Z4648,Z990,Z990⟩,⟨Z1976,(R (R Z5450 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2662,(R (R Z6747 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3488,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3795,(R (R Z7802 u64 64) u128 128),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u23 Z1164 23),(R Z5150 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2203,(R (R Z5675 u27 27) u91 91),Z2203,Z2203⟩,⟨(R Z2836 u87 87),Z7031,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z401 72),Z4190,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1563,Z5241,Z1563,Z1563⟩,⟨(R u109 Z2322 109),Z5785,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2991,(R Z7317 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z758,(R (R Z4496 u27 27) u91 91),Z758,Z758⟩,⟨(R u107 Z1828 107),(R (R Z5360 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R (R Z6025 u64 64) u128 128),Z2522,Z2522⟩,⟨(R Z3210 u128 128),(R Z7450 u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1006,Z4707,Z1006,Z1006⟩,⟨Z2017,Z5496,Z2017,Z2017⟩,⟨Z2678,(R (R Z6819 u88 88) u92 92),Z2678,Z2678⟩,⟨Z3570,(R Z7635 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R (R (R Z7672 u64 64) u88 88) u128 128),(R u65 Z29 65)⟩,⟨(R Z1091 u87 87),(R Z5071 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2055,Z5610,Z2055,Z2055⟩,⟨Z2749,Z6904,Z2749,Z2749⟩⟩,⟨⟨Z244,Z3859,(R (R Z7842 u64 64) u128 128),Z244⟩,⟨(R Z1305 u93 93),(R Z5170 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2229 107),(R (R Z5695 u27 27) u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2867,(R Z7138 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z495,Z4294,Z495,Z495⟩,⟨(R (R Z1621 u91 91) u93 93),Z5273,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u109 Z2360 109),Z5807,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3074 u64 64),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4570,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,Z5398,Z1884,Z1884⟩,⟨Z2574,(R Z6364 u92 92),Z2574,Z2574⟩,⟨Z3326,(R Z7504 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R (R Z7711 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1128,(R Z5095 u78 78),Z1128,Z1128⟩,⟨Z2086,Z5633,Z2086,Z2086⟩,⟨Z2775,(R (R Z6958 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z285 72),Z3882,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2247 43),Z5756,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2937 113),(R Z7234 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4352,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1678,Z5299,Z1678,Z1678⟩,⟨(R (R Z2459 u16 16) u64 64),Z5835,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3119 45),(R Z7389 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z931,Z4610,Z931,Z931⟩,⟨Z1943,Z5435,Z1943,Z1943⟩,⟨Z2639,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2639,Z2639⟩,⟨Z3420,(R Z7567 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7771 u30 30),(R u65 Z128 65)⟩,⟨(R u23 Z1151 23),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5652,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u23 Z2796 23),(R Z6997 u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4160 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5209,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u45 Z2306 45),Z5772,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2975,(R (R Z7292 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4477 u27 27) u91 91),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1778,Z5346,Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z5859,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3189,(R (R Z7425 u30 30) u88 88),Z3189,Z3189⟩⟩,⟨⟨Z994,Z4680,Z994,Z994⟩,⟨Z1987,Z5475,Z1987,Z1987⟩,⟨Z2666,Z6779,Z2666,Z2666⟩,⟨Z3496,(R Z7601 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z3811,(R (R Z7811 u64 64) u128 128),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u23 Z1202 23),(R Z5154 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2210 43),(R (R Z5679 u27 27) u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2840,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4216,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5246,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2327 109),Z5789,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2996,(R (R Z7322 u16 16) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z775,(R (R Z4500 u27 27) u91 91),Z775,Z775⟩,⟨Z1850,Z5375,Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z6138,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R Z7455 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1018,Z4720,Z1018,Z1018⟩,⟨Z2022,Z5502,Z2022,Z2022⟩,⟨(R u49 Z2682 49),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3593,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34986 ok34986)
