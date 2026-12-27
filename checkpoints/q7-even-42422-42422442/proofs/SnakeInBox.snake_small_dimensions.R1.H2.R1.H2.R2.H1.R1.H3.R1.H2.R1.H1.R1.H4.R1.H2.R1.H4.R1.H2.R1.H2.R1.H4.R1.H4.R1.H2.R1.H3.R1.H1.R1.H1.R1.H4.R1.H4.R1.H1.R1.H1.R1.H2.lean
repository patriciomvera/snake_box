import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s9108 : Store4 := (node (node (node (node (node (lf 1106053) (lf 729111) (lf 1106053) (lf 1106053)) (node (lf 3691192343) (lf 909391) (lf 3691192343) (lf 3691192343)) (node (lf 7046832137) (lf 1523770) (lf 7046832137) (lf 7046832137)) (lf 1515703)) (node (node (lf 11208302727) (lf 1558312546783019034) (lf 11208302727) (lf 11208302727)) (node (lf 6789122479188201341064) (lf 1908921) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318390292645) (lf 1004399484933111844) (lf 97318390292645) (lf 97318390292645)) (lf 4228341815)) (node (node (lf 11476787339) (lf 2883672) (lf 11476787339) (lf 11476787339)) (node (lf 8191210140627843104910) (lf 3424567) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 102816619585683) (lf 801730904363253796) (lf 102816619585683) (lf 102816619585683)) (lf 1450145)) (node (node (lf 97316511015053) (lf 16443547813) (lf 97316511015053) (lf 97316511015053)) (node (lf 15436406918) (lf 3506559) (lf 15436406918) (lf 15436406918)) (node (lf 1098979476296319124) (lf 6789149506826970382372) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 8781650092566125297862))) (node (node (node (lf 1204359) (lf 1777815) (lf 1204359) (lf 1204359)) (node (lf 10268893319) (lf 16846315699) (lf 10268893319) (lf 10268893319)) (node (lf 128654404575370) (lf 113263388508236) (lf 128654404575370) (lf 128654404575370)) (lf 12416622745)) (node (node (lf 1677860873) (lf 2056413) (lf 1677860873) (lf 1677860873)) (node (lf 253979) (lf 16846315707) (lf 253979) (lf 253979)) (node (lf 792728653582860428) (lf 1004403883113906214) (lf 792728653582860428) (lf 792728653582860428)) (lf 516151)) (node (node (lf 95117487743109) (lf 1990885) (lf 95117487743109) (lf 95117487743109)) (node (lf 10805829785) (lf 3391829) (lf 10805829785) (lf 10805829785)) (node (lf 3825639475) (lf 855775199403425830) (lf 3825639475) (lf 3825639475)) (lf 117111747289221)) (node (node (lf 12013707411) (lf 15638257831) (lf 12013707411) (lf 12013707411)) (node (lf 7046750245) (lf 6715326495137909162008) (lf 7046750245) (lf 7046750245)) (node (lf 7010591510958326464662) (lf 7674638258362913259556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5436448785))) (node (node (node (lf 11074084997) (lf 729161) (lf 11074084997) (lf 11074084997)) (node (lf 10671546503) (lf 1103514964915290292) (lf 10671546503) (lf 10671546503)) (node (lf 3020251173) (lf 1004392885984198664) (lf 3020251173) (lf 3020251173)) (lf 855786745484361882)) (node (node (lf 84122371432581) (lf 1728667) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550660251) (lf 210014909087806) (lf 12550660251) (lf 12550660251)) (node (lf 4228210703) (lf 855771899257929736) (lf 4228210703) (lf 4228210703)) (lf 12819325087)) (node (node (lf 87420906365067) (lf 133056612319460) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517413499013) (lf 3440993) (lf 99517413499013) (lf 99517413499013)) (node (lf 3825639461) (lf 855780696961564720) (lf 3825639461) (lf 3825639461)) (lf 13893181639)) (node (node (lf 5704458261) (lf 16846266603) (lf 5704458261) (lf 5704458261)) (node (lf 3825606693) (lf 113259898847256) (lf 3825606693) (lf 3825606693)) (node (lf 9076653869361651826838) (lf 6789194543922755797030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1745107))) (node (node (node (lf 13221601413) (lf 14564368537) (lf 13221601413) (lf 13221601413)) (node (lf 10330573028832560988180) (lf 2023607) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7315267629) (lf 122607895838776) (lf 7315267629) (lf 7315267629)) (lf 483381)) (node (node (lf 900799099506311300) (lf 14832795852) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1288063580369010702) (lf 3359007) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11879686289) (lf 828750301896310798) (lf 11879686289) (lf 11879686289)) (lf 1564849)) (node (node (lf 927820697673220230) (lf 15638241445) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 125356406513796) (lf 3416479) (lf 125356406513796) (lf 125356406513796)) (node (lf 99517816152213) (lf 1062950677867495480) (lf 99517816152213) (lf 99517816152213)) (lf 128106595131529)) (node (node (lf 117108257235077) (lf 15772246187) (lf 117108257235077) (lf 117108257235077)) (node (lf 7046897701) (lf 1409068) (lf 7046897701) (lf 7046897701)) (node (lf 3825639449) (lf 8560118003799113007142) (lf 3825639449) (lf 3825639449)) (lf 8117540287063797563540)))) (node (node (node (node (lf 1138821) (lf 974931) (lf 1138821) (lf 1138821)) (node (lf 3691241495) (lf 16040935630) (lf 3691241495) (lf 3691241495)) (node (lf 102815948431499) (lf 112163608428616) (lf 102815948431499) (lf 102815948431499)) (lf 12416639129)) (node (node (lf 11208351879) (lf 1827037) (lf 11208351879) (lf 11208351879)) (node (lf 7969822190145161576596) (lf 1777849) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 130304007577771) (lf 1004403882979688484) (lf 130304007577771) (lf 130304007577771)) (lf 516155)) (node (node (lf 13624500363) (lf 2883664) (lf 13624500363) (lf 13624500363)) (node (lf 8191210140627843072142) (lf 3506487) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 133603213631667) (lf 828752502127525924) (lf 133603213631667) (lf 133603213631667)) (lf 104465954111648)) (node (node (lf 97316511015049) (lf 15369543845) (lf 97316511015049) (lf 97316511015049)) (node (lf 126456052375686) (lf 83572547584016) (lf 126456052375686) (lf 126456052375686)) (node (lf 1098979476296204436) (lf 7674593222366639472676) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 5436465229))) (node (node (node (lf 1204363) (lf 2023575) (lf 1204363) (lf 1204363)) (node (lf 12282175639) (lf 2007157) (lf 12282175639) (lf 12282175639)) (node (lf 128655344099466) (lf 1671244) (lf 128655344099466) (lf 128655344099466)) (lf 1515673)) (node (node (lf 40133852274697) (lf 1810587) (lf 40133852274697) (lf 40133852274697)) (node (lf 483355) (lf 16846250171) (lf 483355) (lf 483355)) (node (lf 1062946280693907620) (lf 1004403883784994864) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 4228309023)) (node (node (lf 112711552868493) (lf 1925351) (lf 112711552868493) (lf 112711552868493)) (node (lf 10805829777) (lf 3391835) (lf 10805829777) (lf 10805829777)) (node (lf 3557187621) (lf 828755800662409258) (lf 3557187621) (lf 3557187621)) (lf 125908377182341)) (node (node (lf 7748434236364146507923) (lf 15503777959) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825606695) (lf 98966247473176) (lf 3825606695) (lf 3825606695)) (node (lf 9076653869361651925158) (lf 8560081973902582349860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5436416017))) (node (node (node (lf 13221568645) (lf 729113) (lf 13221568645) (lf 13221568645)) (node (lf 12282224791) (lf 974903) (lf 12282224791) (lf 12282224791)) (node (lf 3020251149) (lf 1004399483054063624) (lf 3020251149) (lf 3020251149)) (lf 1126004372998078634)) (node (node (lf 110511187370117) (lf 2056347) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550627475) (lf 3522833) (lf 12550627475) (lf 12550627475)) (node (lf 7449436175) (lf 765699906978791436) (lf 7449436175) (lf 7449436175)) (lf 12819292319)) (node (node (lf 87420906365063) (lf 15906709733) (lf 87420906365063) (lf 87420906365063)) (node (lf 125906229502117) (lf 3514795) (lf 125906229502117) (lf 125906229502117)) (node (lf 3825639445) (lf 828760198708920370) (lf 3825639445) (lf 3825639445)) (lf 1035941177416278150)) (node (node (lf 5704687637) (lf 15906726091) (lf 5704687637) (lf 5704687637)) (node (lf 3288637449) (lf 1245208) (lf 3288637449) (lf 3288637449)) (node (lf 3825655861) (lf 7674638259462424887334) (lf 3825655861) (lf 3825655861)) (lf 1728659))) (node (node (node (lf 11074183301) (lf 14564270233) (lf 11074183301) (lf 11074183301)) (node (lf 10330573028832560988168) (lf 16577880247) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3020201997) (lf 116011228725310) (lf 3020201997) (lf 3020201997)) (lf 483373)) (node (node (lf 9597722763) (lf 1827023) (lf 9597722763) (lf 9597722763)) (node (lf 1288063580368977934) (lf 3490079) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1466419) (lf 855771899660582926) (lf 1466419) (lf 1466419)) (lf 1564833)) (node (node (lf 10035389090457605750796) (lf 16443613413) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 450599) (lf 3359103) (lf 450599) (lf 450599)) (node (lf 134702322458773) (lf 1098979474886524984) (lf 134702322458773) (lf 134702322458773)) (lf 1663051)) (node (node (lf 117110136316053) (lf 130307833233612) (lf 117110136316053) (lf 117110136316053)) (node (lf 7046733833) (lf 102266661453876) (lf 7046733833) (lf 7046733833)) (node (lf 12416639157) (lf 8781505954281794551846) (lf 12416639157) (lf 12416639157)) (lf 9003002018649834406036)))) (node (node (node (node (lf 1204357) (lf 974871) (lf 1204357) (lf 1204357)) (node (lf 10268893331) (lf 16040902862) (lf 10268893331) (lf 10268893331)) (node (lf 129205167038635) (lf 113263120072776) (lf 129205167038635) (lf 129205167038635)) (lf 12416622745)) (node (node (lf 11208417415) (lf 1810643) (lf 11208417415) (lf 11208417415)) (node (lf 7969822190145161576584) (lf 1108019664322756792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 95119232770189) (lf 1044957720103157796) (lf 95119232770189) (lf 95119232770189)) (lf 4228341791)) (node (node (lf 5167521805) (lf 1892581) (lf 5167521805) (lf 5167521805)) (node (lf 8191210140077751713934) (lf 3359035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1089971177462849682) (lf 792724804620124198) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 117111747322053)) (node (node (lf 114908697059465) (lf 16577798375) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288653861) (lf 86871082516496) (lf 3288653861) (lf 3288653861)) (node (lf 93696104730989123407855638) (lf 8560036937906308562980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5436465225))) (node (node (node (lf 80273610948740) (lf 9076798002143725928598) (lf 80273610948740) (lf 80273610948740)) (node (lf 10671546515) (lf 16443547861) (lf 10671546515) (lf 10671546515)) (node (lf 1417261) (lf 1687630) (lf 1417261) (lf 1417261)) (lf 94905178124557991190806554)) (node (node (lf 84122371432583) (lf 2056415) (lf 84122371432583) (lf 84122371432583)) (node (lf 10671579283) (lf 138004951548090) (lf 10671579283) (lf 10671579283)) (node (lf 1062946280693907596) (lf 1044957720908464176) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 516127)) (node (node (lf 918813498284261508) (lf 1990887) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 10805780625) (lf 3375457) (lf 10805780625) (lf 10805780625)) (node (lf 3557187605) (lf 1062942981286101034) (lf 3557187605) (lf 3557187605)) (lf 1026932878649892996)) (node (node (lf 1220629) (lf 15638257865) (lf 1220629) (lf 1220629)) (node (lf 7046832167) (lf 100065759117336) (lf 7046832167) (lf 7046832167)) (node (lf 9076653869361651925142) (lf 7674674287159932289060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 114912858317001))) (node (node (node (lf 10000375941) (lf 14564368585) (lf 10000375941) (lf 10000375941)) (node (lf 12282159239) (lf 2023667) (lf 12282159239) (lf 12282159239)) (node (lf 7315234859) (lf 1004403881100640264) (lf 7315234859) (lf 7315234859)) (lf 1126004372998078618)) (node (node (lf 110511187435657) (lf 9224371956932425629850) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550627467) (lf 3375385) (lf 12550627467) (lf 12550627467)) (node (lf 4228177935) (lf 828750301762093068) (lf 4228177935) (lf 4228177935)) (lf 105015911309471)) (node (node (lf 113810124972175) (lf 16443580645) (lf 113810124972175) (lf 113810124972175)) (node (lf 98967590576260) (lf 3539297) (lf 98967590576260) (lf 98967590576260)) (node (lf 7852204085) (lf 1098976176351641650) (lf 7852204085) (lf 7852204085)) (lf 128106595147973)) (node (node (lf 99516071190675) (lf 15906726059) (lf 99516071190675) (lf 99516071190675)) (node (lf 7046832165) (lf 100066161770526) (lf 7046832165) (lf 7046832165)) (node (lf 31339772813337) (lf 8560081975002093977638) (lf 31339772813337) (lf 31339772813337)) (lf 12544308436063486623764))) (node (node (node (lf 13221798021) (lf 1777817) (lf 13221798021) (lf 13221798021)) (node (lf 10330573028832560971784) (lf 16577781943) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7315234853) (lf 122608298491966) (lf 7315234853) (lf 7315234853)) (lf 434221)) (node (node (lf 11476770955) (lf 1826975) (lf 11476770955) (lf 11476770955)) (node (lf 8191075032088930599054) (lf 3522847) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 102816619602099) (lf 801728704534691860) (lf 102816619602099) (lf 102816619602099)) (lf 1515697)) (node (node (lf 10035389090457605750792) (lf 15906676933) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12215181446) (lf 3383707) (lf 12215181446) (lf 12215181446)) (node (lf 828761849185206420) (lf 1044939577892864062) (lf 828761849185206420) (lf 828761849185206420)) (lf 8707800064226900869260)) (node (node (lf 954862087049461892) (lf 130307833233580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825606665) (lf 1474612) (lf 3825606665) (lf 3825606665)) (node (lf 12416639157) (lf 7674674293757002055728) (lf 12416639157) (lf 12416639157)) (lf 9002984002601856041108)))) (node (node (node (node (lf 1138823) (lf 2023641) (lf 1138823) (lf 1138823)) (node (lf 10671562903) (lf 16443662515) (lf 10671562903) (lf 10671562903)) (node (lf 102266125508746) (lf 1638472) (lf 102266125508746) (lf 102266125508746)) (lf 1515701)) (node (node (lf 13356032135) (lf 1810635) (lf 13356032135) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 1007675) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 130303739125901) (lf 1004399485067329574) (lf 130303739125901) (lf 130303739125901)) (lf 4228309023)) (node (node (lf 95117487743115) (lf 1925349) (lf 95117487743115) (lf 95117487743115)) (node (lf 88521357598865) (lf 3547567) (lf 88521357598865) (lf 88521357598865)) (node (lf 1089973376486105234) (lf 828753601639153702) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 125908377247941)) (node (node (lf 10403094675) (lf 15638257863) (lf 10403094675) (lf 10403094675)) (node (lf 3825524773) (lf 1179664) (lf 3825524773) (lf 3825524773)) (node (lf 93696104730989123407757334) (lf 6789194542823244169252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5436448841))) (node (node (node (lf 10000343173) (lf 729173) (lf 10000343173) (lf 10000343173)) (node (lf 12282159251) (lf 16443416757) (lf 12282159251) (lf 12282159251)) (node (lf 3288703019) (lf 1736788) (lf 3288703019) (lf 3288703019)) (lf 102816351084699)) (node (node (lf 110511187370119) (lf 1826971) (lf 110511187370119) (lf 110511187370119)) (node (lf 10671579275) (lf 210014909153342) (lf 10671579275) (lf 10671579275)) (node (lf 1062946280693858444) (lf 1044957721445335096) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12819325111)) (node (node (lf 2080514063) (lf 1990891) (lf 2080514063) (lf 2080514063)) (node (lf 88521290481808) (lf 3408225) (lf 88521290481808) (lf 88521290481808)) (node (lf 7852171315) (lf 828759099197292592) (lf 7852171315) (lf 7852171315)) (lf 1026937276696404100)) (node (node (lf 3556974613) (lf 128108541542600) (lf 3556974613) (lf 3556974613)) (node (lf 7046897703) (lf 102264782405656) (lf 7046897703) (lf 7046897703)) (node (lf 9076626847213796245654) (lf 8560118002699601379364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 696403))) (node (node (node (lf 11074117765) (lf 1777877) (lf 11074117765) (lf 11074117765)) (node (lf 10330428896601853558792) (lf 2023655) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3288702989) (lf 1044957718224109576) (lf 3288702989) (lf 3288702989)) (lf 1126004372998013082)) (node (node (lf 684626317392527492) (lf 14832804045) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1288063580369010710) (lf 3424537) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 401425) (lf 1062937482385784844) (lf 401425) (lf 401425)) (lf 1564857)) (node (node (lf 711647915559436422) (lf 15638241477) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 125355869642884) (lf 3449251) (lf 125355869642884) (lf 125355869642884)) (node (lf 7852171301) (lf 855785095008075832) (lf 7852171301) (lf 7852171301)) (lf 128107668906181)) (node (node (lf 117108257235091) (lf 16846250155) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825508361) (lf 1294366) (lf 3825508361) (lf 3825508361)) (node (lf 3825655833) (lf 7674674288259443916838) (lf 3825655833) (lf 3825655833)) (lf 9003002018649834406084))) (node (node (node (lf 9597689991) (lf 1007643) (lf 9597689991) (lf 9597689991)) (node (lf 88520954929301) (lf 2007273) (lf 88520954929301) (lf 88520954929301)) (node (lf 7315234829) (lf 1004393987374891044) (lf 7315234829) (lf 7315234829)) (lf 1564735)) (node (node (lf 10403045515) (lf 23623041104) (lf 10403045515) (lf 10403045515)) (node (lf 8191210140627843104918) (lf 3359031) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 133603213615283) (lf 828750302298963988) (lf 133603213615283) (lf 133603213615283)) (lf 1515681)) (node (node (lf 79724190736521) (lf 15906676901) (lf 79724190736521) (lf 79724190736521)) (node (lf 15436529831) (lf 3441023) (lf 15436529831) (lf 15436529831)) (node (lf 1098979476296319140) (lf 6494001601647080685604) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8707854109071898083468)) (node (node (lf 2080579607) (lf 1957999) (lf 2080579607) (lf 2080579607)) (node (lf 7046897713) (lf 1490998) (lf 7046897713) (lf 7046897713)) (node (lf 12416639129) (lf 8560118009296671146032) (lf 12416639129) (lf 12416639129)) (lf 974937)))))
set_option maxRecDepth 524288 in
private def p9108 : Prog := (q (q (ReplayFast.packedGroup 6 0x45419b4113823e044c1a6412387120782090c1390196070a08ec28f03a101d614781c6807309840ad4037810a01d401b4021811605c405280a3004200e208dc245035504660da8398822f099413381d5042e073a019c055039900be0178033001a098c104411183020a640b6410f83fa064c007807c81e7091413482910549037e00f80c2807b0a640be4027804e038201bc1890721005e00b834f021e046408b8036802f005c1a1811d0222046c01bc359069600f419a4017802e0cd4089811f06960d640918339006e090200bc01701ae091c12f8359022a047c1a582bb066900de0988135069604841a3400784ae073a001c007000600da06dc29301bd016e0798024807f036c04e805a803f08740c580a50146007c007803e82cb07cc0f8807c82b7056c0b241c7843207ea080c1010521042e1b3836f01da0d8206dc1e9048500ae0f5802a817706a406d837a816f02dc126829b021502ce1468217038d01ae059806a808709e40214049859a06b40eb80bb009e0122096c12d047e04a205dc39d03ae06b410280ba83db096c1484141828205b20b3c17702cd026e014809a83a3085c1d2409b82ee026a035c14100d507260e481f880bb07b40e8402b8056017200dc069003601f2127c25d04b60e8a115c025045506ae125827c802b00540264057803e015a0cac171016e0a6c0a341658036036206fc19503560592012c0dd01be0094135410b81c200940b640438086042a120c1b906ad08fe12f80d8843f09d413d420b8492093c13d42098206065a05cc26101b1012610f80b8808f011c024800c80d702140354207840e082a04cc0810131035600880d48083010408341e582f608220f1c087019208fa093c1a50705040610b81f881f70e4c1cf81a081e70404079403d807a049a079c0f301f5040613480de81e7040418b80f30649040607a810081f70c8418980fb0659040608083108047008c06e4039801e00e207ec26904a103de0f180fd04e60cac07380f7048103f60f18321064603ac07e831f03ca0c42139c0e501e203cc19481e5062909060f1832703ca0c4a0f3c02101b90796010826901c1078e0f1832f065603d419141e383c60cb407c832083c703c407f8324824709d4091827283b30a041584145850e0512033c06706060794184406783c6079c182403f80ce00fc00641cd812606cc06580c28027004c12b81d90399027604e82d48457036c1a34229807a0132071c2ab048102fe114822b032d02c613580e2802b005400c81f880a302340288059811a030c0608091059100ee01d805880ff02c4060407180fe01c2046c0ad011a02fa144c2890289099e1338265041904260018108824f049c1c64175820a094204cc06f0131025e014809680e301c41d4416b836605aa04cc17501310aee01e810885570aac16642b5857e0ad205dc1ad017508261048207035e0e6a0cac2c305820aec16f8194857b09740e641d383a608320efc08b014907460e881de8417082c051428b810e02920f7c28b03dd0aae0eb839d032b0b5c0d3416b816204f40b5819503220aac13940c581620312047c095011d0ae60d681f4855f0e7c120423b827a02da0e3c1c70745023e047800c83ff08640ff41678526059a10ac2d90429088616e82c4842b0b2c11041c5842a08dc0e24201810e02fa0fec18305a501ae0f9806a83f307c40fc41e183e207f20efc23b03c1064e0458192818708f406140bd847a02f205fc23d017d030611e80c082d706d40b541218242077a062c23d018907fe05180a500ee0e0a0d2c23d0741014e0bb839680a30144029800c83430a9c0d08293055d029e15380ab034a0ae410081ff014d0ace09b80db068905a6153816883eb02a415e41ef83de01b40fa409d858e0aca04bc09d0402025a0b3c1a902cd07160f881c4872f02041d4416781b6059a0fdc1f103f505ae11e8093016203120b4c1a3055d02de0b4820b02d5029e05380b6872b08a41158194870f08f41ca421b806a086a1c1c031005a003215fc2dd057d0b5e10f83968297052c1a141a7834e0e0a0fdc07b03f508fe11e82d6842308440f5823e85af06c41c342bd872601fc16a80b7058e0af2160c2d705810ea6109839301320b4415bc2d7056d0e9e14b829504a10e960f8823703f507de0f881fa838b07140fb43a383e207da05dc04f01750e4610e80a285b708f40d98093017d0ae612082cd05ba0ae416d839085a7087416943a1815e014405e439f859a0e7616e82da873704f40b643998532024c0bec13d02fa05b21cbc29303560aba1cac1b501260e1a1c9c21304810e3e10e818b071d0a160f7820f03ea0a141c24391840a02da1c7c0c9010e028a169c08b01450aee16982ba84d70a5c135427380820422135c26b0419098e05a80b30019007600e826301b109c613882730469077e1c780d7048a091c0ef438f8002000c070824b02110e3613a81088717007413181cc844f007413181ce83bf0384003810883bb077c11381dc8713007413180d685c3008c07041d785ba0ae20eac1d703aa0832154c2ab05520942164c0af0019086e10d80a4850b0b3c141c2d90591081610282ae84670a1412582828327060c10e80a4814f0abc15d82d305c102860538209014106460c9823303210e1e05880be870b083c1204383810602da1c0c0690289) (ReplayFast.packedGroup 6 0x39c0e080f6800b000c06781c10012003c00181bb003607c410e80030032001c00580f7000a005405780b3018208dc14f81f7022a071404f80ea800700040048013003a0084179802905ee06bc0d6804f0662000c19d402185c60ae4172401d85fe004c00c800f03e2085c17981770039004e0098009003206bc08b802101e1004e00c800f0002004c17f82f705fa05cc04180de803b0c64115400b816a002c01d40038006015a00cc001031606f40df81b703020a8c150801d003200941c982cd057e020417a402583520ba200ec1ad00330d4418d831d06ba03b40128348802b079c02d4007843200740174005800e001400c4007802a03ba002c237072a02fc0a28103000a0134003825b003d007600e8039017207e400281450729006610c8237072a00640f080790702082c0034019806e072c00c801e806f0134003825d003d00be10c801d022a07841ca807901860e02010c219023a01ac04581c1028e009c14c822d005e0082015c023004e0a64111822d045e0a940b8819701d2025a011c143016d005e03d8219051e058c00b81608037061403d828f002601d40b181610376070400d80be803f04a4097810504f5006e082818f027e0a3c10b815901a2034c09281d103c200cc08483a704da0a9200bc1590245003e18780170092003a00bc2e7001e007c187820f004601cc14280e502ae053c0388017005603340c583530686006c19f402b81c60bb200bc30f001e008c0728071003e005c179402385fa007e0078009061e0e1416681d70152083c00f81a705fd007e0c382cf050604f40d781e504760a640c880a5007a036c04a80e10496035c08180f4802300e400880a0802f062c10e80cd005a043c14c81fd00160014034808f00560382004c0090601003e00082f68013000405382f6800f03f409740018002005c0078007010e032410e800905fe06e4159400f80c20002004c23d0046041c012400785ce000400b803702da03240438007017a02b40934007847a021c10e80c9031600b41c7816d001e059405881a503fe05b402f806300ca015404380c90316031c1c7800f043a078c11e807d003e00240218239000e08740f6823f007e0a5c04e82a4807f010412380f9007d002610e824d052a0022021c05f00c601940078165008a001c03380510256010c11a4051801e04b406a8134800f07741138007015d01160f6823f04e2010414b816680830944129803e806f03240438037024e05b201fc063015d005e0ad8001802e000417e82f307260b4415b806f0089005e00b82e68077040c06c40278532009c0b840178002005c109839305a20adc01d811f05fe026417e403b802e000401f839305a20adc109800105fe026407d82fa802f01040d8811f00fe005c01d82ec80830004175819905dd00fe06581b303020232019c38b021500260f9800880570a5c0794001800200ac17982f90426061c019813705cd00ae00082f305f2084c1c98187059a0afc01982e70056020417f402b87260b341ce8221059e06cc049811902220c0409d80ab054e068c0b4818d05620764101813304fe0c3410a803f0056076c185805d060d00ce080812105fe06c40988300802f008c06e809101890006000801705fe0b9c17982130135005e086816b03360c02000c0010196061c17f803300fe06c402c8017007708cc1788281017500ce0cd818705de005e0bb80168003032c08680ff070e05ec0d98051039a00cc0498041000200ec14c817105c2046c0894131855e0682013c1f1042e009a008c0110171023e047816e825709dc156411f81960e1a08ec17f019a04e408bc1af03850426154810882170af4097410982ea065a060c219018103ce12680f2802f043400b406b80ee01aa009c189043a0a3c03d811d029602841038012818301e4060401380260a92041c13b01050296084815e8113040c096402d811200b4052410983de0572013c20d04d6009a078c18301160a6401e80f08013002404281d2820f08c405e40fd845204aa04bc10501f901160bc8096807f011401f409b81360ad40404101819604e407fc1b302f6070a07cc03504dd03d6068808e81b7096406d407f819601fa078c141021d03be0978129049e087a046c3870119035e08480d681bf03bc0a480df02a205541a0803906a903be1a98131029a053c19f803906b5037e1a98153067903660c88289032d030e12480d8811b023404980c302fa047c1704031819a00c405040618192021c06f82008077018401d40e78072039a075c11704dd03a612b8255074500ae015821081cf0074130810081cb05540a9828481b7098415240b3846e02ca041c08301b500fe0f4803e818308dc0e440af818202bc08580eb01de0daa060c0c101ea03c407c837481830d841af80ff06c902be07280e901cd010602080c1015e041a0bec093032901fe0d8805500fd05b60c5821d01920a2a063c0c7010e086a0a5c28f0432052a04ec223044a099a015c09d0055059e13382a481cf039c1bf415b810e03240d980df05b501260248384829701ec0f0414782fe077a08ec07b023904d609a837d06ee03941b64135826a0da40758362826b039c0788372810302040b3413182960d4a08fc24d053a051c0b640f586f203d41b8409b8102026a02cc02301ba000402c411584320e8a089c1130666)) (q (ReplayFast.packedGroup 2 0x1ec006804701110016004800f000a000c09c80190386067c17981f505ed001600181390032085c00d80310142028c0168005006a0214023803303c20a34008801e800b000c09c804b0032087401880a1014604b404281030705000e0008003019e087400c8009001e006c002808b035e008c01580270446) (q (ReplayFast.packedGroup 1 0x1400180cd000f0ae417940058012000c09c8019038606bc003800500da067c17981f500a60bd2003c009000a003c001813900320874016807900ee) (ReplayFast.packedGroup 0 0x105ee000c0ce82fd001e001c0c2810d002d000e17c800105ee))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9108 : (runProg 5 (evenMask 217) (s9108,get4 s9108 0) p9108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h64 h78 h84 h87 h96 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have u14 := (R (R (R (R (R Z5188 u56 56) u62 62) u78 78) u120 120) u126 126)
  have u20 := (R (R (R (R (R Z5413 u56 56) u62 62) u84 84) u120 120) u126 126)
  have u48 := (R (R (R (R (R Z5864 u56 56) u62 62) u112 112) u120 120) u126 126)
  have u63 := (R (R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126) u127 127)
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have good : Claims4 f s9108 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z2214 43),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u43 Z522 43),(R u63 (R u23 Z2807 23) 63),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u20 Z1008 20),(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u124 (R u96 Z1446 96) 124)⟩,⟨⟨(R u65 Z117 65),(R (R (R u45 Z2312 45) u46 46) u47 47),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z612,(R u128 (R u124 Z3096 124) 128),Z612,Z612⟩,⟨Z1122,Z6304,Z1122,Z1122⟩,(R u63 Z1585 63)⟩,⟨⟨(R u65 Z232 65),(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z774,Z3575,Z774,Z774⟩,⟨Z1292,(R Z7296 u16 16),Z1292,Z1292⟩,(R u128 (R u96 Z1671 96) 128)⟩,⟨⟨Z382,(R u113 Z2557 113),Z382,Z382⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z3885,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R Z1356 u94 94),Z7401,(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2043⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u107 Z2230 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u107 Z547 107),(R u113 Z2937 113),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5819 u56 56) u120 120),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u124 Z1455 124)⟩,⟨⟨(R u20 Z158 20),(R u109 Z2316 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u109 Z3150 109),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1142 u94 94),Z6364,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u63 (R u23 Z1590 23) 63)⟩,⟨⟨Z285,(R u113 Z2508 113),Z285,Z285⟩,⟨(R u96 Z809 96),Z3708,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u30 Z1308 30),(R Z7312 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,Z1775⟩,⟨⟨(R u65 Z440 65),(R u113 Z2605 113),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z993 20),Z4925,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1407,Z7428,Z1407,Z1407⟩,(R u48 Z2064 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u48 (R u43 Z2247 43) 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u107 Z556 107),(R Z2997 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1100 30),Z5972,(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R Z1513 u94 94)⟩,⟨⟨Z178,(R u109 Z2324 109),Z178,Z178⟩,⟨(R u109 Z660 109),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1162 23),(R Z6771 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u96 Z1601 96)⟩,⟨⟨Z328,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z328,Z328⟩,⟨Z926,Z3760,Z926,Z926⟩,⟨(R u30 Z1318 30),(R Z7335 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z1815 107)⟩,⟨⟨(R u14 Z472 14),(R u113 Z2712 113),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u20 Z1000 20),(R (R Z5038 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1411,Z7502,Z1411,Z1411⟩,(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u107 Z2272 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z588 u16 16),(R u124 (R u107 Z3035 107) 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1110 30),(R Z6256 u16 16),(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R u30 (R u14 Z1525 14) 30)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z748 u16 16) u47 47),Z3460,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u96 Z1241 96),(R Z7058 u16 16),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u128 (R u96 Z1660 96) 128)⟩,⟨⟨(R Z349 u87 87),(R u113 Z2552 113),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z933 u81 81) u84 84),Z3875,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1341,(R Z7358 u16 16),Z1341,Z1341⟩,Z1879⟩,⟨⟨Z500,(R u113 Z2726 113),Z500,Z500⟩,⟨(R u20 Z1004 20),(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u20 Z1427 20),Z7526,(R u20 Z1427 20),(R u20 Z1427 20)⟩,Z2203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u43 Z2217 43),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u43 Z531 43),(R (R (R Z2837 u87 87) u120 120) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1076,(R (R Z5792 u56 56) u120 120),Z1076,Z1076⟩,(R u124 Z1449 124)⟩,⟨⟨(R u65 Z126 65),(R u109 Z2313 109),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z614,(R u128 (R u124 Z3097 124) 128),Z614,Z614⟩,⟨Z1125,Z6312,Z1125,Z1125⟩,(R u63 (R u23 Z1587 23) 63)⟩,⟨⟨(R u65 Z239 65),(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z775,Z3578,Z775,Z775⟩,⟨Z1293,(R Z7297 u16 16),Z1293,Z1293⟩,(R u96 (R Z1672 u94 94) 96)⟩,⟨⟨Z385,(R u113 Z2558 113),Z385,Z385⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z4749 u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1359 u94 94),Z7405,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u48 Z2051 48)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z2240 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u107 Z548 107),Z2946,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R (R (R Z5833 u56 56) u62 62) u120 120) u126 126),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,(R u124 (R u96 Z1458 96) 124)⟩,⟨⟨Z159,(R u109 Z2317 109),Z159,Z159⟩,⟨(R u45 (R u14 Z628 14) 45),(R u109 Z3151 109),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1143 u94 94),Z6456,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u63 Z1591 63)⟩,⟨⟨Z289,(R u113 Z2511 113),Z289,Z289⟩,⟨(R u96 Z811 96),Z3735,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u30 Z1312 30),(R Z7322 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,Z1777⟩,⟨⟨Z455,(R u113 Z2617 113),Z455,Z455⟩,⟨(R u20 Z994 20),(R (R Z4989 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1408,Z7429,Z1408,Z1408⟩,(R u48 Z2067 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u48 (R u43 Z2249 43) 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u107 Z557 107),(R u63 (R u43 Z3018 43) 63),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1103 30),Z5984,(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R Z1514 u94 94)⟩,⟨⟨Z182,(R u109 Z2327 109),Z182,Z182⟩,⟨(R u109 Z663 109),Z3399,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1164 23),(R Z6919 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u96 Z1604 96)⟩,⟨⟨Z331,(R u113 Z2549 113),Z331,Z331⟩,⟨Z927,Z3763,Z927,Z927⟩,⟨(R u30 Z1319 30),(R Z7343 u16 16),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R Z1833 u97 97)⟩,⟨⟨(R u14 Z478 14),(R u113 Z2713 113),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u20 Z1001 20),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u20 Z1415 20),Z7506,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u107 Z2277 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z590 u16 16),(R u107 Z3041 107),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1112 30),(R Z6262 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u30 (R u14 Z1527 14) 30)⟩,⟨⟨(R u65 Z221 65),(R u109 (R u107 Z2419 107) 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z749 u16 16) u47 47),Z3465,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1254,(R Z7060 u16 16),Z1254,Z1254⟩,(R u128 (R u96 Z1661 96) 128)⟩,⟨⟨(R Z377 u16 16),(R u113 Z2553 113),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 (R u20 Z941 20) 23),Z3880,(R u23 (R u20 Z941 20) 23),(R u23 (R u20 Z941 20) 23)⟩,⟨Z1353,(R Z7360 u16 16),Z1353,Z1353⟩,Z1890⟩,⟨⟨Z501,(R (R Z2781 u120 120) u126 126),Z501,Z501⟩,⟨(R u20 Z1005 20),(R (R Z5604 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u96 Z1440 96),Z7543,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z2224 43),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u107 Z542 107),(R (R (R Z2838 u87 87) u120 120) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1077,(R (R Z5798 u56 56) u120 120),Z1077,Z1077⟩,(R u96 Z1451 96)⟩,⟨⟨(R u65 Z128 65),(R u109 Z2314 109),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z616,(R u124 Z3102 124),Z616,Z616⟩,⟨Z1127,Z6332,Z1127,Z1127⟩,(R u63 Z1588 63)⟩,⟨⟨(R u14 Z262 14),(R u113 Z2506 113),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z776,Z3589,Z776,Z776⟩,⟨(R Z1304 u81 81),(R Z7308 u16 16),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z1768⟩,⟨⟨Z386,(R u113 Z2603 113),Z386,Z386⟩,⟨(R u20 Z990 20),(R (R Z4782 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1383,Z7406,Z1383,Z1383⟩,(R u48 Z2054 48)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u107 Z2241 107),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u107 Z551 107),(R u124 Z2986 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1095,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z1095,Z1095⟩,Z1492⟩,⟨⟨Z172,(R u109 Z2320 109),Z172,Z172⟩,⟨(R u109 Z657 109),(R (R Z3153 u126 126) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1145 u94 94),Z6476,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u63 (R u23 Z1592 23) 63)⟩,⟨⟨(R Z295 u78 78),(R u113 Z2512 113),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u96 Z820 96),Z3758,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u30 Z1313 30),(R Z7328 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R Z1780 u97 97)⟩,⟨⟨Z459,(R u124 Z2662 124),Z459,Z459⟩,⟨(R u20 Z996 20),(R (R Z5000 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1409,Z7447,Z1409,Z1409⟩,Z2076⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u107 Z2270 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u107 Z558 107),(R u124 (R u107 Z3028 107) 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1104 30),Z5992,(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R Z1515 u94 94)⟩,⟨⟨Z185,(R u109 Z2328 109),Z185,Z185⟩,⟨(R u109 Z664 109),Z3432,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1165 23),(R Z6922 u16 16),(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z1610⟩,⟨⟨Z335,(R u113 Z2550 113),Z335,Z335⟩,⟨(R (R Z930 u81 81) u84 84),Z3764,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u30 Z1320 30),(R Z7351 u16 16),(R u30 Z1320 30),(R u30 Z1320 30)⟩,Z1866⟩,⟨⟨Z488,(R u113 Z2714 113),Z488,Z488⟩,⟨(R u20 Z1002 20),(R (R Z5256 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1416,Z7507,Z1416,Z1416⟩,(R Z2178 u46 46)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 (R u107 Z2278 107) 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z591 u16 16),(R u107 Z3045 107),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1113 30),(R Z6264 u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u30 (R u14 Z1536 14) 30)⟩,⟨⟨(R u65 Z226 65),(R u109 (R u107 Z2421 107) 109),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z772,Z3467,Z772,Z772⟩,⟨Z1281,(R Z7177 u16 16),Z1281,Z1281⟩,(R u128 (R u96 Z1669 96) 128)⟩,⟨⟨(R Z378 u16 16),(R u113 Z2554 113),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z3881,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R Z1354 u94 94),(R Z7372 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z1992⟩,⟨⟨(R Z510 u78 78),(R (R Z2782 u120 120) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u20 Z1006 20),(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u124 Z1443 124),Z7646,(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z2229 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u107 Z545 107),(R u113 Z2928 113),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,(R u124 (R u96 Z1452 96) 124)⟩,⟨⟨(R u65 Z130 65),(R u109 Z2315 109),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z617,(R u63 (R u45 Z3121 45) 63),Z617,Z617⟩,⟨Z1131,Z6356,Z1131,Z1131⟩,(R u23 Z1589 23)⟩,⟨⟨Z276,(R u113 Z2507 113),Z276,Z276⟩,⟨Z808,Z3620,Z808,Z808⟩,⟨(R Z1305 u81 81),(R Z7310 u16 16),(R Z1305 u81 81),(R Z1305 u81 81)⟩,Z1774⟩,⟨⟨(R u65 Z437 65),(R u113 Z2604 113),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z991 20),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1385,Z7424,Z1385,Z1385⟩,(R u48 Z2060 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u48 (R u43 Z2243 43) 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u107 Z554 107),(R u124 Z2988 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1097 30),(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),(R u30 Z1097 30),(R u30 Z1097 30)⟩,Z1509⟩,⟨⟨Z176,(R u109 Z2321 109),Z176,Z176⟩,⟨(R u109 Z659 109),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1147 u94 94),Z6552,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u96 Z1599 96)⟩,⟨⟨(R u23 Z308 23),(R u113 Z2515 113),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z825 u78 78) u112 112),Z3759,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u30 Z1314 30),(R Z7333 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R Z1781 u97 97)⟩,⟨⟨(R u14 Z471 14),(R (R Z2677 u84 84) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u20 Z998 20),(R (R Z5010 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1410,Z7448,Z1410,Z1410⟩,(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R u107 Z2271 107) 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z586 u16 16),(R u124 (R u107 Z3033 107) 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1109 30),Z6012,(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R Z1516 u94 94)⟩,⟨⟨(R Z188 u84 84),(R u109 Z2360 109),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z747 u16 16) u47 47),Z3434,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u23 (R u20 Z1207 20) 23),(R Z6928 u16 16),(R u23 (R u20 Z1207 20) 23),(R u23 (R u20 Z1207 20) 23)⟩,(R u128 (R u96 Z1658 96) 128)⟩,⟨⟨(R Z347 u87 87),(R u113 Z2551 113),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z932 u81 81) u84 84),Z3861,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u30 Z1325 30),(R Z7354 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,Z1877⟩,⟨⟨Z489,(R u113 Z2725 113),Z489,Z489⟩,⟨(R u20 Z1003 20),(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u20 Z1421 20),Z7525,(R u20 Z1421 20),(R u20 Z1421 20)⟩,Z2202⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 Z2311 45),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z592,(R u128 (R u124 Z3089 124) 128),Z592,Z592⟩,⟨(R u30 Z1115 30),Z6296,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z1572⟩,⟨⟨(R u65 Z231 65),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z773,Z3572,Z773,Z773⟩,⟨Z1287,(R Z7178 u16 16),Z1287,Z1287⟩,(R u128 (R u96 Z1670 96) 128)⟩,⟨⟨Z380,(R u113 Z2555 113),Z380,Z380⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z3883,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R Z1355 u94 94),Z7399,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z1995⟩,⟨⟨(R u43 Z519 43),Z2787,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u20 Z1007 20),(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u96 Z1445 96),Z7647,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u43 Z2213 43)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9108 ok9108)
