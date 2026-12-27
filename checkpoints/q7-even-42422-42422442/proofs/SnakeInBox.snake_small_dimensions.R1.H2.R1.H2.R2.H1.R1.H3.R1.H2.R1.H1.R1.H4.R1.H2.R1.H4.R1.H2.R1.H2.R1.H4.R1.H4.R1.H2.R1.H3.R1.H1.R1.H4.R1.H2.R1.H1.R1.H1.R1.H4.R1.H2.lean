import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s23457 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175226662928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653868811560468630) (lf 1144014369366425654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 134151425392676) (lf 1876163) (lf 1876163)) (lf 3457359)) (node (node (lf 116558434312338) (lf 7084261376612771282968) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115557171377) (lf 9372026958916594040896) (lf 106115557171377) (lf 106115557171377)) (node (lf 9224444023324234301610) (lf 17181868148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10939105296)) (node (node (lf 11275640994) (lf 7084306415907579953182) (lf 11275640994) (lf 11275640994)) (node (lf 100948774286038799349235726) (lf 950362887279837232) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443654372) (lf 8781695105466144456742) (lf 16443654372) (lf 16443654372)) (lf 900812295390167080)) (node (node (lf 12819243151) (lf 7379562412976084877352) (lf 12819243151) (lf 12819243151)) (node (lf 2023575) (lf 103363622961166) (lf 2023575) (lf 2023575)) (node (lf 141304291655872) (lf 846777896961278002) (lf 141304291655872) (lf 141304291655872)) (lf 1080969474624847936))) (node (node (node (lf 11208302727) (lf 113254932512784) (lf 11208302727) (lf 11208302727)) (node (lf 94905178124558541550600218) (lf 8855392018564662329398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 129753781469226) (lf 7315693637) (lf 7315693637)) (lf 3440993)) (node (node (lf 1253401) (lf 864774695634173976) (lf 1253401) (lf 1253401)) (node (lf 11953940559313576148996) (lf 954876378753957966) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718443) (lf 6567833613938326896676) (lf 17114718443) (lf 17114718443)) (lf 139648916504592)) (node (node (lf 26940786663433) (lf 7084369466302363254814) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 7674485120582419595272) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114783975) (lf 846777896424407082) (lf 17114783975) (lf 17114783975)) (lf 113262784528428)) (node (node (lf 62125695672361) (lf 864791188308672556) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272265) (lf 9002866869972572291086) (lf 15101272265) (lf 15101272265)) (node (lf 3375385) (lf 140750106329148) (lf 3375385) (lf 3375385)) (lf 1080977167783411747))) (node (node (node (lf 109961364447366) (lf 113254932627472) (lf 109961364447366) (lf 109961364447366)) (node (lf 35738356244511) (lf 1008916274136809530) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274535) (lf 134152364916786) (lf 7047274535) (lf 7047274535)) (lf 3441009)) (node (node (lf 972878684850667656) (lf 900803493190123544) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120437257) (lf 846751502306869256) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577312605488242360368) (lf 846777896021753892) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1008913529116033048)) (node (node (lf 101716168319113) (lf 864777997927317534) (lf 101716168319113) (lf 101716168319113)) (node (lf 696403) (lf 8707601867903835865096) (lf 696403) (lf 696403)) (node (lf 17114816747) (lf 9003074050948594499626) (lf 17114816747) (lf 17114816747)) (lf 900827140072210486)) (node (node (lf 133053122240674) (lf 927847081589604396) (lf 133053122240674) (lf 133053122240674)) (node (lf 1728667) (lf 828752501322055700) (lf 1728667) (lf 1728667)) (node (lf 3375413) (lf 8560226102284798001212) (lf 3375413) (lf 3375413)) (lf 123158389522528))) (node (node (node (lf 10035389090457605750792) (lf 1080977167783411728) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819292319) (lf 1144046255204073530) (lf 12819292319) (lf 12819292319)) (node (lf 1080992019110461608) (lf 17181409340) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3441021)) (node (node (lf 10551960982613777367054) (lf 8855337958876459368472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262138234951729288) (lf 1004396186398179364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9445818464107210014896) (lf 8707908128071660404772) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 900809546275553310)) (node (node (lf 33538393350187) (lf 8855446048566051340318) (lf 33538393350187) (lf 33538393350187)) (node (lf 729111) (lf 846777894142705672) (lf 729111) (lf 729111)) (node (lf 141304358985967) (lf 9002857881465015205936) (lf 141304358985967) (lf 141304358985967)) (lf 116561319460922)) (node (node (lf 1387172460931350548) (lf 1008922871206674476) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1843297) (lf 1098979474081218580) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1153051259730493502) (lf 3408193) (lf 3408193)) (lf 927825091356721168)))) (node (node (node (node (lf 1335443) (lf 864783491727163408) (lf 1335443) (lf 1335443)) (node (lf 106115288604825) (lf 8855301946572114755638) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892547) (lf 97867675353126) (lf 1892547) (lf 1892547)) (lf 3424597)) (node (node (lf 1677910023) (lf 8855148807692109463576) (lf 1677910023) (lf 1677910023)) (node (lf 869299194305118384) (lf 927851482454802504) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175177963) (lf 8781397866791225835556) (lf 16175177963) (lf 16175177963)) (lf 10939219984)) (node (node (lf 1368103) (lf 9371702681051725103134) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 1044951123838697520) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443539668) (lf 6936768498711723900970) (lf 16443539668) (lf 16443539668)) (lf 92369916461096)) (node (node (lf 16040419471) (lf 864783495485456424) (lf 16040419471) (lf 16040419471)) (node (lf 5973385289) (lf 17181032462) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 8707709977384637136946) (lf 3162371) (lf 3162371)) (lf 1144019869408149568))) (node (node (node (lf 7305658333200028598407) (lf 139646432804880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35738222026797) (lf 1008906380142968886) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 103365904662576) (lf 15906709733) (lf 15906709733)) (lf 3539297)) (node (node (lf 10330573011789929414664) (lf 1008889885857513496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15369674949) (lf 9372026966613175435342) (lf 15369674949) (lf 15369674949)) (node (lf 1974385) (lf 7231916400593078714404) (lf 1974385) (lf 1974385)) (lf 89620398571544)) (node (node (lf 57727649128485) (lf 819742001653530654) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 12349145096) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872496543863466164312) (lf 7231970447087142141994) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 123158389325868)) (node (node (lf 35737416572945) (lf 1008906378532012076) (lf 35737416572945) (lf 35737416572945)) (node (lf 1007709) (lf 1153051256509267982) (lf 1007709) (lf 1007709)) (node (lf 3522841) (lf 1099005864776204392) (lf 3522841) (lf 3522841)) (lf 1144027568137027662))) (node (node (node (lf 5033287691) (lf 8053538832) (lf 5033287691) (lf 5033287691)) (node (lf 69823350956063) (lf 954876376337989690) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257831) (lf 13154844740) (lf 15638257831) (lf 15638257831)) (lf 3375481)) (node (node (lf 2080595979) (lf 1080947480969297944) (lf 2080595979) (lf 2080595979)) (node (lf 99135164195684672269221896) (lf 14966620196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 141303419363505) (lf 140749837729828) (lf 141303419363505) (lf 141303419363505)) (lf 89620399194136)) (node (node (lf 128105521225897) (lf 8265042151815214858270) (lf 128105521225897) (lf 128105521225897)) (node (lf 1728659) (lf 6936723444023752441864) (lf 1728659) (lf 1728659)) (node (lf 1711434936395595836) (lf 8707664940288851722288) (lf 1711434936395595836) (lf 1711434936395595836)) (lf 1080963977066709046)) (node (node (lf 4094058517) (lf 105561169854508) (lf 4094058517) (lf 4094058517)) (node (lf 1126021966727823514) (lf 1153011674492731412) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3522869) (lf 1153035866433257532) (lf 3522869) (lf 3522869)) (lf 131954482544752))) (node (node (node (lf 1204243) (lf 116556286296080) (lf 1204243) (lf 1204243)) (node (lf 1144019871287656606) (lf 8265042170506912530496) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925227) (lf 17181425726) (lf 1925227) (lf 1925227)) (lf 3383707)) (node (node (lf 999903581552459918) (lf 9371873814539030609944) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302214667) (lf 1004406082002976804) (lf 5302214667) (lf 5302214667)) (node (lf 1990771) (lf 1153051257985663012) (lf 1990771) (lf 1990771)) (lf 1008895937332641822)) (node (node (lf 59927477723179) (lf 819747494782402600) (lf 59927477723179) (lf 59927477723179)) (node (lf 974871) (lf 8560136001704948105224) (lf 974871) (lf 974871)) (node (lf 140204578889919) (lf 8560172052492199690288) (lf 140204578889919) (lf 140204578889919)) (lf 10939727930)) (node (node (lf 11437512784544503578646) (lf 1080987063388209196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457348688) (lf 91270471270436) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 8781695128555888640080) (lf 3547567) (lf 3547567)) (lf 83570936971280)))) (node (node (node (node (lf 4630585349) (lf 1008898681950502928) (lf 4630585349) (lf 4630585349)) (node (lf 101717040758936) (lf 7822320307239519846454) (lf 101717040758936) (lf 101717040758936)) (node (lf 1925283) (lf 96768432144426) (lf 1925283) (lf 1925283)) (lf 3359063)) (node (node (lf 10671562903) (lf 756688304174596120) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620096901296) (lf 954873080219074632) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69826572574799) (lf 828755800930730020) (lf 69826572574799) (lf 69826572574799)) (lf 109964249595920)) (node (node (lf 11342766215) (lf 900806791724892190) (lf 11342766215) (lf 11342766215)) (node (lf 8781650092566125265038) (lf 17181696184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147495) (lf 8560081977201117233194) (lf 8121147495) (lf 8121147495)) (lf 10939220012)) (node (node (lf 1071961176731369638) (lf 900812292504485928) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8120967257) (lf 1153011674090078222) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 9002866889763781591090) (lf 3482023) (lf 3482023)) (lf 1008916280780783688))) (node (node (node (lf 40134926016521) (lf 927841584031383568) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094124077) (lf 900825483422728250) (lf 4094124077) (lf 4094124077)) (node (lf 16443613413) (lf 127555160834096) (lf 16443613413) (lf 16443613413)) (lf 3178857)) (node (node (lf 101715094462613) (lf 819738698957897752) (lf 101715094462613) (lf 101715094462613)) (node (lf 13893181639) (lf 9372026969911710318676) (lf 13893181639) (lf 13893181639)) (node (lf 62129856913489) (lf 8781442902787499622436) (lf 62129856913489) (lf 62129856913489)) (lf 89620398686232)) (node (node (lf 101716168335525) (lf 954849988058759198) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085573321) (lf 127552476479496) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988130267224) (lf 8781496949281563050026) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 139651063988268)) (node (node (lf 12953460905) (lf 109955995090988) (lf 12953460905) (lf 12953460905)) (node (lf 679963) (lf 97866467393556) (lf 679963) (lf 679963)) (node (lf 3473695) (lf 140753327554668) (lf 3473695) (lf 3473695)) (lf 1080980471888609364))) (node (node (node (lf 10671480967) (lf 954868679756480528) (lf 10671480967) (lf 10671480967)) (node (lf 69823216672799) (lf 1008922871206674490) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500755017) (lf 2097336) (lf 66527500755017) (lf 66527500755017)) (lf 3473785)) (node (node (lf 1269909) (lf 7600923333064909127704) (lf 1269909) (lf 1269909)) (node (lf 114912455614601) (lf 14966718512) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419347153) (lf 8560136017098110894116) (lf 141303419347153) (lf 141303419347153)) (lf 89620801224734)) (node (node (lf 8560081976655523119240) (lf 7822347315643144585246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 102762974726248130400632852) (lf 6936741458422261956616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711431637323710524) (lf 1062950678941237296) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 1144014371850010678)) (node (node (lf 7852154901) (lf 1008916274136809516) (lf 7852154901) (lf 7852154901)) (node (lf 794719) (lf 828759098391920660) (lf 794719) (lf 794719)) (node (lf 3506487) (lf 1153049060572987452) (lf 3506487) (lf 3506487)) (lf 139651063988344))) (node (node (node (lf 7748434236364146507923) (lf 1144037459110920208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187619047702576) (lf 8265069192104676802624) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449960491) (lf 130855843250256) (lf 7449960491) (lf 7449960491)) (lf 3506559)) (node (node (lf 319523) (lf 9371900836136794882072) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 140751649669156) (lf 1663173) (lf 1663173)) (node (lf 2007157) (lf 6936768496512700645414) (lf 2007157) (lf 2007157)) (lf 89620801847326)) (node (node (lf 59927477723173) (lf 1008898681950535720) (lf 59927477723173) (lf 59927477723173)) (node (lf 2023641) (lf 1153035862943596552) (lf 2023641) (lf 2023641)) (node (lf 9445881518900173848766) (lf 8781587024572645507120) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 900825489529700416)) (node (node (lf 105015777091735) (lf 1144046255204073516) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958062288) (lf 12349374500) (lf 123709958062288) (lf 123709958062288)) (node (lf 3342661) (lf 9003074085033454960744) (lf 3342661) (lf 3342661)) (lf 819741997224149008)))) (node (node (node (node (lf 2617319431) (lf 100059182366736) (lf 2617319431) (lf 2617319431)) (node (lf 34638710399019) (lf 9371846809433940754486) (lf 34638710399019) (lf 34638710399019)) (node (lf 7315726437) (lf 104465013653546) (lf 7315726437) (lf 7315726437)) (lf 3490139)) (node (node (lf 12282159251) (lf 8855193843688383250456) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 1080973869785677896) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 8707628904894762926116) (lf 16175194347) (lf 16175194347)) (lf 8053350416)) (node (node (lf 1384489) (lf 1080950779504066590) (lf 1384489) (lf 1384489)) (node (lf 62127843434569) (lf 1098994320172548156) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 1153018273038991402) (lf 8523800631) (lf 8523800631)) (lf 105557613084716)) (node (node (lf 1071961176328683662) (lf 1080956277599633448) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8120901657) (lf 8707709957593427836942) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 936852088934760508) (lf 3326223) (lf 3326223)) (lf 1144024264971190339))) (node (node (node (lf 110511187370119) (lf 100063611633680) (lf 110511187370119) (lf 110511187370119)) (node (lf 499757) (lf 105561169854522) (lf 499757) (lf 499757)) (node (lf 16443547813) (lf 12349489202) (lf 16443547813) (lf 16443547813)) (lf 3178861)) (node (node (lf 119309428007049) (lf 8855256894083166552088) (lf 119309428007049) (lf 119309428007049)) (node (lf 8486430125394151096454) (lf 1144046255204139120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722695729) (lf 6936777502612443775012) (lf 62129722695729) (lf 62129722695729)) (lf 900827138058944536)) (node (node (lf 101716168335497) (lf 7379562407478526738462) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174948553) (lf 6272631650169745866760) (lf 16174948553) (lf 16174948553)) (node (lf 1007723) (lf 1153029268155433002) (lf 1007723) (lf 1007723)) (lf 878307492667850806)) (node (node (lf 1466419) (lf 131948912001068) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 17181081620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162407) (lf 1153025970828460092) (lf 3162407) (lf 3162407)) (lf 1144030866671910996))) (node (node (node (lf 26939175854089) (lf 1144019866924613648) (lf 26939175854089) (lf 26939175854089)) (node (lf 140200686117047) (lf 1080987063388209210) (lf 140200686117047) (lf 140200686117047)) (node (lf 66527500509225) (lf 127555966140476) (lf 66527500509225) (lf 66527500509225)) (lf 3219847)) (node (node (lf 1302559) (lf 9371810764144247308312) (lf 1302559) (lf 1302559)) (node (lf 119311039013001) (lf 15839420524) (lf 119311039013001) (lf 119311039013001)) (node (lf 141303419314353) (lf 1153025969217847332) (lf 141303419314353) (lf 141303419314353)) (lf 89620801339422)) (node (node (lf 1400875) (lf 8265096195010743402526) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 7231916385199915925512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544365527102) (lf 7674692308155511570480) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 109962102112314)) (node (node (lf 7852040213) (lf 954876376337989676) (lf 7852040213) (lf 7852040213)) (node (lf 1843423) (lf 6936777493816350752788) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 9003083068043453907004) (lf 3506491) (lf 3506491)) (lf 819738698689216528))) (node (node (node (lf 5704425477) (lf 6198817661073102192664) (lf 5704425477) (lf 5704425477)) (node (lf 141300197744829) (lf 954868682172563520) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906726059) (lf 134155988795496) (lf 15906726059) (lf 15906726059)) (lf 107212584452112)) (node (node (lf 1400995) (lf 9372026936926361485336) (lf 1400995) (lf 1400995)) (node (lf 1941701) (lf 140752454991910) (lf 1941701) (lf 1941701)) (node (lf 8121131093) (lf 8560136018197622521894) (lf 8121131093) (lf 8121131093)) (lf 92369915838504)) (node (node (lf 16040468651) (lf 8855256902879259574312) (lf 16040468651) (lf 16040468651)) (node (lf 1728663) (lf 1153051256106614792) (lf 1728663) (lf 1728663)) (node (lf 141304358772929) (lf 8781713125362212110384) (lf 141304358772929) (lf 141304358772929)) (lf 954868685058244672)) (node (node (lf 7010591510958326464662) (lf 954863182198292534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 114360215797796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457353) (lf 1153052362329145452) (lf 3457353) (lf 3457353)) (lf 954849988058529808))))) (node (node (node (node (node (lf 1204359) (lf 92361929850896) (lf 1204359) (lf 1204359)) (node (lf 106115288719529) (lf 7379562420672666271798) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876131) (lf 17181212708) (lf 1876131) (lf 1876131)) (lf 3539279)) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 141300197728441) (lf 1144019866925072448) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613)) (lf 13086588944)) (node (node (lf 125355601207458) (lf 7379454321087469649950) (lf 125355601207458) (lf 125355601207458)) (node (lf 100949364644900102929465358) (lf 1004406082808283184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443654356) (lf 1153051258119880742) (lf 16443654356) (lf 16443654356)) (lf 927848736896958504)) (node (node (lf 16040583345) (lf 7600923341861002149928) (lf 16040583345) (lf 16040583345)) (node (lf 9076798002143725928598) (lf 104463134605326) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1157564758318907584) (lf 1098979476094484530) (lf 1157564758318907584) (lf 1157564758318907584)) (lf 1080971125838446656))) (node (node (node (lf 13355786375) (lf 123151745122320) (lf 13355786375) (lf 13355786375)) (node (lf 94905178115550791936065562) (lf 954863184614424630) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7315693605) (lf 134151828045866) (lf 7315693605) (lf 7315693605)) (lf 3473761)) (node (node (lf 1261021641035644936) (lf 900803493190008856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681115941660810297348) (lf 9371900865823608832078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114718439) (lf 828759099465662500) (lf 17114718439) (lf 17114718439)) (lf 139651063988240)) (node (node (lf 57727649128487) (lf 7379517371482252951582) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192777) (lf 90169080578056) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783927) (lf 1062950678538584106) (lf 17114783927) (lf 17114783927)) (lf 116559171977260)) (node (node (lf 35737416605713) (lf 900819985864507436) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272217) (lf 1153025967741452302) (lf 15101272217) (lf 15101272217)) (node (lf 3408153) (lf 140750643200068) (lf 3408153) (lf 3408153)) (lf 1080977167783411779))) (node (node (node (lf 109962438189190) (lf 116553870163984) (lf 109962438189190) (lf 109962438189190)) (node (lf 69823350956091) (lf 1080973869248479290) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927719) (lf 17181327410) (lf 7449927719) (lf 7449927719)) (lf 3457393)) (node (node (lf 972878684850651272) (lf 927825091356999704) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729259970569) (lf 1044957718224109576) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577312604388730732592) (lf 855785095276511268) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1080953530968047640)) (node (node (lf 128105521160357) (lf 9371810767442782191646) (lf 128105521160357) (lf 128105521160357)) (node (lf 1745107) (lf 8781388844198808289288) (lf 1745107) (lf 1745107)) (node (lf 139654823035114) (lf 1153051258388316202) (lf 139654823035114) (lf 139654823035114)) (lf 927848737836482614)) (node (node (lf 1089971177395601554) (lf 954868679756480556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2056395) (lf 6936714443421567451156) (lf 2056395) (lf 2056395)) (node (lf 3391797) (lf 8707800054874742849596) (lf 3391797) (lf 3391797)) (lf 1144037461594194016))) (node (node (node (lf 1225023082331250702) (lf 113257751363600) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 17114325175) (lf 139646433427514) (lf 17114325175) (lf 17114325175)) (node (lf 1049465172316979368) (lf 114361960628286) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473789)) (node (node (lf 86441664369572064459407374) (lf 900803496411463704) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769480) (lf 950356289404665892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8892402629997261095088) (lf 8781695104366632828964) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 900827138461597726)) (node (node (lf 59926672416811) (lf 1080950780041494558) (lf 59926672416811) (lf 59926672416811)) (node (lf 974931) (lf 1044936277747367944) (lf 974931) (lf 974931)) (node (lf 141304358985919) (lf 1153024870511509552) (lf 141304358985919) (lf 141304358985919)) (lf 123156241842234)) (node (node (lf 1499191) (lf 1080980466318344236) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600517712) (lf 140749837598740) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440961) (lf 1153055657777070142) (lf 3440961) (lf 3440961)) (lf 954846689523597328)))) (node (node (node (node (lf 1597587) (lf 900812289282998288) (lf 1597587) (lf 1597587)) (node (lf 864792845495894168) (lf 864791192066850870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892515) (lf 12349390886) (lf 1892515) (lf 1892515)) (lf 3473749)) (node (node (lf 3691192343) (lf 711652312061558808) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231151800) (lf 9371873840927309676616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175177957) (lf 1153012775078117412) (lf 16175177957) (lf 16175177957)) (lf 13086703632)) (node (node (lf 10847144904496058220550) (lf 819741997224263710) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125297862) (lf 1044957720908464176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 7010555475006696325162) (lf 2023543) (lf 2023543)) (lf 100066497314860)) (node (node (lf 16040386703) (lf 9371810772940340330536) (lf 16040386703) (lf 16040386703)) (node (lf 8120901717) (lf 6272631653468280750094) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 9002857882564526833714) (lf 3252619) (lf 3252619)) (lf 1144021520621748288))) (node (node (node (lf 1122313) (lf 100059450884112) (lf 1122313) (lf 1122313)) (node (lf 4362575931) (lf 1080963974181027894) (lf 4362575931) (lf 4362575931)) (node (lf 16443580645) (lf 104465416306736) (lf 16443580645) (lf 16443580645)) (lf 3162467)) (node (node (lf 1261056275853262856) (lf 1080947480969183256) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1026937276696404162) (lf 8855446078252865290324) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129856946281) (lf 7674638258362913259556) (lf 62129856946281) (lf 62129856946281)) (lf 107212584615960)) (node (node (lf 57727112224777) (lf 9371765731446508404766) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448521) (lf 103363220307976) (lf 14027448521) (lf 14027448521)) (node (lf 1693419988264583272) (lf 7674692304856976687146) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 10939727916)) (node (node (lf 62126769446953) (lf 100063611633708) (lf 62126769446953) (lf 62126769446953)) (node (lf 761883) (lf 1153055654555844622) (lf 761883) (lf 761883)) (node (lf 3359007) (lf 140753059119208) (lf 3359007) (lf 3359007)) (lf 1008922877850550356))) (node (node (node (lf 1171471) (lf 139646432919568) (lf 1171471) (lf 1171471)) (node (lf 34638576148511) (lf 1008919572671742010) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577781927) (lf 15570763880) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 3959676955) (lf 83570937249816) (lf 3959676955) (lf 3959676955)) (node (lf 99135754527527676485877768) (lf 14161362986) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507191877809) (lf 7010609514903689986084) (lf 132507191877809) (lf 132507191877809)) (lf 83570937323544)) (node (node (lf 128104984289417) (lf 8855337962174994251806) (lf 128104984289417) (lf 128104984289417)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 1711434936395464764) (lf 9002812845468741419056) (lf 1711434936395464764) (lf 1711434936395464764)) (lf 1080971125167358006)) (node (node (lf 7852236851) (lf 1144019866924613676) (lf 7852236851) (lf 7852236851)) (node (lf 6510321749) (lf 6494019607249497178132) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 8707908141265799938108) (lf 3359031) (lf 3359031)) (lf 1144046257687216240))) (node (node (node (lf 3422724115) (lf 1144030862041055248) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 114362363281476) (lf 7449976939) (lf 7449976939)) (lf 3408255)) (node (node (lf 999903581552427150) (lf 8265096191712208519192) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1695947) (lf 1044957720103157796) (lf 1695947) (lf 1695947)) (node (lf 16846332147) (lf 1153055656032239652) (lf 16846332147) (lf 16846332147)) (lf 1008913529518686238)) (node (node (lf 33538393350181) (lf 92362869407784) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511432038938879508502) (lf 8707709954294892953608) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445881521099734106334) (lf 1153029268558086192) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 13087211578)) (node (node (lf 105015777091763) (lf 123153356161068) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401457315920) (lf 93469494558756) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 8781713142954398154832) (lf 3178821) (lf 3178821)) (lf 1143997876691730448)))) (node (node (node (node (lf 4630683653) (lf 1080956277062172688) (lf 4630683653) (lf 4630683653)) (node (lf 864792845495894168) (lf 8265042165009354391606) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990851) (lf 97867943788586) (lf 1990851) (lf 1990851)) (lf 3424599)) (node (node (lf 10268893319) (lf 7084306412609045069848) (lf 10268893319) (lf 10268893319)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 13503584177088541573222) (lf 6936741473815424745508) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 123158389325840)) (node (node (lf 12282290311) (lf 927828389891768350) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092016033906830) (lf 855787288863948860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 8707655929791062081578) (lf 8121147447) (lf 8121147447)) (lf 4496769068)) (node (node (lf 1071953479747289230) (lf 9371846801737359360040) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510288921) (lf 6936741461720796839950) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 1153055656971763762) (lf 3514795) (lf 3514795)) (lf 1080973874818842696))) (node (node (node (lf 40134926082057) (lf 954863182198259728) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362575917) (lf 927847081589604410) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 129754184122416) (lf 15906676933) (lf 15906676933)) (lf 3211625)) (node (node (lf 101715094462601) (lf 7379517368183718068248) (lf 101715094462601) (lf 101715094462601)) (node (lf 13490512007) (lf 1144030862041350228) (lf 13490512007) (lf 13490512007)) (node (lf 62129856913457) (lf 9002803831672416895012) (lf 62129856913457) (lf 62129856913457)) (lf 107212584730648)) (node (node (lf 92919941079177) (lf 1080950779504181278) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595529) (lf 129751499767816) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056315) (lf 9002857878166480322602) (lf 2056315) (lf 2056315)) (lf 100066497347638)) (node (node (lf 16174686377) (lf 113254932627500) (lf 16174686377) (lf 16174686377)) (node (lf 1007691) (lf 12349243412) (lf 1007691) (lf 1007691)) (node (lf 3490079) (lf 140753864425588) (lf 3490079) (lf 3490079)) (lf 116559172272212))) (node (node (node (lf 13892706439) (lf 1008911876090232848) (lf 13892706439) (lf 13892706439)) (node (lf 11732696719070832541726) (lf 1080980466318344250) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 66528037642313) (lf 104466221613116) (lf 66528037642313) (lf 66528037642313)) (lf 3506553)) (node (node (lf 1548443) (lf 7822284261949826400280) (lf 1548443) (lf 1548443)) (node (lf 128107132035269) (lf 1507423) (lf 128107132035269) (lf 128107132035269)) (node (lf 141303419347121) (lf 8707709969688055742500) (lf 141303419347121) (lf 141303419347121)) (lf 107212987269150)) (node (node (lf 8560118005452542083208) (lf 8855364983772758523934) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1098997070630109380) (lf 8707628889501600137224) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2089087) (lf 1098979475960266800) (lf 2089087) (lf 2089087)) (lf 1144021519950659638)) (node (node (lf 4093943829) (lf 1080973869248479276) (lf 4093943829) (lf 4093943829)) (node (lf 778319) (lf 8707655917696434176020) (lf 778319) (lf 778319)) (node (lf 3359035) (lf 8781713131959281877052) (lf 3359035) (lf 3359035)) (lf 711652306021711888))) (node (node (node (lf 1220629) (lf 131949449314320) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 8855365002464456196160) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040960235) (lf 134154378182736) (lf 16040960235) (lf 16040960235)) (lf 3539327)) (node (node (lf 352291) (lf 8855446045267516456984) (lf 352291) (lf 352291)) (node (lf 1941707) (lf 140752454975524) (lf 1941707) (lf 1941707)) (node (lf 958579) (lf 8560081975002093977638) (lf 958579) (lf 958579)) (lf 107212987891742)) (node (node (lf 11879669927) (lf 1080956277062205480) (lf 11879669927) (lf 11879669927)) (node (lf 1777815) (lf 8707908112678497615880) (lf 1777815) (lf 1777815)) (node (lf 9408965512754617893054) (lf 1153035865627951152) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 900827140743299136)) (node (node (lf 135802505339063) (lf 139646433427500) (lf 135802505339063) (lf 135802505339063)) (node (lf 140752589668568) (lf 103365099356196) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375433) (lf 1153051262549065832) (lf 3375433) (lf 3375433)) (lf 86865311154192)))) (node (node (node (node (lf 2617368583) (lf 3892674576) (lf 2617368583) (lf 2617368583)) (node (lf 33539064487979) (lf 8855364996966898057270) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 107763548586026) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 10671546503) (lf 9371702677753190219800) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 9372026963314640552008) (lf 1663171) (lf 1663171)) (node (lf 140203907735759) (lf 8781415881189735350308) (lf 140203907735759) (lf 140203907735759)) (lf 10939727888)) (node (node (lf 26940786663461) (lf 86869472018462) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523123217) (lf 140750105501756) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986798647) (lf 6936777505910978658346) (lf 7986798647) (lf 7986798647)) (lf 107215269134380)) (node (node (lf 1450033) (lf 9372026945722454507560) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 9002857862773317533710) (lf 15101272277) (lf 15101272277)) (node (lf 3440913) (lf 1044938479991849020) (lf 3440913) (lf 3440913)) (lf 1144024269602144328))) (node (node (node (lf 110512261111943) (lf 1144014369366392848) (lf 110512261111943) (lf 110512261111943)) (node (lf 1573053) (lf 1144019866924613690) (lf 1573053) (lf 1573053)) (node (lf 15369543845) (lf 103366038880306) (lf 15369543845) (lf 15369543845)) (lf 3162479)) (node (node (lf 828746454143238280) (lf 819738703118647320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1646665) (lf 1004392885984198664) (lf 1646665) (lf 1646665)) (node (lf 62129722499121) (lf 8707664933691781955620) (lf 62129722499121) (lf 62129722499121)) (lf 927831143637172248)) (node (node (lf 101716705222821) (lf 7600923336363444011038) (lf 101716705222821) (lf 101716705222821)) (node (lf 16175079633) (lf 6493992579054663139336) (lf 16175079633) (lf 16175079633)) (node (lf 1007675) (lf 8707800044979138199594) (lf 1007675) (lf 1007675)) (lf 900819985864507427)) (node (node (lf 3959873587) (lf 8053538860) (lf 3959873587) (lf 3959873587)) (node (lf 1827019) (lf 6272631656766815633428) (lf 1827019) (lf 1827019)) (node (lf 3211559) (lf 7674728343549600366652) (lf 3211559) (lf 3211559)) (lf 1080987066810892384))) (node (node (node (lf 44531361898505) (lf 954873077803057168) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575583) (lf 123153356161082) (lf 12953575583) (lf 12953575583)) (node (lf 108807456308923179341512744) (lf 129754989428796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375485)) (node (node (lf 10551960965571011592206) (lf 7600959361861928157208) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443769540) (lf 15839518828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789224625) (lf 1153029267752779812) (lf 132506789224625) (lf 132506789224625)) (lf 107212987383838)) (node (node (lf 10994736873683535806474) (lf 8855392005370522796062) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1098995421161226388) (lf 7674638242969750470664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884494345342271550) (lf 8560136023695180660784) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 109964249595962)) (node (node (lf 1387172460931465252) (lf 1008919572671741996) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1827023) (lf 9002812830075578630164) (lf 1827023) (lf 1827023)) (node (lf 3244351) (lf 1153055657642852412) (lf 3244351) (lf 3244351)) (lf 83566776221712))) (node (node (node (lf 10268876947) (lf 711652306961285144) (lf 10268876947) (lf 10268876947)) (node (lf 106115691389105) (lf 9371900858127027437632) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943787) (lf 17181769832) (lf 16040943787) (lf 16040943787)) (lf 89620801110032)) (node (node (lf 1466531) (lf 1143997876692516888) (lf 1466531) (lf 1466531)) (node (lf 129756332376260) (lf 1004399485335765034) (lf 129756332376260) (lf 129756332376260)) (node (lf 958565) (lf 8707709970787567370278) (lf 958565) (lf 958565)) (lf 107213658357800)) (node (node (lf 12819243175) (lf 864783491727310888) (lf 12819243175) (lf 12819243175)) (node (lf 1826967) (lf 1153055654153191432) (lf 1826967) (lf 1826967)) (node (lf 141303419248833) (lf 9003074054247129382960) (lf 141303419248833) (lf 141303419248833)) (lf 954870336271843392)) (node (node (lf 9076653869361651925158) (lf 1008906378532044854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581)) (node (lf 3490121) (lf 1153055660864077932) (lf 3490121) (lf 3490121)) (lf 1008893184392282128))))) (node (node (node (node (node (lf 1335431) (lf 819747494782369808) (lf 1335431) (lf 1335431)) (node (lf 106115288719513) (lf 7600923349557583544374) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 93469628776486) (lf 1925351) (lf 1925351)) (lf 3375445)) (node (node (lf 1677910035) (lf 7822131139562495524888) (lf 1677910035) (lf 1677910035)) (node (lf 141300197728433) (lf 7822347338732888768584) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584194605) (lf 6936723459416915230756) (lf 7584194605) (lf 7584194605)) (lf 100066497314832)) (node (node (lf 125355601207458) (lf 8855193846986918133790) (lf 125355601207458) (lf 125355601207458)) (node (lf 100949364644900102929432590) (lf 950367285326413872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134706416615636) (lf 6567833617236861780010) (lf 134706416615636) (lf 134706416615636)) (lf 1008898686447255592)) (node (node (lf 16040468623) (lf 8265006128515753967656) (lf 16040468623) (lf 16040468623)) (node (lf 1777753) (lf 127552879132686) (lf 1777753) (lf 1777753)) (node (lf 1157564758318907584) (lf 140749837844530) (lf 1157564758318907584) (lf 1157564758318907584)) (lf 105564055994432))) (node (node (node (lf 13355835527) (lf 131948911886352) (lf 13355835527) (lf 13355835527)) (node (lf 1548349) (lf 9371900852629469298742) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 17181261866) (lf 7852564549) (lf 7852564549)) (lf 3490145)) (node (node (lf 10330573011789929414664) (lf 927825091356885016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11953940565910645915652) (lf 8855446074954330406990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114718415) (lf 6936768495413189017636) (lf 17114718415) (lf 17114718415)) (lf 734173610880778264)) (node (node (lf 57727112241161) (lf 7822239229252087496734) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750363153) (lf 93467615510536) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 1098979475557613610) (lf 16577781943) (lf 16577781943)) (lf 116561319460908)) (node (node (lf 62126769446957) (lf 927841584031383596) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564270233) (lf 7674728318260832927758) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 140751448506448) (lf 3424537) (lf 3424537)) (lf 113262784872526))) (node (node (node (lf 109962438312073) (lf 123151745237008) (lf 109962438312073) (lf 109962438312073)) (node (lf 35738356211743) (lf 109959216431162) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577798375) (lf 12617973820) (lf 16577798375) (lf 16577798375)) (lf 3482023)) (node (node (lf 1269787) (lf 954846689523875864) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 140752454746120) (lf 57729796874249) (lf 57729796874249)) (node (lf 141303419363565) (lf 1062950678135930916) (lf 141303419363565) (lf 141303419363565)) (lf 1080971123154092056)) (node (node (lf 128104447385737) (lf 7600959365160463040542) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 1153011673687425032) (lf 1728707) (lf 1728707)) (node (lf 7852630077) (lf 1153055656434892842) (lf 7852630077) (lf 7852630077)) (lf 1008906383028650038)) (node (node (lf 133052920774802) (lf 1008911876090232876) (lf 133052920774802) (lf 133052920774802)) (node (lf 1663131) (lf 8707601874500905631764) (lf 1663131) (lf 1663131)) (node (lf 3424565) (lf 8781587031169715273788) (lf 3424565) (lf 3424565)) (lf 1144037463741677664))) (node (node (node (lf 10035389090457605750792) (lf 1008922871206674448) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 140200551833759) (lf 7600959383852160712768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1080992019110232232) (lf 130854635290686) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506557)) (node (node (lf 999886538786652302) (lf 9371846792941266337816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443753096) (lf 1004399484933111844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9445818464107209818288) (lf 1153049058962374692) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 927848736225869854)) (node (node (lf 33538124898341) (lf 9372026940224896368670) (lf 33538124898341) (lf 33538124898341)) (node (lf 974919) (lf 7231970428395444469768) (lf 974919) (lf 974919)) (node (lf 141304358953199) (lf 9002866888664269963312) (lf 141304358953199) (lf 141304358953199)) (lf 123158389325882)) (node (node (lf 34638307680295) (lf 116556286296108) (lf 34638307680295) (lf 34638307680295)) (node (lf 12986944728738600517712) (lf 9002857866071852417044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 1153051260133146692) (lf 3506497) (lf 3506497)) (lf 1008889885857349648)))) (node (node (node (node (lf 106663500726406) (lf 927833887449874448) (lf 106663500726406) (lf 106663500726406)) (node (lf 105565532897448) (lf 9371810780636921724982) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990891) (lf 103365233573926) (lf 1990891) (lf 1990891)) (lf 3490133)) (node (node (lf 3691241495) (lf 9371657641756916432920) (lf 3691241495) (lf 3691241495)) (node (lf 1153027620231151792) (lf 8265096218100487585864) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131957302051044) (lf 6494019616045590200356) (lf 131957302051044) (lf 131957302051044)) (lf 105564055535632)) (node (node (lf 10847144912192639614982) (lf 86865311268894) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8191291231262545068174) (lf 1098994319501459506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147507) (lf 7231916403891613597738) (lf 8121147507) (lf 8121147507)) (lf 107214597963820)) (node (node (lf 16040583311) (lf 7600959370658021179432) (lf 16040583311) (lf 16040583311)) (node (lf 5973385241) (lf 6936714440123032567822) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 1153024870645727282) (lf 3293443) (lf 3293443)) (lf 954873083104755784))) (node (node (node (lf 22541666230281) (lf 864791188308672528) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 15638241477) (lf 107763951239216) (lf 15638241477) (lf 15638241477)) (lf 3228003)) (node (node (lf 1261056275853246472) (lf 83570937135128) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1630279) (lf 1008922872817385556) (lf 1630279) (lf 1630279)) (node (lf 62129856946257) (lf 8560081973902582349860) (lf 62129856946257) (lf 62129856946257)) (lf 819744752580083736)) (node (node (lf 57727649128457) (lf 864777994169171998) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206735) (lf 104462731952136) (lf 15101206735) (lf 15101206735)) (node (lf 1693419988264583256) (lf 8560136020396645777450) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 13087211564)) (node (node (lf 62125695639569) (lf 1144014369366392876) (lf 62125695639569) (lf 62125695639569)) (node (lf 680011) (lf 90169885884436) (lf 680011) (lf 680011)) (node (lf 3408159) (lf 1071986466035187820) (lf 3408159) (lf 3408159)) (lf 1080980466318344227))) (node (node (node (lf 43432789811215) (lf 900825483422728208) (lf 43432789811215) (lf 43432789811215)) (node (lf 69823216705591) (lf 1080977167783411770) (lf 69823216705591) (lf 69823216705591)) (node (lf 15503777959) (lf 15839199340) (lf 15503777959) (lf 15503777959)) (lf 3424633)) (node (node (lf 1302683) (lf 1143997876692008984) (lf 1302683) (lf 1302683)) (node (lf 110514274869385) (lf 14966669354) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419347177) (lf 7231970443788607258660) (lf 141303419347177) (lf 141303419347177)) (lf 107212585238552)) (node (node (lf 6789194545579406164104) (lf 900806794946347038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 64327135043605) (lf 8781397851398063046664) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711434935858593852) (lf 846777896827060272) (lf 1711434935858593852) (lf 1711434935858593852)) (lf 100066497855542)) (node (node (lf 3422855189) (lf 927851479636181036) (lf 3422855189) (lf 3422855189)) (node (lf 794717) (lf 828755799856988180) (lf 794717) (lf 794717)) (node (lf 3408183) (lf 8781695117560772362300) (lf 3408183) (lf 3408183)) (lf 1144046259834699888))) (node (node (node (lf 10134659219) (lf 1080987063388209168) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702576) (lf 900825486644019264) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315742795) (lf 127557308317776) (lf 7315742795) (lf 7315742795)) (lf 3441023)) (node (node (lf 8191210140077751713934) (lf 8855392002071987912728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1925323) (lf 1062965521542905892) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 6494019617145101828134) (lf 16443662515) (lf 16443662515)) (lf 1080953531370700830)) (node (node (lf 59926672416805) (lf 864783491727196200) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777875) (lf 1153024867827154952) (lf 1777875) (lf 1777875)) (node (lf 9445881521099733975230) (lf 8560226095687728234544) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 139648916504634)) (node (node (lf 101717107957927) (lf 1144037459110920236) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345441489) (lf 96768029491236) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195205) (lf 1153051260938453072) (lf 3195205) (lf 3195205)) (lf 756691601501437968)))) (node (node (node (node (lf 4630814725) (lf 92367030124560) (lf 4630814725) (lf 4630814725)) (node (lf 105565532782744) (lf 8855337975369133785142) (lf 105565532782744) (lf 105565532782744)) (node (lf 1990819) (lf 12349423658) (lf 1990819) (lf 1990819)) (lf 3490135)) (node (node (lf 12282175639) (lf 7379454317788934766616) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 1008916275747618888) (lf 565315) (lf 565315)) (node (lf 13503521126143666995278) (lf 7674611236765148987428) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 131952334995472)) (node (node (lf 15503646887) (lf 954849988058644510) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 950373883201585212) (lf 1712209) (lf 1712209)) (node (lf 7986896951) (lf 8781442906086034505770) (lf 7986896951) (lf 7986896951)) (lf 105557411594275)) (node (node (lf 1071961176731369614) (lf 8855392010868080934952) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8120901705) (lf 8707628892800135020558) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 855787295641944124) (lf 3547567) (lf 3547567)) (lf 109964249989192))) (node (node (node (lf 79791760533807327459983364) (lf 1008906378532012048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 532541) (lf 954868679756480570) (lf 532541) (lf 532541)) (node (lf 15906676901) (lf 134152230699056) (lf 15906676901) (lf 15906676901)) (lf 3309929)) (node (node (lf 101715094446217) (lf 7822239225953552613400) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503843527) (lf 1080987063925211232) (lf 15503843527) (lf 15503843527)) (node (lf 62129856716849) (lf 1153018272636338212) (lf 62129856716849) (lf 62129856716849)) (lf 864780748853870616)) (node (node (lf 97318121824393) (lf 86869472133150) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353743) (lf 17180983304) (lf 132506252353743) (lf 132506252353743)) (node (lf 1040507) (lf 1153024870108856362) (lf 1040507) (lf 1040507)) (lf 107214597996598)) (node (node (lf 16174817457) (lf 116553870164012) (lf 16174817457) (lf 16174817457)) (node (lf 614427) (lf 103364025614356) (lf 614427) (lf 614427)) (node (lf 3522847) (lf 8707718990081450033212) (lf 3522847) (lf 3522847)) (lf 116561319755860))) (node (node (node (lf 13892837519) (lf 1080969471201902608) (lf 13892837519) (lf 13892837519)) (node (lf 12953575607) (lf 116556286296122) (lf 12953575607) (lf 12953575607)) (node (lf 66528037642281) (lf 107764756545596) (lf 66528037642281) (lf 66528037642281)) (lf 3539321)) (node (node (lf 1548437) (lf 8855301930079440338968) (lf 1548437) (lf 1548437)) (node (lf 128106595131529) (lf 14161510460) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057660081) (lf 9002857874867945439268) (lf 132507057660081) (lf 132507057660081)) (lf 819744752982736926)) (node (node (lf 8560118009301034123400) (lf 927828392710619166) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 972894631594852500) (lf 1153014972222357512) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544902529118) (lf 7010609521500759752752) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 105564055535674)) (node (node (lf 7852236837) (lf 109959216431148) (lf 7852236837) (lf 7852236837)) (node (lf 1040479) (lf 9002803822876323872788) (lf 1040479) (lf 1040479)) (node (lf 3391803) (lf 9003074060844199149628) (lf 3391803) (lf 3391803)) (lf 756688302966505488))) (node (node (node (lf 5704425491) (lf 1144046255204073488) (lf 5704425491) (lf 5704425491)) (node (lf 175926223011888) (lf 927847084408291392) (lf 175926223011888) (lf 175926223011888)) (node (lf 16846266603) (lf 17181573200) (lf 16846266603) (lf 16846266603)) (lf 123158389325859)) (node (node (lf 1351843) (lf 1008889887468552216) (lf 1351843) (lf 1351843)) (node (lf 1712325) (lf 1004399485067329574) (lf 1712325) (lf 1712325)) (node (lf 8121131093) (lf 846777896155971622) (lf 8121131093) (lf 8121131093)) (lf 1144003926154002462)) (node (node (lf 12819243179) (lf 92367030157352) (lf 12819243179) (lf 12819243179)) (node (lf 1728711) (lf 8781695088973470040072) (lf 1728711) (lf 1728711)) (node (lf 141304358904033) (lf 8707908134668730171440) (lf 141304358904033) (lf 141304358904033)) (lf 927847087293972544)) (node (node (lf 101717107859607) (lf 864791188308705334) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668560) (lf 104464611000356) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408201) (lf 9003083092232709718120) (lf 3408201) (lf 3408201)) (lf 864777994168942608)))) (node (node (node (node (lf 9597689991) (lf 105557411594256) (lf 9597689991) (lf 9597689991)) (node (lf 34638576115755) (lf 927841586850152502) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258149) (lf 114360618450986) (lf 7047258149) (lf 7047258149)) (lf 3375457)) (node (node (lf 12282224791) (lf 819738698689380376) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 1144024264971583560) (lf 1613893) (lf 1613893)) (node (lf 17114734831) (lf 9002776810074652622884) (lf 17114734831) (lf 17114734831)) (lf 8053612560)) (node (node (lf 22542605918217) (lf 1144001175226777630) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 140751649865788) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783987) (lf 8707664936990316838954) (lf 17114783987) (lf 17114783987)) (lf 109962102112300)) (node (node (lf 35737416605737) (lf 1144006672785539112) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564368585) (lf 1153024868229808142) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 1071960077756121148) (lf 3490065) (lf 3490065)) (lf 954876383787122766))) (node (node (node (lf 110512261243017) (lf 105557411708944) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564735) (lf 927851479636181050) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 104465550524466) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342703)) (node (node (lf 972861642219094152) (lf 9371765728147973521432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259986953) (lf 1004393985495842824) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454063665) (lf 9002812838871671652388) (lf 62129454063665) (lf 62129454063665)) (lf 927848735823216664)) (node (node (lf 97318121808009) (lf 7822284265248361283614) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353737) (lf 6936714436824497684488) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523833403) (lf 1153035865225297962) (lf 8523833403) (lf 8523833403)) (lf 900819991971561526)) (node (node (lf 133602945163411) (lf 139646432919596) (lf 133602945163411) (lf 133602945163411)) (node (lf 1826971) (lf 6493992585651732906004) (lf 1826971) (lf 1826971)) (node (lf 3326247) (lf 8560172059089269456956) (lf 3326247) (lf 3326247)) (lf 1080987068958376032))) (node (node (node (lf 44533509398537) (lf 1080973869248479248) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114341567) (lf 1144037459110920250) (lf 17114341567) (lf 17114341567)) (node (lf 132506789159081) (lf 130854501072956) (lf 132506789159081) (lf 132506789159081)) (lf 3391869)) (node (node (lf 10551960982613777399830) (lf 7822320290746845429784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7969930299079227113608) (lf 1004393987374891044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 141303419117745) (lf 8707800041680603316260) (lf 141303419117745) (lf 141303419117745)) (lf 864780749256523806)) (node (node (lf 15704875170) (lf 954849990474891294) (lf 15704875170) (lf 15704875170)) (node (lf 729159) (lf 8560081958509419560968) (lf 729159) (lf 729159)) (node (lf 115457101795695841518534718) (lf 8707709976285125509168) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 113262784528442)) (node (node (lf 1387172460931465236) (lf 113257751363628) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 2089183) (lf 1153019371074240532) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 8707800055974254477374) (lf 3350935) (lf 3350935)) (lf 864774695634010128))) (node (node (node (lf 14295408787) (lf 6715326495137909162008) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744825) (lf 8855446067257749012544) (lf 141300197744825) (lf 141300197744825)) (node (lf 16846250155) (lf 17181802604) (lf 16846250155) (lf 16846250155)) (lf 107212987154448)) (node (node (lf 3020234789) (lf 756691601769955358) (lf 3020234789) (lf 3020234789)) (node (lf 61028331806735) (lf 1004406082405629994) (lf 61028331806735) (lf 61028331806735)) (node (lf 958549) (lf 1153024869840420902) (lf 958549) (lf 958549)) (lf 92369915953192)) (node (node (lf 11879637135) (lf 1008898681950650408) (lf 11879637135) (lf 11879637135)) (node (lf 2023623) (lf 90169483231246) (lf 2023623) (lf 2023623)) (node (lf 141304291786976) (lf 1153051258790969392) (lf 141304291786976) (lf 141304291786976)) (lf 1008911880586788928)) (node (node (lf 9076653869361651925142) (lf 1080963973643714614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 129753378816036) (lf 1925349) (lf 1925349)) (lf 3359055) (lf 1080950779503951888))))) (node (node (node (node (node (lf 1597575) (lf 92362869374992) (lf 1597575) (lf 1597575)) (node (lf 101717107875993) (lf 7822284278442500816950) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990887) (lf 96768163708966) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 2080579607) (lf 8264852997332330070040) (lf 2080579607) (lf 2080579607)) (node (lf 141300197695665) (lf 8265069196502723313736) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429734148749317144620) (lf 8560036937906308562980) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107214597963792)) (node (node (lf 15302172834) (lf 756691606870229022) (lf 15302172834) (lf 15302172834)) (node (lf 100949364644899552838074382) (lf 950373882396278832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 134706416615636) (lf 828759099868315690) (lf 134706416615636) (lf 134706416615636)) (lf 1008913530189774888)) (node (node (lf 12819193999) (lf 8855301938875533361192) (lf 12819193999) (lf 12819193999)) (node (lf 6510288981) (lf 134149948997646) (lf 6510288981) (lf 6510288981)) (node (lf 141303352131776) (lf 7010609522600271380530) (lf 141303352131776) (lf 141303352131776)) (lf 107215269593152))) (node (node (node (lf 13356032135) (lf 8053424144) (lf 13356032135) (lf 13356032135)) (node (lf 4362575931) (lf 8855446061760190873654) (lf 4362575931) (lf 4362575931)) (node (lf 6778560549) (lf 12349472816) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 1261056275853262868) (lf 954846689523761176) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14295834821) (lf 1080977168320561230) (lf 14295834821) (lf 14295834821)) (node (lf 9372026984762366017742) (lf 7010555471708161441828) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 878288798956634136)) (node (node (lf 26940786647049) (lf 8855256897381701435422) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843385361) (lf 96766150443016) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144050111280365750) (lf 140749837778986) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 123156241842220)) (node (node (lf 62125695672337) (lf 954863182198259756) (lf 62125695672337) (lf 62125695672337)) (node (lf 761931) (lf 9003056021156922195982) (lf 761931) (lf 761931)) (node (lf 3490073) (lf 1062977067757174888) (lf 3490073) (lf 3490073)) (lf 1144027565989544014))) (node (node (node (lf 2885804043) (lf 131948912001040) (lf 2885804043) (lf 2885804043)) (node (lf 69823350956087) (lf 1144024264971190330) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638257863) (lf 12752191550) (lf 15638257863) (lf 15638257863)) (lf 3506545)) (node (node (lf 2080595987) (lf 1008889885857628184) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485877828) (lf 14161313828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192074417) (lf 1098979475154960420) (lf 132507192074417) (lf 132507192074417)) (lf 83570937061400)) (node (node (lf 101716705222793) (lf 7822320294045380313118) (lf 101716705222793) (lf 101716705222793)) (node (lf 1990867) (lf 6494001586253917896712) (lf 1990867) (lf 1990867)) (node (lf 1711434936395595868) (lf 6936777509209513541680) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1008913531129298998)) (node (node (lf 4094058533) (lf 1080969471201902636) (lf 4094058533) (lf 4094058533)) (node (lf 2056347) (lf 9002749779680795328532) (lf 2056347) (lf 2056347)) (node (lf 3506485) (lf 9002947960054632546364) (lf 3506485) (lf 3506485)) (lf 131952335061104))) (node (node (node (lf 1225023082331250696) (lf 1080980466318344208) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 17114325151) (lf 7822320312737077985344) (lf 17114325151) (lf 17114325151)) (node (lf 1080992018976014504) (lf 134153170223166) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359103)) (node (node (lf 999903581552459926) (lf 8855364980474223640600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 950362886474530852) (lf 1663051) (lf 1663051)) (node (lf 9445818463007429755056) (lf 9003074047650059616292) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 954870333990141982)) (node (node (lf 59926403964965) (lf 1144001175227400222) (lf 59926403964965) (lf 59926403964965)) (node (lf 581655) (lf 7674692286165279014920) (lf 581655) (lf 581655)) (node (lf 141304358953151) (lf 7674728336952530599984) (lf 141304358953151) (lf 141304358953151)) (lf 131954482479162)) (node (node (lf 11437260579116744491030) (lf 1144030862041055276) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1585320401457348696) (lf 1153024868632461332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522881) (lf 8707908152260916215888) (lf 3522881) (lf 3522881)) (lf 1080947480969019408)))) (node (node (node (node (lf 1409359877) (lf 954855485616750608) (lf 1409359877) (lf 1409359877)) (node (lf 105565532897432) (lf 7600959378354602573878) (lf 105565532897432) (lf 105565532897432)) (node (lf 1925315) (lf 17181229094) (lf 1925315) (lf 1925315)) (lf 3539285)) (node (node (lf 10268893331) (lf 756688303235072024) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119024) (lf 8855392028460266979400) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1957999) (lf 6567806592340562624548) (lf 1957999) (lf 1957999)) (lf 107215269134352)) (node (node (lf 12282306727) (lf 864777994169057310) (lf 12282306727) (lf 12282306727)) (node (lf 8781650092566125297806) (lf 103366441721916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523817079) (lf 7674638261661448142890) (lf 8523817079) (lf 8523817079)) (lf 3892674595)) (node (node (lf 855780697633505422) (lf 7822320299542938452008) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510288969) (lf 8707601871202370748430) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 8707718984583891894322) (lf 3326211) (lf 3326211)) (lf 954873085252239432))) (node (node (node (lf 40133852274697) (lf 900819985864507408) (lf 40133852274697) (lf 40133852274697)) (node (lf 499771) (lf 1144014369366933558) (lf 499771) (lf 499771)) (node (lf 15638241445) (lf 114361021104176) (lf 15638241445) (lf 15638241445)) (lf 3309923)) (node (node (lf 84122774184073) (lf 1143997876691894296) (lf 84122774184073) (lf 84122774184073)) (node (lf 5302198343) (lf 1080980466855444564) (lf 5302198343) (lf 5302198343)) (node (lf 62129856946225) (lf 8707655926492527198244) (lf 62129856946225) (lf 62129856946225)) (lf 878301993096364056)) (node (node (lf 97318121824421) (lf 900806791725006878) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948559) (lf 114358336749576) (lf 16174948559) (lf 16174948559)) (node (lf 1693419988264484952) (lf 8707709972986590625834) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 139648916504620)) (node (node (lf 62126769446929) (lf 105557411708972) (lf 62126769446929) (lf 62126769446929)) (node (lf 1007699) (lf 93468420816916) (lf 1007699) (lf 1007699)) (node (lf 3440927) (lf 1099008063799459948) (lf 3440927) (lf 3440927)) (lf 1080980466318344259))) (node (node (node (lf 9961593089371192508422) (lf 927847081589604368) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 69823216705567) (lf 113257751363642) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 16376070260) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 1269907) (lf 7379562404179991855128) (lf 1269907) (lf 1269907)) (node (lf 128107132035271) (lf 14161412144) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057856689) (lf 7674692301558441803812) (lf 132507057856689) (lf 132507057856689)) (lf 1144003925751349272)) (node (node (lf 8560118009301034123428) (lf 9371846796239801221150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 102762974726248130400632900) (lf 6494019600652427411464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14020074998952721350716) (lf 1044936280431722544) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 107214598504502)) (node (node (lf 7852154917) (lf 954873077803057196) (lf 7852154917) (lf 7852154917)) (node (lf 761941) (lf 8707628896098669903892) (lf 761941) (lf 761941)) (node (lf 3424567) (lf 9003056046445689634876) (lf 3424567) (lf 3424567)) (lf 139648916504696))) (node (node (node (lf 12013707411) (lf 123153356161040) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028284) (lf 9371846814931498893376) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315742763) (lf 129756331606096) (lf 7315742763) (lf 7315742763)) (lf 3473791)) (node (node (lf 303139) (lf 954846691940007960) (lf 303139) (lf 303139)) (node (lf 1712331) (lf 1098994318561935396) (lf 1712331) (lf 1712331)) (node (lf 16846315699) (lf 6936741474914936373286) (lf 16846315699) (lf 16846315699)) (lf 1080971123556745246)) (node (node (lf 59927477755949) (lf 954855485616783400) (lf 59927477755949) (lf 59927477755949)) (node (lf 1777863) (lf 8707718961494147710984) (lf 1777863) (lf 1777863)) (node (lf 9445881521099197104318) (lf 8707800048277673082928) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 139651063988282)) (node (node (lf 135802102669491) (lf 131949449314348) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564909264) (lf 97867541135396) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293509) (lf 8781713156148537688168) (lf 3293509) (lf 3293509)) (lf 86864371630096)))) (node (node (node (node (lf 1006706695) (lf 1144006672784883728) (lf 1006706695) (lf 1006706695)) (node (lf 34638710399027) (lf 900819989085880374) (lf 34638710399027) (lf 34638710399027)) (node (lf 8929278100447367282850) (lf 103365502009386) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067)) (node (node (lf 10671546515) (lf 7822176175558769311768) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 9371954905720602493000) (lf 1614019) (lf 1614019)) (node (lf 140203907735787) (lf 8560054952304818077732) (lf 140203907735787) (lf 140203907735787)) (lf 131954482479120)) (node (node (lf 8486322021408760414342) (lf 1008893184392396830) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412361) (lf 1062965523153518652) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 9002803834970951778346) (lf 8523800679) (lf 8523800679)) (lf 105564055535660)) (node (node (lf 1071961176731336846) (lf 8855446054063609479208) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5973286937) (lf 140749837549582) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 882808893406216252) (lf 3326217) (lf 3326217)) (lf 1144024264971190307))) (node (node (node (lf 92919001325703) (lf 1080963973643681808) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362575917) (lf 1080969471201902650) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 17181311024) (lf 16443547845) (lf 16443547845)) (lf 3342697)) (node (node (lf 119307280490633) (lf 8264961083723387158552) (lf 119307280490633) (lf 119307280490633)) (node (lf 13893165191) (lf 9372026976508780085344) (lf 13893165191) (lf 13893165191)) (node (lf 62129722695761) (lf 828760198977306660) (lf 62129722695761) (lf 62129722695761)) (lf 878307490654584856)) (node (node (lf 128104984289447) (lf 1144001175226892318) (lf 128104984289447) (lf 128104984289447)) (node (lf 15101206729) (lf 6125057697579801018376) (lf 15101206729) (lf 15101206729)) (node (lf 1007731) (lf 8707718980185845383210) (lf 1007731) (lf 1007731)) (lf 864791194952532022)) (node (node (lf 131954281685160) (lf 123151745237036) (lf 131954281685160) (lf 131954281685160)) (node (lf 1007643) (lf 134150351650836) (lf 1007643) (lf 1007643)) (node (lf 3326245) (lf 9002866895261339729980) (lf 3326245) (lf 3326245)) (lf 1144030864524427348))) (node (node (node (lf 113260302033030) (lf 105561169854480) (lf 113260302033030) (lf 113260302033030)) (node (lf 106115691372703) (lf 1144030862041055290) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129453998121) (lf 114361826410556) (lf 62129453998121) (lf 62129453998121)) (lf 3187075)) (node (node (lf 12617728148) (lf 864774699392434200) (lf 12617728148) (lf 12617728148)) (node (lf 128107668971721) (lf 13154017348) (lf 128107668971721) (lf 128107668971721)) (node (lf 141303419314385) (lf 1153024869706203172) (lf 141303419314385) (lf 141303419314385)) (lf 878301993499017246)) (node (node (lf 8560118009301034107016) (lf 9371873817837565493278) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1098997070630109332) (lf 6936768480020026228744) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884496544902398014) (lf 7231970450385677025328) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 107215269134394)) (node (node (lf 7852236821) (lf 1144024264971190316) (lf 7852236821) (lf 7852236821)) (node (lf 778271) (lf 828760197903564820) (lf 778271) (lf 778271)) (node (lf 3440955) (lf 1153051259596275772) (lf 3440955) (lf 3440955)) (lf 83565836697616))) (node (node (node (lf 5704458261) (lf 139646433427472) (lf 5704458261) (lf 5704458261)) (node (lf 106115691421881) (lf 9371873836529263165504) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906726091) (lf 130857453863016) (lf 15906726091) (lf 15906726091)) (lf 89620398407696)) (node (node (lf 1368227) (lf 1080947481506611224) (lf 1368227) (lf 1368227)) (node (lf 1941713) (lf 1044957720237375526) (lf 1941713) (lf 1941713)) (node (lf 991349) (lf 140749837746214) (lf 991349) (lf 991349)) (lf 1144021518340046878)) (node (node (lf 11879669903) (lf 1144006672784916520) (lf 11879669903) (lf 11879669903)) (node (lf 2023635) (lf 9003056017858387312648) (lf 2023635) (lf 2023635)) (node (lf 141304358904001) (lf 8781695110963702595632) (lf 141304358904001) (lf 141304358904001)) (lf 927848738507571264)) (node (node (lf 135802102669479) (lf 900819985864540214) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564909264) (lf 107763145932836) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424585) (lf 1153055660595642472) (lf 3424585) (lf 3424585)) (lf 900806791724777488)))) (node (node (node (node (lf 10134560903) (lf 109955994976272) (lf 10134560903) (lf 10134560903)) (node (lf 94905178124558541550665754) (lf 8265096208204882935862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 127554758180906) (lf 7852630117) (lf 7852630117)) (lf 3408225)) (node (node (lf 12282159239) (lf 83566776385560) (lf 12282159239) (lf 12282159239)) (node (lf 55531042054213) (lf 8855392031758801862734) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194319) (lf 1153014974101405732) (lf 16175194319) (lf 16175194319)) (lf 13087211536)) (node (node (lf 57727112241189) (lf 819741997492781086) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 140753327775852) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 9002812842170206535722) (lf 16577880247) (lf 16577880247)) (lf 109964249595948)) (node (node (lf 26941055115281) (lf 100059450884140) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368537) (lf 8707718964792682594318) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 1098981675520393276) (lf 3522833) (lf 3522833)) (lf 1008919579315667022))) (node (node (node (lf 92369178402950) (lf 109955995090960) (lf 92369178402950) (lf 92369178402950)) (node (lf 35738356244535) (lf 954873077803057210) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449944167) (lf 127555295051826) (lf 7449944167) (lf 7449944167)) (lf 3375473)) (node (node (lf 972878684850667668) (lf 864774695634288664) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57729796874309) (lf 1004399483054063624) (lf 57729796874309) (lf 57729796874309)) (node (lf 13577312605488510795824) (lf 1153019372147982372) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 954870333587488792)) (node (node (lf 128104984289445) (lf 8855301933377975222302) (lf 128104984289445) (lf 128104984289445)) (node (lf 1080987069898670280) (lf 8560027915313891016712) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114816755) (lf 8707908131370195288106) (lf 17114816755) (lf 17114816755)) (lf 900819985864613942)) (node (node (lf 100067571941522) (lf 900825483422728236) (lf 100067571941522) (lf 100067571941522)) (node (lf 2056403) (lf 6567779561946705330196) (lf 2056403) (lf 2056403)) (node (lf 3244331) (lf 1153029269363392572) (lf 3244331) (lf 3244331)) (lf 123156242038880))) (node (node (node (lf 1225023080250851336) (lf 109959216431120) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 140200686117023) (lf 131949449314362) (lf 140200686117023) (lf 140200686117023)) (node (lf 1080992019110461640) (lf 134153036005436) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3416479)) (node (node (lf 10551960982613777399822) (lf 8265042148516679974936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560226109437932765320) (lf 950352990869733412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9445818464107210014928) (lf 1153035864822644772) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 878307491057238046)) (node (node (lf 26941055131685) (lf 9371900839435329765406) (lf 26941055131685) (lf 26941055131685)) (node (lf 974937) (lf 1153018270757289992) (lf 974937) (lf 974937)) (node (lf 141304358985975) (lf 8781496952580097933360) (lf 141304358985975) (lf 141304358985975)) (lf 116559171977274)) (node (node (lf 1387172460260261908) (lf 1144027563506122796) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1826975) (lf 846777894948012052) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 8781713133058793504830) (lf 3375425) (lf 3375425)) (lf 900803493189845008))) (node (node (node (lf 14295441557) (lf 711652307900809240) (lf 14295441557) (lf 14295441557)) (node (lf 141300197744817) (lf 1080969471739166784) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772246187) (lf 134156391448686) (lf 15772246187) (lf 15772246187)) (lf 92369915805712)) (node (node (lf 88255274378863047984037892) (lf 756691602709479454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465414) (lf 1062965521945559082) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134706416615636) (lf 8707718977986822127654) (lf 134706416615636) (lf 134706416615636)) (lf 878307491728326696)) (node (node (lf 16040468647) (lf 1144006672785031208) (lf 16040468647) (lf 16040468647)) (node (lf 1630359) (lf 12349194254) (lf 1630359) (lf 1630359)) (node (lf 141304291786944) (lf 1153055656837546032) (lf 141304291786944) (lf 141304291786944)) (lf 1008913531800387648)) (node (node (lf 9076653869361651826838) (lf 100063611666486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 130852890460196) (lf 1990885) (lf 1990885)) (lf 3440975) (lf 86869471903760))))))
set_option maxRecDepth 524288 in
private def p23457 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3341ef80910746380c07283f304f209f476a80d68943128428e4f11900625a44b5824b04ba31a2750c3410796381427c8ea09df725a412880c51c0225ac2d9853d1e21396e2968e5b0b953bb675f86488c2319a4308836a8a3b147429084169d8f09147578eec9d6f075c0534e7b876e3ada569c4f10a590fbe1ec833d07420fba401c96912da3b1c47e8efb042639ec6288ad3100615d41344ad392d225d44b68efb15a53abe2d5822b1d5d3bee77d897107b20e8c1f8833b041a200a77dc96912da3b1c47e8245011a0f5c4ba83911df53cee27a896e9e73071c5f84f0d879613e474c4ec792d225d44b680cd1e72223c109808b0732314476388030aea25dc12385351e1a3aea401c80312da25cc0db81af184d3b1e4b4897512da3ce4569c21315a6223c1cc8971079a0f9c4b58625047e3b1a2f3c5e90bcd3aee2ef85a104de029c1128eba9e730f7c0488e031e720e8c1f983f10676099c2bf4f3992ea25c41c883d107be0244701823d12da0f341f3896b1e6f1894763c22b1d8d3cd64ba8f1d89e213d478e4f338cde180632286009e6315e478189769e5f25ac1258e009e5b00bc0554f0387ae09447814f2b89ee14b2794c49b05620bac1854f278a26383a792c5571d820f9a791c39508a614ba790c3d91e353a3612780cb1d193c7e066825687c70e3c19183e29e3b25bc772c3431dc93c6e04e82611c053c661b282ca9e2f14d475b4f1586760fba789c3d50a32155c126896a9e0714d47818e009e23189c3388eb69e1f0e3c19283e49e1b19a43338ebc9dbb177c2f286690c4e16ac3128edd01b93ad675a80870c5203742dac5e90b693c2e0f485cf8c9e173a784c6211e0f193c2d24f0584de14f406585df0cd23a32781c0c31d6d3a0674080dc9d8f3b1c1374f018cbe19742a64efb9df63bfe2ef85e50cd2189c2d5862501ba0eac1f34eb1848e3ac475e4e7d9cfa199a77ec5df04d93bee11a826e9df30f7412f80e7078e15b277ac08b04963bd277bc3dd04be380a769ced30b553bd61c983d10196386c06e4ef38a8214fc20b4ef18b663b1c1384eef86860d5a1a9c2a706a53bb60468e9e9dd702747014ee986860d4a773c6270c493b9603f83569dc701bc0df4e1b9c36029a770c0871d3d3b7e1ee8267093a15c276ec36107cd3b6e039807f12de0d041c383508947128425184169db314ec115854a9daf06ec6c34e9b846a3a6a76ac0c1003a3aa2767c3d51d9d3b4e334861c9d1b0f54746425787be095c04e80e69da308bc2a54ecf87ce18743348e8d8b56199c7464e91871a0d047484ecd9c0a3b2e1378ec98c4a3b1e31385e49d8b08d473c4e939d26181a761c5351c0a3adc760c61d1d7f19a43334ebd87aa146412385569d7701cc06b4eb980fe035a75bc3d50a3209442ab4eb587260f9a759c5571d63199c757c6690bbe09ba756c24907ae0f3473c8e970cba0d7c32f861f07cd3aae065853b07ae02340dd824b043e175432f85ad01b93aa603d800c9d4f38ac2a54ea58cbe1972751c38d06820f3c03b8e909d4338bc1a84e9f87ae090406580dc83bb06ec0ee4e9d8c1a189c332854a9d37152c7158e048c13193c3044e9986820e1c1a88e2f1c093a5e1ea85351cf2155c74ac65d1d27197c3354e9186a2029c747c6070cbe168a746c0dd06d2155a745c091017d3a262a583e71c5738ac32e4e878c4e16ca742c52d1d07189431386529d0309bc73fc5ab1cfb19a42ef41fd812a148c0fe4e7b848a311a73cc5350a9539361ec8e4c81ff005407f4e77873a0d5273ac2a706a911361cc80aa8897113422583829c8310342088e409ce7194c2d3c6270b4d39c6215846082bb03e40ae4e6f88f20572736c40d091918b607d862c854b0a5415245ef8c3617ba735c2f3079139a621885009ccf0acc006434d852a0d341514e65873a0e0a731c4ed03813986239848c9cbf13142464e5d885e041a72dc6690c9116262c480008b5310d42464425852a10941a682a48b2b16542d44639886a040a21cc439020703d408145b98cae16e2243c639090d11de23a847707913966269848c9caf10e4083c0f5020d395607a842f0205394e1b981fe9ca30e741ab4e4f8276040607a8100820b03d421d810488ff11fc0ae462d80de13b40e2458b8b1618b41fc4e4d87360fc2725c0f30036042a724c6690b55391e216845e9c8b0dac2d7864f0c25390e07d8e41819e071271fc4fd10d138f600c8441021538ee4ba845713a917e613985938c9a193c2f145918ca2194c2c885930bf2169c1658367015138e632884d78c8a17e2233c4d708cb119c1fd84649c6f0f641a1839b07052cfe091811b167d388e1ec832d05d60c32072c0cd01c90b961ed8e2285bf0b941b782de9c6b03d421d81069c67033c0064e31874a0302717c61f1c5b197c3034e2b8cbe187a714cbf7027630b20a9c0f501ee054a713c3dd0706157c1e4456987ba0e0c2b483c89c4b099c5234e2385620c42710c3d9066e0fba70fc4ef038938760558e1b8b5619a42d04e1987ae032c29e80df1c2f155c061c5b30c4e19c205dc0c306e602ea238c43f08e2125270ac42b08bd384e113826e9c2308fc707c1bb03d1383601e82e09c170e642964e09848a3802703c4b1095a372a702c3d1070e0f2c1f34e03819a039a700c08d01b937fe1e8832907260faa6fec39307c5) (q (ReplayFast.packedGroup 6 0x17a42e443b98c4e0ee22c7c6270b1d1676313859c8bf7189c2fd45ed8cb217b21b5c64f06d518ae327864c8b8b193c2e245c38cbe170a309c6690c25174e33485d28bbb177431e46198bba18da2f8c5dd0be10fe632b83f88b13195c2c446178cae18ea1fcc62b07f1185631783f8877318641dc46138c2e0ee21b5c61306d5163e30a836a8003163c0004f8b8a1e3ade29e80cb1d6d0f8e1e883e29f13023406ec3d701b93e1e1c983e587a20f921a9c39d06a53e160668f838122039a2adc3d50ab53e062898e0a9c130f5c7044ee381f63b8a73bc3431ced1096009842481cb0f7c0724e1f81f6387a155c297055501c61a48070822f03dc08b43f587b20fd21f9c3d907e50fc61ec83f086b70d0c1ad435586860d521acc34306b10c361ed830c87ef0f641fb42b985320ae2187c3db061d0c2e1ed830a86230f6c188431387b60c4a2b9c3dd0ae515ae1ee856a8adf0f742b741c581f607120e1c0fb038506fe07d81be838303ec0e040eb87be03aa073c3df01cd15b61ee856c8ae30f742b84e6f81f239ba23fc0f908fd38861d08e209eff0034754808f01793df61ec83a1067a0fc27b1c3a11ec53dee27b85309ef3027413080ed87be03b27bbc3cb1d213c6e1ef8f1a9c070f7c7014f2987ba3ca27bac0db076a0c027b9c00301013dc60458dfd87260f440558f091bf903a61ef80e89edf3bb42964eeb87ba09947754f6d879a14d42878f589ed7143c3124f6987b60ac41c14f6783b233027b2c5d50b593d8e1ec833707e13d8630686649e2b0f6478a43e787a20f9a7acc3911eb13d7e289852c9ebb07ec2a54f11810e3c427adc32d05f53d6632e854a9eaf192c2944f5587ae021c06e4f538b2609b27a8ce7d04e53d3e0398eee8bef193c2fb4f4d9e12028a2d2c5a50c9e178c1374f4b891e0642731c3d50a7a398a7a4c52f0c92199e33483d50cce155a7a3c53d07aa093428c85569d9f3b3c1b0835f1c2d019601880649e7b0e4429e824f1d9d3cee289852e92d300c4033459b87ae25a2032cf1900ca17dc327859a9e6b115422c89d28c370abc165458d8002186c2c64eb587ae3ad2798c087014d3cbe01680aa9c030f5c1288e009e530c5418f8f2913812d362858513070602544d04b43817602f404a820c8c1b189c306459f8bd2167a2fecb751686047c5a640ad8cd217f2051c0ad06c2028a792c0a71e3b3c1c2f1435386860d4a73ac3431ce93c6622c839500620abc18d82ca8c8b179c13a46438c8a190a789c5df04e50b9619982e49e2314ec2878eb69d030f5c740465d8a5a07ee0fd865c9cff0904043826f1cfe3a7a77dcea50bc13ade1278e1787aa385a759c3991e5d25de1ea8eb292eb114c165496f8a6a25ba4b9c22b12e314ec4b7c4f71d1125ae0c5821503fd23f624e8586911f3adc29646258722381427c8e848b670f441e685351e490d5e312897506ae25c41ec84f712de16cc4bb85790a4615b41f98c810a7e0e6c28145b392de0d5c77d896b0a7625d427b86251e3e23f4065822507ae25c4287824f111e155c63486690ce215ec14286490cb6189c4b98c2b0a9216cc25c80dd06c214a277dc97106ae25ac77d89770af208bc6304efb92de25ac1ab86251e3e23f4127822f18a5181e1e7860683f7197c32541f983f20e040fd46078a6a143c1a0838b09ea181a76dc0871d2125c64ba897107a20e444b583cd07ce3abe30f865f0cba3a5e29d84f71da13a3678c85289c2f385c06e496d80fe25b24b7c35704aa18924b6c095073e02fa447c53d1d19200e1a084f506a10d5e4b6880311fa0d5c447808712d609047578e9e8b5713d47514357900623f41ab896d12ea0e8c4b582411c26177c2f186690c9e16ac3268e9f06c20da478e852c90070d5c1ec8f1b0c490d5e4b6897512e20f441c883cd07ce187433485ab0cce0d5c447880311fa021c74f896a9007189404e880286af25d44b6839107a20f341f3861f0cbe197430e86690cce189404a880311fa25ac1ab8ed9073e3cea401c3df1c06200c4b54357819625b4120897507220f4470985e31dfe3b743278369079619344b7852d068601fc27883569cc7143c1218eb292d3037473f8272900718944ba823d04ca25dc287853d0aad181e1a886070c1a197c313864b0cd6199429485550956151a37dce2d0c951be62878e968c4b25d437c86fb12d2144c4018625044a25ac27b81bb0a763a244b88e6311fa023412580cb1e85398e76a8211189e398c61c4e8987a20e441e68e889ca30d0c728462592d23c4c47e808d07ae200c31289711db6223c79a80d7018a3bec7988f1112ed3cd64b489750732144c0398f3d1e5f029c7398e0a9db718944b883d91e2623f4401896912ea0e8c79a83f30af23cc44bb80c507560ec478b80d71d72199c039896f0cd20e2c30283508c4b3c4c47e83d712ea25a42898391079a0f9c30e86250cd2189c2d586531db60f5c4b480c51e5d3c4e40183df1e8e25c478989771dee15e41b983f29e8f03344ba89690a260f441c883cd07ce189431386531db7035c79e8edb1c16223a7a2c4f50a593d0e0f485cd843e17342eac65f0ba9172e33485ca9db725d41c889690a263cf476d8f418c0e197c79fc64b0a593b6e1e68f3d1db53c4e37d86f910063b54447853512ea25a42898f3d1c16192433486671e253cf627b89749dab) (ReplayFast.packedGroup 6 0xc547e986050c1213f4056866106020ecc2a5822f135d26864e180671ec626fc05283a307e20cb44e082af07a60cec4e38389062a0d0427e89a1121e03347fa49a1814a019c1d189c908a627144d08095017a02fc0158e3d1ff52716046871b8a26163e7bd858f0ca51c5e0468f170df714641b5866c89d71bec06d437b856e014c71142f18b6a1952033c0a500ce1c5c38d89c500fe0e7c7778355086e3c3c2808e3309d613b4178800d06f601c2801cee707cd40062758500938b0294033839f00fe40044e280bb017e024c02149c5938a40044df838f00ce02941cf807f1dde13c41e6881d064a0f94310862b1ff62722800c067014a39d61cf807f1ce93ffe315852c9ffb02540604fd583aa2fc27cec2b106153c3e01b809301791c6622a85308e2b18ac2fb8f0e88a33b9c1f443f9870202fa1a7c04d01bd019e4e2806700e6270c1e58387069e3e741a8434f89fa270a14fc0510019019e03389bf138a0a7c192881c853f3f5403389bf138a270c4e4881d014a0e1c1e583e50c4218ac27e8ffb017617dc7468357006e187c716834f053e3a9425487190e2e1c5438d8ffd08a20fe411286699c66035a243c2af0cd10fe674485510a6e14e41fc84869ffb188431585309d1b00c422c8e8c9ff70294298852d08b2144c1ab820713413e8e7d18f84869f13f41a74ff9860a01642604ff78a323e4a7d3c5f70c563e9a7eac9c3138a0e1c03389bf138e0c8c1e583e50c3e3a947ea89c89e53144c312437981220392033c0a5138a019c1bc881d13860e1c7fb8073016a13f44e485031c5e3ca42c08db29fef271403383790e2e1c6c05280391c663fd611d80d6969b083406046fb86ce0c021bcc9c307960e1c19c89c909ea0de47e986090cc23f521bcc0a5074a02f41bc837b06fe2d3416e852d053a1bea7f9c24b01963e22033c9c3138a271c40e832907960e1c1f2861f0c5238b42cf8fd3065202941d287170e363fcc015803d06ae06b40334ff3817a3dfe0498f7e9fe31244182830306ce3fbe1da80da9fdb3afc0568fe78a6a12442aa836506093f961258f269fa701cc7e94fd98042053a7dcc29d09e23ba21bec37d06253d0613280e685e30d0c1e482f106a938f671c82ca9397013431d48a19e820d42262c24f1ea9029645080a5062a13141c68393138639344e244c59c7a271c18a881d1fb227147268f7d07e20fd44e189bf13920dbc2ba83cf063613d44e589c10a6a143c175830b091e13142aa82fb0cd60a747dc4fd9862a2074192831f137e270415882eb093e0c2a71ec315103a0ca419389c51c7a26fa052c8a1014a0e644e440a5814a270c7f28fd91fce27147f4c33b1c993f9e45083cd139213dc7f34fe5814a270c45089c71fb23f941e689c5073639347b18fec9fcb3f644e380a5138622847f2839b1c9a3fa47f6c9bf1fd601cc4e484530b223dea7d9cf071f653fae17a83549fd33d8c7f2cfe51fb222844e289c91fcf0f94310862b0a5a0da46fe4fd99fb227141e688a1103a00bc4df8fe5014a270c1ce89c507ca18843158f0713923f2c0398e749fcb13dc4e44fe38702039a71ec3a107e102964508e3d139213d47d889a11e3602927f0c09d04c2039a052c9c909ea38f41e788a1121e021c03b80a49fbf0abc0268fdd1f65029605283509fbb17dc1654fdb80ee02947eb446d88da163271ece3d138a3f66450881d005e3d8c4df4fd7879e01dc7e94fd59d2e26ba7e9c4fd06a13f4629182650ae52b4e5698eee9eeb032c7ba4fc78a1e3f1a7e7c0870cd301343344fcd8c0216c27d5c3931f553f2e0538fc986d214b271ece3d1c5e27227e3c4910aa93a3e74780a29f8b0ecc2aa4fc3876e155a73dce491d7e380673d8e009f8313e403b8eb29f7f0e6c1fb4fbd8a6a3eee28785549f7338b41a74fb79f5239cc79d4fb5894a0c3a7d9c5af0bfe19a27d8cfa91ce63e027d7c53d1f5b143c2ab4f4f89e23d3a7d5c0771c5d3ea604580aa8b67143c2d94fa789ea3e962298e8c9f47099c13089cb13423d1c4d74fa18862123259fc09f167d3e7e76083e69f3b38b430f83e69f37172c7934f9988563854203c4070a0125d615789749f2f025c0064f958a1e3e4e29a85569f230e4c1f54f8f86e6039237dc6fb069d1426175830a8a0714241ff85029f1b0e3427a83cf1e7f0d447488e2d06d23cfa7bac53d0496385a7b3c3b5060138be1e584f507ca38bc1a8458d8b1a18527acc5230ad90af615e8610814b3a3c0524f3d821e07fa787cf0f0a513bfe1ce8e749d3718ac74d8eff053a13c41ad4155821e0552788c4f51f013c3e1b282c69dff114c2984edd9c9218741f54e9b8bee18ac22982c706ca14ba74cc10f03f138f603b88a09c33008c1c14b3f81320032334c3d31ee9197e1e68f5880cb0c6c0324659879a3a6a1e8c3d11dfd195e1e88edc8b230e5c2c8464f81963c42326c0cb1e7918f61e58e988c77093c70c463783ae3d9a317c3d11e1d03fe21380fe8c4f048459f45e9824a38f206fc3d701bd0fae1e883ea821703c4085410d81e204320adc0f302b50a8614a82a085470a54151430187a60c021a8c34106a10d3e1a0834e87d30f441f4455787aa155a071c3d701c5036e1eb80da81c30f5c070455987aa15622aac3d50aa915761ea855c860f0f4c183430587a60c1217fc3d305fd0c0e1e983028b93))) (q (ReplayFast.packedGroup 6 0x76e0dd80cb049607a42e88e871f1101e614685c71bc60824101807914aa23bc4ae81db1c420fcc548838510d23fcc01785af1e0e3ea20edc579204d01e610485c7051a140c27e8de31a66012203ac0cf01ad01261a0906b0d961b1c465888b0376032c12583d7079e13f429d822f043e175c2ec85d30b8a173c74383b90cb607740ed81e703d2038c2a7807900ea145428d80490036108c236428d84060a345118209117601dc2e38de312510a362e38de3040621f44fc8925051a09f41418579144a140c12784f7045e36da146c2030412171c6f1887d13f22ed4146823d04ba24940658a2520b214f445a8925010e385a5dac3f306e2378c49289f904ee140c27b8bb5144a3a841e3856c9d4327e46f1892509ee2ed451283f306da0fd41ec8e910a7e15040e0902c9d230bbc1e44de3819a035c1419030976b093c6f148f1976a071c5d6487d8b8e0824101850310fa13e4104820311e222c4699c077176d23c627c8209040614ec11788f11d2234cc14382811bb534ce1048203113a08bc75080d71ac2033c0df8d8b039a335471e81071baa0ff40b1815d1a653a861418c809d2313e45f2828117aa413c44e48f180ee3a4243ec4f9123e21f429d822f00ee2f94140907d17a9171e47890350b8e082410190691d664204750891f10fa0f3c81b8fd69d43080c10485c71d66420483480731d4222dc83883cf1db5420650f89f9203b13dc29d822f1d113ace10485c720d240d428182031dc601cc2899081011a41dc80e83cd09ee40ac75988c4a03b294482084f7045e4072840c51320d241dc4ac893120ff0f348154d9389ee364c498507da09e242a80ec24b20393a4604384f7079e3a4281bc609206d23c647885790b8e13dc83dc503190141e611781bb1b160a046a54d938376364a70dc08d1c363e2274ece9d06a141de289903ea08705740c485410ae5410652881bb143d171e10482030b8e27fc45d8a2320730e341e784fd1fae3bd630486611385171e10480730b8e295482688ca8b8f06ec29d88f10a06080c771820900e640d4835822f0b8e23bc4ae80cb04963bd410f8aad0bae15e478388ef07e60e1405345c7845e0f3c27e81dd1b16171c13b860d1b220d44125838d111540d6478820920823bda80fd03503b923c6104820311e2407a52dc1dd14b523c60398209040623c4287903f2072410c1cc88b50b8313dc2e0504380e623c4287903f0a6a13dc29685c10c923afc2ab823d049e410c492502b89ee40aa81cc0730a1e40fc101903913f141d627b822f1ed9417e126905ea0e7057c0b6816b1a5d35760b281671ab9410e0669042a0e313e450f5069872241a2837c0871c363d52836c3a907cd41ae046808b111541a61c5839911d50b3e16b82cf07051116223844507050636186818d0615412e0b2816b1a314126822904aa027404c1f25045a08a072c8244f7781163dda833c50f0a2620ea81dc621011640ea832c08b014d412e62f904b188124a645d89291445418e629827d18c14186287903e9ec33d8473c505f92be417627b905b8a6a3dbc2ab50598a1e144c51250579dce0f9282ac52d1d060f9245ec50f0a2622f2829c06f010141461cc862b1e0e14bc1b480a6851b06c4146504f847213dc1c583cf06a2183c30485c90cc207840b6854ea0231824330854e92530f3c27e90111d22021c494504d879e4042825c1c7180141260ea8beea08b411461d5047866a0fd2822c1cf17e540a61d583a91c2d407e7718503205223bc27e901ea05301cc814838d079e13f47eb86090cc2270c80889fea087039c820c097010140fe1c5903d89ea0f3c450503989ee40e281dcf07014d40e6287807304121704462808b1d6517060ee8f471d7e1702478d03911e2289452b84f71f0207742e48654a0730e2c27a83cf11420d442898609140240de3308e96a06b18342e3503386760fd2793c24d1e4d077611781dca0630fcc13b837301cd40be7c08eed1e8d406e752901aa04f295481388ee9e173d1c28c824d1e1540b606b828304ee364c6f1821d02ba351280fc8cb045e407a815c65d1d2d40a652a902794462acc812cf47049a022c0dd85191e15408e04590218a263d1c12681bb1e173c2c336501f91f622ec12681bb203b364413b8d8aa037152c11280d6a033144c7b78f46a02f0ca41f45015848a02341e8826e9c6300f410380951c61404e333861ca023022c27e8e90a01f3a942a5415583620552000c5f1000140362918feaa01712742b750099cf61872803c021007d401614d83c89ff70f3428783e71fdf18843158f2a9fd712742b84fd39e223a0c7024fc19d9e26e27d1c3cb07c9126e24d830a9da73b4c7024f7b89fa270a7bac38101d93dc601784531f6d3b462878fc09c0319b47004ecf8196093c29e8ece9c7b10d40834dfd8a1e14b24e4c1b1021e053a4e3c4f713c927160168dfc938714ec76849c1894a065a30ac6150bde0a8238cc02d0e32194c2d380aa8317062c0ff49bf809a3fbc181481d809a036a262c0cb098916de0168f70814b17c42db4067814a207403f8066935f02b418049a185720e0a033c0a500ce20741d18feb1c99243e0468f74903b019c7b189bf13860e241e789a100e6207448784fd06a2181475f8fa3014920764d089c300ce02941d183f1065a270440e804d079e3d8c4df82af0712) (q (ReplayFast.packedGroup 6 0x17f655685fd024a04ac6444d23852e104c200839f1a0314047744cf38a860f22671c389072a1ed2643ceaf18112dd66f38d6d095e37a25a5c13d02052bde36684530d712ab65ba8d01023a338a512caad0f79189e5128af70c4e321c0938b4a99670a5c14c83a505c132b6127855717630da406e4b479606348c0b68d069607057c0b38d508b9b173465c4afd874a0a5c14c845d1c192bee1ee834505322bae2918aea869f093c1a74af9873e2d1a24dc29b0532126a57bca2516ba32b408e8cf295e704fc72a4aeb812a0e0a572c1bb18752b865d881cf175915460d38ae08a9315241d4855095c3121425f4add872238ba458c24b11612b461c88cb2958b0ea41db8eb495870aac17d4abd84a2093c4cf45e98bd22af457e816b15c12af60b08ad08bd32c0c572816515f503c607885e895772aec26c8af915e604745624abb957a2b74575812515752af657b8abd023e2b0a57bc11d02562bda574c0f902ba103c0064ad182be2ba2566cac915a2057c5664adb95922b6c0b68ad0828b10bc0a281029a23008400e819295eb34444a14abf849e27d2326c3cb0c9904860908af5157e047457241219a8e046c0908aba9a8f2af40938adc93170bf4238490f8a32243a48fc249048e090c48f48ff87ba0f7c47f83dd07be351c480824f1315351e1ee83df0482090c4844d3384a209344964d11849628ea0adc04702b525ee00d810a91ff25ec47f897f849225fa085c4430215342e1c38fa29a0b042c22d86198c3216f2673c01d00ad32ee1d183f29967013418f8edd01bd329e1578317060132861d180be993b0e441c78a98991f0ab4247831299070b5421682aa987f0e3c18b83e498130e3c1f54bd79d960f9a5a3c07f06a92cee3218622966f0aec22f4a25944a04a4091812d166d2896512812b023e2d1a512ca2516752f565ea8d2d19a2057c6ad4bd597aa05840b58c9697ab32b40b28d10976b0d5c79a8e3b13dd2b4e5f78c09023e30fa556c7c108a61e42548cd0b194e05946aa4a5b8b3e18a21fbc32d07ed295e2298dd094a301241084a49993a339c0b18cb288f711ec0ae4a2983620a3a512c1251905287e09e810093ff27fc50f8d4902be32ea50fc16302ce32824ffcd1d1a0a05b464749f99b062f5c0ec8cb692bf0e6c1f9495986e23b7a498c3731253096c70149259e123ea20a8c0f701ea054247ac08d0a260e44128902911e340241f348bb8c563c1c45d48eb8732029a45dc39911763e02461c3b305fd22f607583c506fe0c4a45dcf4f014d22de2768e688d971b2c70148b58a0210dc1aa48b18a260e647f980cb0b5e386c315807315a5221e29a852d1dda1552188c311061e0dfc1e280ec910b14742b8487d9c061764365c09b0019172629d854a894315b4250856e8b8f0e4c1f345ab87860bea104c37306fe0b8203cced31f11012602485ab041201e483485c90b8e13e41e580771e7d171e2d585c90092082403c906904061b2c1418287079613e4281887d0a2614b432586531d4a3b9c1f285c7110a23242bb88cd1cf208e444f488586521f6a2e3c3cb0b8d21f6458902b045e270c45e8d610cca19842bb8ee70c5622e41f284bd0a611b2e02485c903cf140c0f346c7881a1412307c60f11e207340e48bf28c1f2ec461d81d317dd17261048079009241a42d5820309ee0f341f3861f0c423a9431589c30a5a144c4fc45c78a2640aa2e2c3e70c4218ac783888e809301241018a230b8a295411781bb0b8e08f413b90628b8f17640df8c3b0506310a2e2c0490406288c4ae8a550a9f08bc75541e19eca087a0eec4fd0c7901262d583cb070e171c104820309fa140c02480771fae183c30485c90cc207747bb89fe83bb08bc29d81dd17ca07842a7828117aa05b44d5404989fa22ec4658049045e171413b827d1bb5171606688cb045e22ec0dd80e70b8a0e0404b824d037e23ec83c8d8b050622b43f48edf034e23da2d5c0790412080c2d58a2911ea2ab41c6807709fa3f5c30785c914b517360af8d468b8b380c6c88097037d16ae03c8209040616ac47588b709f2171444383b9118d17162e288c70a061b1a2d5c0790b8e080c2d585cd12b24104528850309ee1b1e1178c4118be06fc13b85d9812e380a2e6c4f90b99173e06680d68b9b01dc2818bb68b5701e410180870b56287c1dc8a508b8b22dc0dd88c6877311b41dc8ff28a370f0c2b7451581363e5a243c1bb04961734236442387160e5446e428d8af20fcc1b883731df1079e27a8c8083b7015407440798412171c146807903b6108c0f3446d811a3f92211c51307160f3c81541e79bc60e2c1a0851309f2079c43f83d7011a14b43248ebf0c223c5c466857907ea388446082af065a230a0f3c0772099076e03c828d0b8e378c104820303b624c40dd81e707e60dc4211895f0a0613dc117846d04ee15b429f81c11b2511b606b8d8b019e06fa211c2090b8e378c0ed88850ff20a3403c81e71c42251c017808b073224c479385d10b4e3ea20f3c885073224c4289857920be257a0edc28d0b8e080c0ed827d050615e406b80c5019e06fc0f38f0314ad079e0dd824b045e361a0edc28d011a01e42898e2103ce076c51f43b99d0e17420f3c3f3070a0fd418a828d011a01e410481e7118a210c0178fa90b42392405684871492411c7b88a5283cf0a3404680790a26) (ReplayFast.packedGroup 6 0x3e3686a8e88854f08f452088fd06723e341e18353054e4004871c43105f543862c38a590ada14cc74450df879a0f9a82ac3cd07224152863c49d216942ce04390b28b4709ac27b82350b463e34861c3a307e20bd457c4645a18606ac32286548b4713dc862823504d6431c2d18f8d8a062aee11d8c5e908301dc7c645a39ec6168c726839b062a0cb442081af04ea177c2f085e31c9202b4752862b0a6215242958fc9147a12ac4df484187361f6c41f884107323cc422982af00e62aea863d0c721bb15d481950c79ec613dc86288c91486021c75190c71c9a0c54196884721662932843c523210d01960d480648b47168c78385951d4a178c32a854904ea12e42954f71846a13dc13785e30c563f247b883ab1d013f261b08fc8a1b7129485a4fff86c23ffa298c453072a18ac29883651e454366287824921af14d44bb50d58a6623f2869c391202943462898f16a19f0ee450150cd872a114c7a450c7a18e294a865c395206d2afe1288abe954b12742528aa49dbb37c473ece7d1db943260ce8810a18f13dc862c0cb0482089c86283611d01431612080cb044e384c7408fff0bc5272e28789caa15f148c13190aea187115429545f98bf214b2860c1af04e942fe1248f94a17b083c6224fff86d23ffa31dc50f0c7542ee2298e64a1730e6c7774e678532399a85bc4f5101d3ee62f18f449df30e8477c45318c5617dc2988fb9058d42d629182630ae542ce017804d055e3ecc22650b18a46098c7f54fc38732143c1248fc2a15f15d47f550478aea411a856c10f0366344a846cb3f0a464232855c4af05fd42a61cc802f08a602ac739852aa14f01dc6c850a58a46098c2b850a382be335a850c42908bd427e27a854a9e0317841db8f0091fb15b447e8572814f144c1cc85df0bc6172c3158f0703d23e040e880a6a13b100c20a8500880f0fec203509b967e423284ccd9f03a6331a84bc4010826140284acd011c65045e22581168a4f102420985271e7d33ce209840f053633ca205c4030816117a849c4010812117a222c44508bd330e07e8cc2829f100c20580f701ea117c0a748a18716228279ec0951e7a01ec08781ff03f2147c0e24f3d812a0fe479e4897912e00c43f14f498a1e14f41278f489f8714b43248e491d7e3f0c7aa509180de0712847c24f188d42361598d92a117071c66350899f020bc61788ff2a10f044c10048038716200a842c049210706c414450818856101c230507d8c9e23b283cc2b300760b82838c3fd081a1402835c04d060141a600e803e9f6f15e47acc2591eb136b627b8c4e9b4f144c7db4099821e07e40ff8099038935466a88da7096636b240ec0871039418e29d853514c1417e2918570a0bb0f7423f83c920b315040ae505787160e54546504f871640da826c2b305c5410612890378a1e417281ac28118a140c621884fe9c0316bc700502d9a6a34640b58c9ea0530adc189502781fa335245ac8b51ddd401e28990069fb33f640ab500d9c56270a7cbcf970cb5402627b852aa00f0e442964e5386e2394a7eccfd900813f961278fae9fb7095414441558056055272dc2590aee4032199c3331cb53f5e27b8fb09f6f143c516406d80da380a7d8c39107ce18843158f071f953ea603d8e1f02f504d62918259012a081405d80bf074a0a240ff81350042010a7d1c561032d3e5e75f8f949f13144c79549c1821e06c44e04f7f89e23b961cf8ee482ab080c0aa4f099e623c242e34f77844e398a500c1a504e524de0438eb6925709141208a00923f247c49589369ee308d41378e810bc20edc7adcea51e9f08d427b854a9b13089c73f488f810e143c124888f1c923afc6c44f458466068c13a4db5819609042cd488f8bbe223c1374d8f80fa0032447c3990c92168444746678a1e0924139859b0bbe0edc3334d8984923eb41db8f549a6f090c697cf511be114be1cc852e9a27127413181969733020406b4b95995e35746894b8f97322e3c0b28b949a3b347469b8d8f043636d268ecd891a5e085c68e4d89843a08646c44f4182ba0ff40834f3f85320d141c14d7b8806102c22f815082f705fc0bd85729a830dcc7bf4d1782ea05cc0ff4a499492345c0b6815f1a81345e6bd81671a2d0fe61b883f885730f04719838308160ae279ac2b3005124ae120892a9e4f00740214f1787163d122eac66b0baa087a77cc3f307e20cf42bf452b8a560d7c2984e5b893e3e72236c5131cb611b236bc2630a4602541038f3c8dab1b5436b800c9deb0904122882a9ddb024c01c80bc8d8f0ff43634edd84520694136465d846a13dc32e4edb86e60fc2769c36f07e12aee7778e0d09e20a742988e39058d026e0d1822904d901b604d806d001924ae11f82431255048655d8120910f143c4434ea389fa3a8a243c0cb090d3ace1c68fda9d570e647974ea187323ec274ec3991f6d196627e86589a67091c6994d5d82be3572732c3991e7538ee1cc8fa89c5f04d480344238732108a70dc09d1e8103fe1c68fd681df03bc07f460787aa181a706c39b06a937c629e82431f5932861028095194137a624888c30ab1379e77880de9bc70f8c19186230c86130a6c9c3431cc91976287865d1cf1340614b8413080234026c8c4fd1d39361e82b86649a930f2c1c384fd1dea0d426a3c45f144a37c2644c29705363d6a556c39b1dd1)))) (q (q (ReplayFast.packedGroup 6 0x44c620d85bb01e10d9e1b083670595422e23e815c9f8b360c8458d9e9d830f7c06690049d1739147608df09c8b0e441f54303815a3afc18140c3849214d42ac80c31ea92f0627a8fc2937f15e44af496d840a25b24d0cf850b9e09dc74546479782074466340e9819a03a2225c44b134113ae0568e4909d50d7631f8647015a3b9c1f483eb074e0d7417f455d8a4615ca181c30506060d947e245578852118a1d8c57722850ebe1d785570cda19c41b58e870762038a1d7c3b7075e39140714307863e26fc30e91312271038607080df06ce0da41da83b7060e3ccc2ae45ed8856101c23145bb8b7617b41505149881a07128a3cc51184e0a146225145a23229a41938a7c97bf2f7c5f081d51781384e11f8e12a23f08d488f507f872241fa145c579051540a6065824101bd014e029902894bb3bcc52e49bf815a39244df513987d20fac1d391389f9b0c7c7b3cf670c3a3f32528c3cd21c924ae528820e923f24ac48f500b84ba402a82bc39120ad3bb61d28eec9ff30c847fc471987321c62746c3951d193e9e1c48fa69f970e647e54715872a1c5238bc3d50e2d450e12e900b093a06d47f5854109ca122c28e437d86fa15c28a0c3650ab944fe70283cb0c3e3a947bd500d879a403486f513d879a270a89dc04516f532b60658ebf1c9214f465645c78b8e187c71680fea01f13f452a4fcd809a0c7c80783eb07560e9c1ae80df1f9a41aa89cc3610c0544c61d583e88c0701343018302a07f40fc3144e7b9cf644c289bc3251811403e18f83e91ece18725d8c3b7201e17822adce491d7e15642ad83b7176144d629a82351d6144ce27e8bb8a26318741f4512f801602024c7c80f005e263a896c5350a9937a62ad83651bd1385e77390de8b4316847838e490c42385a814c2eb2051402e2bb900a9c2f171c1d58f54958b0e4c04382510a3223c456283ab1c2d3c261c98f0888a311443384f67815a392402680e101be0d9c7b3512b810e0382894c39321bd3b2676483eaa0db0e4483650f988a643e257dc3a515f5171604385c4a24f091413948b5873e22d2802c345200944960438db4a2470f342a6512186520faa88fc24904dd447618f8a64a2334464426832914d5446e20084130a094466192832310a9445e1e68e7891d7021c4755115879a437c715854ca1cb14ec24290e49edb068c0d483568b8b143c1c883cd09ee17147b6511388ba0b6a199c2eb06653fc60268ff0a1ef3bfc31683529d370e4422990f7064618848288e9a9b6336846d88171199118ce15085ed0c6526fe02689bea2230e4486f86210c563e224e0c25913813e960178fa4937f26fc1b38304a21f12140d384c2a21b0fac30f8ea5220d14a627a8528a21712947cec2eb06563e72884d0430321441e1e68e96a20b148c12c857089d70134275510389f2342c74182a89bc7114c6f151018126003279dc4551e75380645d8e0088170f2c03b84f91f61054e2058152a1ff059c60b50fd9806046c60750fb873e3c3c00650f980560b2a2c2c58518c109c632b8270a1ef0c8c1f5506d8c9241b432950878bba16f24bfc24112fd400e80185e4a0db3afc773906c88db0e2c27c846c925709244954b3b9676130280ac2410492291a7b7c50f1ede37c22d1c1ab08aa3b4a04fc09f210d07a61c88245202a168c0e581e8a1eb10cc2188ee88c07180c2da80daa143428421484048e370e6438d50f384963ad2202c405091943c6336862b0a5143be74b89f49d273e54749844ca1db199477388e8a1d70f3c6c850e988221232873c4530a5538760438e1d01b52ee611c8bb8a1cb08c42a650a7879e429a7b2c23d044a0a2275ac3cd1d693c261e68f0884433d9411050e3803a003286cc38b079e13d47af81fb1db142d627a8f5ea157123c704506da0da3eb22cdc245011a166a689c10f1a25426e1e784f51db123f6291826311f941460399050a07f179c1384f8d86760fc21a7c0cb069d31ce11b81a304e1310e039903e977312142a440dd9de2037252ec4a3216923a61c890de900701cc226c3cf10050aa622c852a80cb13dc226806504d623a42c08c511902140c03f8af917720aa428084ed188607346018105040e426a226c23509ee019486c90c5119a0e6404384f7218a0194474823521b2212c52e90df1d1218743108629076e392478385e701b6113402c827491d3019413590b30a0623a4551c3a3197642ac1f848e99ec609ac85984231f1a13dc640857f067631cc47480871d4621ac549831b21c22a8a474cf630fd6239418d88e921c3127c70450b39c9a257c855c33b0afd426e11a8f7121b224aa7c6c249206d3d4e1ca8453055e0d042c74ed39ea614aa153c2a71dfd3a161e78ed89c2b42ac2a44e09865a3b4c2844a4b835e01346f349fb865a0fc24bec2a91559174606081ff0226010a153d09b1b1d07a6289808d03d217447738e87054d168e7af86490ca6392477382a79c120eac1f340658b4609ac27b82351ee2431411e82451d0a0a9c4be80651f1a27ea4bec2bb0b0e43846408453080e385463d4065847a09ac7c6823d04d623f4032823b18be231e28183c320020aa48714065862a0cbc4228a4b009a42cc46386d700ca25f2742c50b0a4627ec1c88e8521bd0a9e2d1823504d60a9c254858721ab08ec63042a78b4613dc11a90c51ee208f413590e1054e) (q (ReplayFast.packedGroup 6 0x262422b8c78831f02540c741d589e23b94649418f941629d442b8a390a7608bc0dd8f9f12820134125913901960782013ccbb0aea15e47ba832d004a0c5427b8027031e21545398a6b055e159450483ad127e3e1411e81d48acb0abc42a83151f3e1b5c49f8987009a28dc2b28f18831f0c540c786d7036d163e04a85d0880b38e478c418f89ee10145018a05055e114c295864b0ca23a9426b90ef058e0f3c14e8af9140d009e1c583952186299a012cf63031e00947ba8315197615e42ba832d1f3e009a202cf5f0c963a945dc806683ab29ac51b8a09072a14ec1178513037640ac1d58404804f07540138a7314d624fc2c78a36875b0f4c289808d1ebe19240568611075a41aa2c7c2af10aa01341dc856514123c6436b8986804f075427b802712761fd449c82af035a0e5448086d7125a248411785131ebe40ac324864b074e02b47528e14895f12bc2a4402783aa163c01380668baf01cc87540278dae009a2c7c3d709ee175c41e8a31146627d41ca8453009a0abc289808d1ebe163c32483ad135d175e1dc882d0acf069c03345658be617d40568ea506020e9c74b41d590ae250453f8a75035a01344c486d71472282c29d822f019644e412581bb03c1063e7cf8025031e06bc0ea886b104d0cc611f8330831f3e7c0c743318a7613dc11a81bb0a26159a0c7c025197615d40c786d7066201942b28933124e0adc113853b0a2613dc2b3c40507563d3c815865b06c23e6a202c513043e3d0c7ff85d68663297c4b1854f14550c2637780650f910ae64f7806512310ade49981bb124d07567cf80250346069465d8575029d064e39680650da5063e0c781930fda06bc482419397ce01944cc418f835606a40a7c873011f01943fe4027804e261c0d38808804f067c0d08854804b3dd40a780251b8a0bbc012808f01a20f7486185f11976159c5a1856103263aa2012c08f01a20e8c1ee8cbb1eea024c1778025159e389c1e48bdf004e3e8a012c0250809053e04780d1074632ec2bc81d51eea053c0498037056e03041038acf1c4e0c245a68028829f430c2f88f750662023c5a18cbb0aea07540a78d7b1d51053e05a814f1d51023e1d190c30be22d0c65d81d51eea3c3c04780bd017e00f409c8dcd065a15e41ee8ff5019e0ae4574818e9b9b3dd41968dc59f3e015a047c1d5218617c45a18cbb0aea023c7b1814f016635ea5efc3dd0ac63a422b3cacf0791063e2b3818e968713dc5ef45f18a0630d22cbc4f709fa25722b2c927047e24ca01ac5f10b2e00d20eac101074632ec2bc85651686035465d83a30aca15e45a1807f0a0630d461481d517d915967b1856495d70f745754d5d819a1b7c36e8e329a13024c70c43f9841a0fe22b2ccbb07463c9c0218093004600841ee8acf0aca0e0a202cacf1c4d0fee1fd84048acb159c2b2819699a738fc65bc4f9090d324e27b84fd14f12f7e27e87b4832703dc07c8192969b04440108b4c955f13dc27e8aae811f023c88048978a1e3c5a435c0650fdd21a64348e071b8212ac6e148699b8a373425b8dd290cf219c8398d5d1a11219e6528cd302c6324a432c50f21e23f9231bcbdf0c6e426242dc1d5196d21460e58fc4908733040e78d809067096429181fd1c3e15b23fcce170cc91f8e2bd9032890f20cc3fc884310d240744348865090e1f8c04388511f1621aa428c8691cc621442bc850309ee36cc0248e21112e44ea243c8651cc62144243886b0af232ea243c8651cc621441178cbb0af63d8c433885b072a121a419c8331cc63c7c42845d58a7a09342ea48339e1620cc3fc8e63101e2142419c8331e92210a785c8431e161fe44198f49877221a2785c8330fc6022c42181bb1e923c2c4354f49908620cc7318851051a452a2eac1bb0baa3d1a2d9c3910b65398e7a48e6310853d267a487f922b2033470d9155108545668ac8f490ff145668ad88671e424564421515b90d23c844198f7d10b60e5486e886b048e40da8acc83310d2144c8aa91591e463d8c42d5159a2b21952731c8690456398c43551598bce384c4195157879a0e4c8018e12a2ab20cc8a5c86510d241fe289907e9f3f099c7c24f7587460fc2181c3030c393d2603288689d930e447cf8df09cfb02747014bdb84662f6a718c2612295335673e8f46901f096c7c244878a7a3d24243845508a620cc42d8e31101d30666eb8cd702ce34d2600c3931d9209ba5f2cf750ae52f6e124855b1df9105e24584168c2b0a5430a4bd985f20d6a4c7cc451766075c6274897912e263c019802d10b5225e44b88dc82b711bc0ad4bc785820a825e1c1cd03a2300210bc21b18a6085c10e8c168437085c10d8c18977f29a418d8a70839307248aa8bd903aa071c5ed41c9977e072466a81d1197107260e481d719792efe5df8bc303962f1a5ecd15517b2073c5f2515583b2074c0e68d8aa0d341a400e8f8500ad0b5e16b84648623099c25280550621118e2168462a2a70e5c7965151874a399c006803905b9076e12d81daa29f01cc650514d97663b8c61c514b813a01540754e8f80ee3a3c07f4bb187562ec265fc2611f092f9e0d7806510292f765f181cd1b092f265f38bdd1792072465f4bdd83a6071c5ee4be799ae2f9c0e68d8ca0ab1d943a387c107721baa52dc4f720a9018e52d8062a28719947738d0aa273032c046824b01c5) (ReplayFast.packedGroup 6 0x5c02d810917fe0bf42388119009d04265918b7d058a04240bf8be8827f132460141098882049422d86191c9501ae084806b17f504662ee859880d72fb4140814900d606da084ce4f1c6a30b2034c34d02c6270c09f8069021204647278e5d186104664fe8bec821304244fa4035802e004421082c1178e016c01a410980d23974625406b89b2300a034c13f069a058c4e1806905760b0c15f806b0212040409d8141164d04265638ac917da2c8c5fc8281028e06dc02280431e4e02cc26580b90042008c07281991a120bbc069856903e609a2079c39f1dd101ae4fa806905860d340b18c27143e2ca2034c34d02c6270c08c806902022fb2034c119020204fc1a689c300d22fa42f7817d16fa05fc5ff8421054210fc255846f0bd6185c24984711806154c17e82850afe13745fc4069938601a431a8b2280d3262422089c3069a0464227813f14122df4210846f01aa2eb400d804702120a540798615054213a42f585b90b12392c086806900d62b4c0f181c294133c9c0c28f9d141126264e1813f0bdf004c5164119827e0d344e181190022004c516898902c604f42f7498982c626245934119869a058c4e18119088228ac08c84411436270c08c8441087e288208cc34d02c6270c5058a2b1416286c4e1811914162df4319c17d17d1046608c8a1508420d340b189c31c9618cc5134a2d81aa2eb2513c1190842116c2558a2714572fb46038131184d289e50d8a2197d205fc5ff4a1b827604bc6054a15884216ea505c635069a058c4e185ef131204f40a389f493132fb40a08c268bdf2c8c593813b165104fe1a6816302d2270c24189af185217bc09e813f025e2cac62c8c0d0c6b0b0c00891308bdf120c4e18101135d107e26e81b6869b270c5f58c15069a305c0b78e4f18210d3660a841f1836270c5f58101028204ec592834d1311107e4e18e3517d50d364e18beb1822395c611841f069a17bc31a8c15023204c40a18c05183e110416184b908b50d3600789c317d6395c611841f069a0b0c72e8c1e8167007c059803e941306048344a07823e110400d8d048297320c0a582d51dca0112502caf90a05270e0b3816d1822120c4cc89c313fb0a0411d49f597e2270e0b38c14935f2fac5fe816917e526664cc817121fd2666610816518b5262606a8bae889716e407841138226112a1b3c36722a5029e04580a6930f0e3485349798afe0fca493c08b1175199e12080cb0ccd156e124855a81df16d433985b10c0201347f340a5814a03ba480ce1b078e3f4245cc2050a4607fa450c249195a08ac77e486b855e0c6c18243038606342a41bc391062e20dc65380ad0c02187433783e507523eb241bc3910a1e0ecc1d390128e9701fc1cf89a08e930f7c78d85268a3713d4287905a86fb146c1be46f9812203940c08f848ccf01dc8374611810e199a2cec3cf07123642028c05113f90ebe4af85031b65017e65d80250afd01461d78a09045601445138971145501461d78a09045618444938051041e08ec6224051875e28243a4874b012203947c28f750746012c11e8315106e014475480bd005609bc02f859d0bc918461d78a09045609046c488b90c22289c0128f05145918461d78a091b1222e429d83cd0cb2288477284f10be7270c32d86651c923b9c74f836121bd0ebe41b85f5124e0ebc45c85f3047a184451686f90b6a19cc7ca8a2a8df313144fe46e181963ad2308c25d0be717d449383af1172021c37c8a2d0be6289c4df8611144117ce2f985f5124e0ebc45c80870726437c3108f0714563aac37045f394561be451683af0be626fc2bc892b051d1be62fa8927075e22e40438a2b1f1627f2370c1b112f1184675188b88beb1d2c3a483d784b621f21d7c3af2186289c1d78e75142a3b9427889fd106e0e3c19283eb0c3e3a9489e43af9442203c4938837145613d41c585f5144e3dd47b1832d142a286c157804d04d6009c6d38a2d07ae27f47f2824f0cda3ffc1d745f594420e1c86f861f1d4a0f3c7bd89fc8be7289c80e89fc8be303ec07b81f886ff2c841618ba4868f099c02a857307860f1c189837f01d90c261e784f50df10ade14f81870bb1071e0878d13093a44220c7cf4d07cd054e27c88a0818313dc7e540b1845608dc4dd40af8ac60f22012c027004a32ec2bc80b1046a2aea012c4f11dca00dc01380251eea0cb47cf859709e23b940578227201d02be2788ee519a6066c80782410196379c02684fd154100de2e88037019a02c47728597015d02c68618502815f00dc06780cd1eea0cdc2e88027004a32ec2bc85750746034406981b71e1e063c1a3830908a608d46e7403799763dd42ba8579004a009c2e88ff500f601fc28180370ac6158470f8f850b2e08ec17b81b70dae08d46cf8d8b02920adc6ea8dd90956373a01bc3a319763dd42ba8579004a3fd42e88337036e3e7c1ee900500fe140c36b823b1dc6165c17b82ef015e0f2401b8b0d163204ec0e38aee806f36bc06080371d521bb424286d0815f02c405781531a81174603280268acb02346da430986121bb400643478dc61b8400641e1868e07120eac0731b21009e7b18026831f11940a4814b0175009e1d18cbb0af2075401285751eea0cb40138a6d2186140c53c83cf0712063c03983510c1219844e18a38831f29b453f81d5031e02f405f814708ca))) (q (q (ReplayFast.packedGroup 6 0x1a3c01e86ff0f0e075436f804d00d61adc30c877f0c4618ec3c546238ba21e1a30cc04d00d61adc1a28299063e3d9c2b3824f049618843c587390bee2bac78c83a50ee501ae1cc806a8bf70e74680403d807a1a3a2b3c2971a162be43bd454b87224432087ce57155900f60ea810f0f0617e41ee803d0ace1adc3c382970532152c22784530ee60e8419b82da8a971e1c30b877b09ea0f3c29d8399064208bc2a586190cca19841d085fb0c563e943b946198732152c1ae865b0a160d942898e49015a3cfc7e78739013a1b7a30bc39b1a01159e01b878686bb152c7528f56807b043c3c1877f0bf2075414b803d091e0d743bd8af90d6e37fc30e8e490bde1b7c13385871a020dc42b8435d8f061e1c3bf83211a1618743108e490c560d7435b85ef0dbe099c2c38f1120be1ce21aec6d71f3e1ce436f804d227100f63c187870efe0754190835d0ef6342c30e86210c4602b42fb864308421dcc30b86b7007a32cc22785670981185e0ea87870f060c843bf835d1f561dea1aec7870efe0c8414b8af90d6e37fc1ae861d0c4202b42fb84211a020e743b945f983aa1e0c19087870f1614f42488fbb0ce23b9c2fc8e450efd17e63c181d50f0e1e2c248853d1f7619b42fb866f0c02190c2108ef90ee51086190839508a60abc210410f8f0e07542fc878b021e272c1ec8345000e3574679410f8f0e1e2c287877f072216043c5840f0826043c57e86b70a8624dc76086de821f103c0ae8067063e0a5c20080070ee6043c1e5877b15f206cc35b8041020e00bc5a28b5f02be2d52087c53d202630fc11e824d0c3a1ce475f81b3021e3d2c2aa4615852e0a6430a45f98bf20fbc3bf461587420cf488943ef8aea07540038cbb0d6e0fbc3b98041063600bc19d8b708c0f25641f945f983aa0c7c1e685f915fa1dcc64387868bf30f3435b81d5063e1e1c7578f868beb3c7c2fa421b98a6086c61e4599809a14f419085988bdf032c40e447188e227e40e786468bbb0d1467945bd9f8a216c42140798196078c487807888a311447a345b184b63e0a2ccc5b50ce616c43008491049e450418241ab835609b22c4c40f0826150c76045698486124a294c65704dd146e04586fb1e8d124e29e84910ab101e63e287b900f21d4a240c29705360bea0eac7a509261ea40ea877709021b943ae8eeb06621d0a240c4810d7a07543bb8d890eb9124e0ea877709021af429a84930f3a0e361c68235214d124e14b8493212e2ab2249c4810d7a1e943cf8393079a437c30f8ea51d2e1d72240c1d50eee124c3d487a509021b94274c2491ee1120624984810f3e132e1d180910e91125e78b84f50c963a947424493890200943cf44818f4a0a5c57c879d03aa1ddc27a80650dca3e1411e84810b661ea2240c1d50eee01943728eeb0eba1d0c115853b0a26197a237c5350cb10d561cf835483ab1d740ea879d0826100428087a5052e2ab480e879e83ab002c20981c50eba1e94200834b09f2446c0ea87430376360c0248703020632f407e872083ab1e941c5800b082607143ae83cf0a7608bc23781d50696446c3d284f90802041c238c9f917c20734663446f8eba08bc29d87a50716081485386bc88b726644d7444b87be027479f4441879a450c7bd443f8742249a21dc38908a614a2210cff90c350c0e18e849106050fb628c851313e50d3678e9152868306bc12381f31e250c4615783190922230c7dd42ef805e114c1938f230ca2194c26b85a706cd0b3603988ea857b022c2898e65057a38ea150c3410e350a560458e0e83ff08147fe41f7874615ec1f941f5810e38020ccc321033107ce75f80ad09220c846f441839ec6060a0ccc24901c1060e4ea871d0e3e060c65d80251eea275c18a819900ce3b542bd891113a60cb4861881f139a273c077804d0c0e01cc65089a3227226c20ccc183074606647c689d2833309ac0c184a900bd038624880ef009a03820c1cf630306274c86e8f6313ae060c4e988a30332019c4ea839906763e347268373139e146c032823d1c0624420c1cf63030624440cc806700ca27520c1c19900ce3d8c40f81af114607cc4ea839903ea27341908183091e26c448089a304ce022c289823f18c609cc63485f907da178c27a88bb139d07d60f9832d0621060e7b1819900ce207c0d781f31362099c0c1823f1dd6268a0c1cc2b030631920f9c19900ce3d8c40f89d713aa06bc69b89b0830706140c180e883cf019443d41999ec6228c4ea819912220a3478f89d71346408c4d8419993aa021c0cc857913ae3e2c4d8419993aa257c0f389ce82fb013418d82af010e3ecc8a9413f9232246c2298910827730e479c8c448233125c240411789fa01dc80f80fe822709640ff410d84be402c76f83c71fc504260fa81f7022501ae01680cb1c3901a611f8ed6808f257c024401b808e006c4fa4047803601a471a8c48803701a41a6816302d2270c241801b135e3154614813b0209006e00d8107020210ec714401b80d62fb45fb801b05ea2fe200dcac9158e011c59181470166006c5f480211c5e010c05c82cd009f0e0c0fb81168037051c1408a0916fa06dc25b801b0882013c08685bd0bba262c09f8bfe809f051c14081e30419011e25b8419058a011c5be804f02fa2fa4084818517fd042621f845b089618c2027c1250c65011e015804b008e) (ReplayFast.packedGroup 6 0x2e1a042c00103ee0a5c57c803d019603640ea8007049e015c0428ad1009a093c0fb829715f2104c20087ab0e5213fc27a823117422eac13c8b9a810b1a4c3268486807b00f404280010da608c44b887e30dd500f60428001007a06d406683df068a33cc78f8ef704be15dc1b9828f1a0224aa104cd311a2a05ac64d41f19a56343c0b58c94832b24c41f9408580020d1404283d903e20a340ca41f18002021430b81d5081e104c20484010dde1b9c27f84f51ec61b8c84984531bee15e425386f7092237d2042c1d5010a1bac37781a9863a152a042c0011e3e00f40428d0103520124209840109fe002c0e18107225e11c20d4c4010812118400081a903e23bdc14b8007007e082419f848083e3103c200848c8353000478f81a9042215f462841a98352021468041a9800215f4024825b145102164988000807b203c000c2dd010a000401e81d503520a540f880d9009a40a42da86731be23d8c1828afb0f8907c60008f6303520b740f8429585ba0cf400041a98352021401e81d5052a0b24763868685930b241dc80508593032c120822b14950a5616e8001052a3d8c3a3429585ba06a40428001007a144c11f82c90dde1ef406683a106021b141cc808b1d76172c14a42c9807a000404282dd067a08fc28982e90bc618ac7b182c91e2e0e141f7433d9ec61a4a174c1af04e508a618f831d0d2d06a601e808512e606a20f8cf1b0dd506a6042803d0352000411481f11eee1f120f8c001035208a417481f1073a1eac01e86c1218e14cc1c64305800207c41ce87ab007a1b0404283990cce1baa0f8c03d0d2602140ea80071eee1f141ee852308963cfc3758057048201345bf81f1170506a61748085000200f41a28299074a3df457e8aeb0e0e1a4c3e281a91a6d0ba60428001007a0b7417483a51efa2bf43a387070d2606a418085650dd50c061ef80911f0a099c29342e984521d1c36083990593144c14b8e130bc618ac7af8f1709e20b243d542dd810a25cc01e42c9873a3ba2150c4f506b908a614b8299000e0e8430a833d05b9021604287c103aa08a4149c31f0d3d08a604287c1000217ec04dc4410f6902167b18001807a0004042858703aa026c3c987c90f7a0c5c29d83cd18123d6c30f409b83aa026c3e08795063a30241e681c78c3e3a94872872c813714ec115909309ee425c6fb8e89144902161ec8345010a026c0cac0cd19e5026e0428001007a075404d86ef0f921f346f886711d0e0d3c34b409b810a00f40ea809b0f2a1f4437982af063215a4248866f0c020c14026869e8137021401e81d501361b8c37b8df1092219b433785f70c02190c210867c813700f4207800108120214253909303aa026c0ea800700ae114c63b8b850922064e02686a281371e6c6f8866f0ce2180474384c50d723dd434883151fe1021601e8085004a1ae43ca83990c2e1e3c6c484f51d0a1b8c3308eeb0c563d7c3a04085800200f40ea82af004a424c1e980070082021478d861704ce380c041809b0cf21b3436286bf0d5e08ac0d78af709ea08fc769409b81361a7c34b84870d0e114c150409b805e2cc4596823f00a2114c3a74085804a001c020909303aa104c20080570c2e13fc0428d890de619f437786e7005e114c27a8b76810b104c20084ff212619e436686a70d8a1afc0268af709ea2e9a000c03d03aa001c0008085013602bc02b80250aea104c200861709fe064c33c86cd0d7e1a9c27a804d1755064e20984010c2e13fc6718007004a010414b81930d3e1bcc18d802f010e013419d837f1fbd064e0038025008215d46c4867d0dce00bc27a8b7a815f15d4303409b8826103c2a18ec10c2e0cec7ba819301361b3403286a6813708a404d869f0fa21bcc0d188a0813739fc37b86e704860c22042c001007a0214371833b1eea362435c40858f2a3c6c3a0823f010a15d41338c68810b3ddc3cd4001807a00043c889730f2900060ea803d00020c5c1c7808507d6026c31086290e5a1a0c2fb85e71c263c6438683570147098c29181b3038d026e114840f02ba075418b838f07d6187c752861d015a006c04d80a30096329c1d983a70a99028e24e83dd05360d14057848118b6137405140af893a0f7414d834509a2134c62b80a3832a034c057409b803631d417b8c7c810b1604042822921a9022669a8d6302c6375a042c72d1d161cc2009c04b106d00063e081d5007a1a4c00080130bbe178c75f862b0bee37c478c87c50e0e1b5c3a385131a463c5c3d540138d2602143758241002502162b38243002500063e0867505261b0401780850bbe178c0008ebf0bee3c1c0258df11e3238ec3e28707215a1d1a042cf450e51004e04d8728800300bc18d8395055e177c2f180ad0c5617dc78383010592454c05182e9011202147e48425002600022b3cf9f0f890fbe68087aa85bb00fc16e403d8c321a3c01e878703aa0fbc3bf831f0b6e1e2c2fc86230ace187475f8faf047a3e12311c68f063e1bfc00386b7007e00b472286210bee3c643b98339165d16de3c383ef0efe0e440ea868f063e18641ef803d0dfe0a641e683e50c4218ac2fb8f190ee6188c35b89c50b6e020c1b487390a46364c78b877a8c473e7c30c43ef8f0e188c01b8623007a1bfc34786b7005a1e1c003803f0c32102420083ef1dd61e0c230821308aa2d8a311c5890c33)) (q (ReplayFast.packedGroup 6 0xb7c313867f0e020c94382459b81f603d40e4456796da335c0958dd0831f0e4c0c7411b8ace046c08e85b683e307c42da81650b3516d62da8cce8ba3361466481cf1b6516f60b28d0c8b6f2d5c0b28b4e8b6b07c40b08caa8b3734ac0af8d588b3316642cd816502d630422cdcbed02c22faa2cccbf3182e057c614429ba05a0a6c8518d628537412c0b08cb485330a6414d830b0001162643385890b3205840b78c988b3332bc0b48c8c8b13219c8398171172915a62b48cc11a42057c6a645698ad2341c0b58c908ad305940b08ca28acf159c677815f19e1159e0b5816519d9151e8368dfc8a5314a45de412386ae30dc60785470246395463d4547a1fa30da24dc5470935157e00d8c4c8937126c65141a181fa0684651454d803615542a68c328aab006c610454d82be2ff2099c1330201152e72b8ee88a8f2d1c6488163198914a624a81631789149e5ee8cc88a33422c1e444d183b22f440af8bcc899736cc5f181d9199113161fe815c8443032c1108ff2897f0704206815c8947059c5e9449b9606341a24acbcf179605b45dd429384b20a4a230cc0b1896047c5f8421b805e240a031c32900c637fa10cc95f1976020209dc13b0432086c31681d28433086409dcc45187204ec0e58439189d0ec631f84be83a731145f881d31765086e6228fd5189d086610c8439131d086684883ff0205085e10d82170762086460944518652361a225c57f07e9110e1e785350a1e13d47ae8f16885b45345f881cf189d10965f48bf503ca2fba210c0cb048214a2205c283186d0fbe2b984c90ad90fa629f8541094622121d9c63721220a8a1d8c21718750df66dc837d1b190dfe07b80f903210df610e8d34862f0c5c5a4433f84b20cfc882435d8406272204cc20301310d6606590f2869f38ac2a34347a1ea13841a2c42d08563ba219fc20505260cf60bf828e862f33e40958c8483c30d240f0430589fa313a180c1bb1b010b8627e89c685bb0d141a490e285930b24576816915bd0b260b8816515fd0af6221897b210e1252152c34307910a8e15188431f890a8e42885bc852b0b0c151428985120ec208cc54102310a4e04a88b8839b109c0e6415b82c6056a04fc263013d0a2624d800084e732240004271872a3e92114c3991e5508461e78f7a83ab092455f41cd802a0a920d4c5551e6621aa086c2050511015e06583cd045609c201bc1af0b3609cc1d585e51dce405a009c4a5068d002e13384a500aa0df41a3855f17c90006000800b006e004c02b876f0a1e04342bd876507223fbc86f410d80ae103c000876f006e002c0ea84090ece15f425384910c2e104c200876109fe13d463f4057800207540058037002615e42bb80570d661d940d4800103aa002c01b80130af215dc02b86b30eca1d9c680839d1d361d6a02bc7650ece0c741c883cd07ca188431582951f121cd2009c0010eae004c032800a806f004c06c800103aa001c02b868b009a2e22009c00b006e0004359839900261d9408680cd1d8214cc0e68e1b0c2e1cd43b08513207a0f3c27a8f1700e6406c32541cd8b1204320e3c4f5110d00de0868013001600043b28037099502462ff866d0621004e086800b072200040ea8297053202443598013038e00ac1e683e70c42073427882110ec20e741708359089e4142108c0010d66102c00541cd80160e4400083cd07ce188431583df05323d7c70587350a1602746c981a8838f0f341c88297031e01cc73b81a988161d82009c6b30eb60c5c60486211e0e18ac30e839107a60a5c0d48735013a3bac70180e50ede08f400941a99c76399415e82c315ad0246000810d00160e440ea82970122033457c8f8501ca1d8411e804b079606a43ad8c3f106e18843b7862b1c3642d439a41a9821a0e9478d830082ab18843158896821b000436d40e186420382077c057032d037e19080ee8137006c6194079892214642aa403d88ae186a013cc39039a2fc2005c76b000300f400081d500161f041e6802701361bcc78f874f0d3e01e418f84510fa1026e013803d00161f0400081d501960f3404d86cd1d9e3ad43e8824b0219026e14b8af90526026a013c1d5007a002c3e087c9063a0f340e383e8801700f4000826b03aa103c209834507b2002c0fb80270f921f442a18cf31d82031434f86f3009a166412780de821b396c3a7408389ea1eaa03cc577021900f600080830fc601e480e86c1007a0004041864f0f8a0b242bb80d903aa001c02b8693009a09745d140838106055480e87bc82ab07540d48083007a01e4360800103aa084422784550e0e1a4c02681550e8e13dc8444155819605541cc8e1c8423020c01e80790d82075410885ef0d2508462d7862b2011064e83f8050810b13d43d8408380f2002e00086170826002c20081c5223644bc5a18c41176e2f0c6278049020501e6042803d01b200040ea800700ae01e4102829715f2104c20084ff1686313a03cc229052e2be488d807907b20e8c2938b4301062e1c7c5819280f308a414b8af90422092c03c421184221a1a114c29715f2174414a80d9223641545a1822905ba01345c342dd8882121a14ac4130016081412c81c503f9021601e80010016021414a83050d4615dc16e430587721a1a16ec20510650b261258e5b0e8d0a56003803d01b2015c0ea8211809a0a5c57c911b1686) (ReplayFast.packedGroup 6 0x17d42ee84af085a36b2257cab914be409447b414d8dee09e414282830af20684257810f029a180c39c89f110ea067c4cd473989ee313c8388fa102ba126c4dc908f1231180e37b8279050a0a0c2bc81a10b6f101c62344af8dee09e414282830af206842818aaf189d112622188ec880f2ae452f824f12c50686301861703423c7c203842da13a21f2203c10f217201cc21641a18c0605340878305044a1ce420381a109ee313c8388fa102ba126c2248828834322bc0d0889a880f0c14301810f029a1ce4112850f0e8e0e6427b822907a6221c3259071080e39c42478ea51f42354425785b687a70e6428784f70452354c44383d30c951d1e1828603021e053439c8dad20e23e840ae849b030621ec866889e8e7308943a48739089221da0a6c10f1c9a05343a347398e9e112439c88151986209a3a7c91b0342241a39cc4490e711d263908c468e8f03547064603860a180a3a1c8af11ca12142298daf214236a2390c7211115180e11285031b5a140c6278cd309fa11244774305817601fc28183a303fe3e146d6830512ba288c559890f14a913ae19084eb0c923f2429584ab0c051c6e75286da8893451c38d8b2887a73a9425742d3864e114c01785911e45055e1e98f52829b055c0a682d30892391a3a0c7e9034e22b239cc24f10911c6e0d3871a8e6b34cc490472191f6093c465471f924e178c70940dd890a069450080dd07563c0238ec90d00ca26ea38dc02f030518ce31987e883cf079c456470d80ca2a62383c06511ed003e124800e8c8309ac320455189220c842a846418aa615fa30dce950421003e00783ab0c35130e32084c28e07090c76e436788a600bc19383668e0308f437246ff8bc2121a37dc04d149d1bde2bd823a8de7121c425853b130d1bbe5948f21041d1bae19d8f748bc30e2c27a83cf0bc11b9e27487d28dcb143c7ca866d0c5608a2371c50f04511b7e76d8e028db70f3c84f46cb9f1e0fc2362c8590fea1f7435fc64f10791af622189468c8f191c4c942e590160b9440643478ade1af214ac371068d004600882948d7b37045b382c31b750206004808082573aa433440b3816632945ab812b1ab51ae60178b2a8d6f007c70c46af82f214560ba85148adf15bc6de82c516c915be15f82c116d104960928dca884f2cf45b5816716a10c5e2138dc2823f047c18b441d883a33ea092ccd102ce34b208fc56f023e049459e45bb971a059c5c9456f99a22da408e8cf88a2b422c2b742bd823a0af2213cd2b02ce333a20ecc8502ce33ba16cc2c308390b4628a80e482532fcc5c08c59083a3032076c51501d9049e284836f07ed042e7b9803e8087021c79640218042010a059c0b3167a04b466840b38252049c5b4401997e605b462d4015884e005408e8019058216ec085404f857e1072021c0b300860b4416c804e8d4f10d45a546a39eda4324411400f801e39e477d911e8d2f1f7446780311125086e10d8883006221e210dc02d04351a46045834d04dd1a3e3fb87ff08a61ff2294ce410791111627e8dda806700cc294868f04862424400802d08891a3e497841b0fe514a63388880806714a44bf9015049200cc22245298ce2236412788be89470ffc736447d88fa150a150c50f0a6a0a8224ac529092a057c25146878a6a0e244dd89b90a1e114c150467d8036316a2ffd0f50bfd19e629a8986833f03f40cf8bec8ceb38d472b80f28ce7113c1ae462d873e18b477746718ce22024019884c8ce300bc0168980880b0bbc1b490a886230a1c63042a98a6a14ec53141a9880a0aa202cc453072a0c9c28781a901220abc18885f700b20b2a333c25b03b6015445e465784fa09fc6a644e189c2014231fc04d1549176e0af8e3d17e514de31f883484a714e429b82530a2214ac2a485db0832162a326c3270a6118fe19888448b270abc430431986320c46229831083573cec2c981aa89830c9c7d343118922130431f80ad1d7e0c42323c02f0062226a20dc02f0062224202bc24100ad102e140840a852b106c14a4187830e410a0fec25903f909c61938270883b107450342b781f20ada0a9c07702a518ce03287d28c6309ac85e42e39cce0b8a316c4ed1169128618d8b2e888b2334120888c857b0bf415e4345868a1112087ce35021d0fa61f484a08c473bc47aa4037848a00da30dc0871d01186629a897704de0da41af8f248c2b0e5c2ad4607847e156a2ffc477091917e622b899c8763127c28441f3864212440f983b08a130cb428445e19ec20d422d2c5751e2903ae13380130bb20004365401384ce004c02a838101d515c62c385708b1b3a9c86f41cd863207322adc5a520c9145e19380910bee0e64017897489f70d947ee41fd840a07f2279c02f1c3906a624881a8891332b430e912106c20d7c75b446b84860cf611585fa802f005c80b4113812a0814291811304b215dc19e905e882f090c2fd41d78912105a064c1d71bf9031e123839304de031c75840ab87263af42fc808b0cda19c47838ee7015601741f540c78752400a00bc1af207d003e04382490a6a447c27984fb0bbe17842f189771d0239242ad8ea51e0e0d7c28b80c7019244ac89680ab1e6211ac00b800f0b1917ee1c98ecb21bd17e67a88ebc8b6f12ac6a74493849e124a0e6c397006600f2052c0a5039916d620884031cbd054607a80f702a2))))) (q (q (q (ReplayFast.packedGroup 6 0x279c3b989e113ca143c0c18535090e1f8c4f1805913b20cb47ba82ef114d0a363b989e10c0e019c1468579004a060c48a83f5114e121c196817d13b1181e3b989e101be009445389b504561ddc48a80cd0306035c775839700e6181c4d347778ee627844da80251b12229a3b9c9e5203a26d2259c19b096612d20b7c08902c205bc6a1476f98321dbc6748169193d1dbe0b281711a851d9603f85ce895b0c8418d8a6a86230c446b68d75095a35da188c311096e12c46bc4311862235ba25acb75096a12ec6f744b3896612f46f5460382d22e2a2aac2550c05026e04d81610aa9073e0e78bf080330a1c00c85978b2e05ac0b88c328b2f2fb40b78bfc8817080c841413989fa165a096c28308162cd40968c7a8033006409c435d9f320d722a5ce350a951d860d38de28ebb093c3a0443981ea42742384105845e0c02079c105087203ca3abc25905151d4e07f895a8e9f2aac81c8a5881833c1c31580c08c4f189c75c474984be3e123a3c4b71ab51d0e01d904c8e833e5c883428b81be0a2a39cc50f09ea1c868788f9480c3012c030457b8af6257a313c07f0e41042608486268e6b40e4243470f88aa06b427b822f0e1d1c867768e3280eb3b8c03a81be8e2b42742cd4445845e1112389c24d20420d8481b470f9ac242046ad46f791ea01420e3c38b038d1bce73986e28387070c15144a788a61c54310447388e6129a32bc329035a195a343c5130875195e01884570cae323c1654679835a195a321c6431b4100f6018803c8cc70c7c539465787c60c8c22b8b3a8273102c09c4311895635c209cc3111851008609c80208157091c0554295836a0a52321c2790cad180e1038f3c82a30c540a8409984aa026214fc0df185101a6113806880ab0154000829e8bff11f41e445f9893e199a2c5c7130e1e162a2dbc4f50aa1165e1c3858c8b1f13c42a84221849608822c6c3cd0b1915461e687f90b9113ee1328f84895f08fc1374451879a294418e8d8687d30f342288a5086ff006c63e4295893a09741bf8577093a09747f5829507d10a2612e8289093a0dfa203d0ed14a10ebe25290a4829b053424342a1848e01420cac50319a6320206fc0df1976037c710823b0fc60fd44af832d0a06101c66981950fd21f7c3f384fb0fad065606f895f19a6121c1128195079e0a844398849104e03fc29d84ae8543257c66984870542261c1d785331f6e24aa27dc453090a37dc8508dfa8543121c27d82a10de5065606f819489f719e443a44af890a4042249c02f1d1d101e11d87e301be257c20380df12be140c64082e1034e102c628446d9b121ffa224c64f146107ee27a83cf1e2e07ec2e44345805e0e5c1a241a1923e0682203caaf20f50f4e043802f1d650d1619390c105de114c27d85e285530f6415341f3803e01020c5cd8914c5037e06f823a803f007c0118e36803b00740038040803b0104002801d05a105361cd871e81bf062c06f85790af6418c141828504f2053411282a903e60d14558898711f107ce1ec81f2868b0d142fa84430892409452943458886294c83e895a855315ec2bc84af1e3e16da0c5c0df0af215ec13c82251f0a430c0c59063157229844b28ab107720e2c028914f21d5062e86185030af6037c55782791f0a08940c5844314a6256c1278c668317430c281857b01be2abc13c8f850af2101c63340df868a15ec1418285029a0f640f983450316037c2bd857905060a140a6802b044a0aa427b850307a61bcc0d38d5287a73d8c28184f70e850aa60c18829064e0aa21a2d0c31eea0c5413c8f850316037c2bc814d0056089427b82a9090a15247b186630c860d142438a9308a6443a1a2c6650c1a19847d3844d148e253c039846d19422862154c183137a279c7d3853b0cc21b6a0c5c0df0af615e4141828504f205341ec82250552062c47d8987156607ce1cd810f1ec60d120c5cf751f0a0c544b390c310ee27cc0d38a631566140c27e91331aca198c1258643145e3d8c8878f3d0bf22a7206fc57b05060a1413c814d044a07cc06f84431ec60f64249818b0a06108c243855107a623122a8c5030aa2069c2ff85971aa515460c182e1122a10b6229886481bf09e414282830af607cc0a682250af615e41ec8f63092610b406f818b8736043c1a240df91de295406f90250316288a249ce03003e0102216c34b0cf210b20f9c22503e63e141d185351ec627ec86182a10a06121c24981a709ee30d2249c18300b227620f9c2251eea0c547c283a313f6124c8618a55090e2a844f2895d034e121412781f289270e8c4fd8f63079e180c2428493225a212449a8a4f0cb601347f64493a1ca196c3318ebf0c86124c2a887fe89273d1c12784931f2628742858f3d0b1d180e1e7834b0a6a060c301914f0b390d161a1804500823f6400f834485430f3c29a838b0db60a8432d84531d7e3f1c4a28fe5147915462a889548a370f5428d4603923627940c18687121e26aa06fc679090e295455080df12b912be25780508bff143c27b8fe50cd619b4752862b17723c8c0c145dd8a6a01620c5c9fb1c120dbc1b883730316388a216c50311ee23bc390874109fa35920a9c3cf02a505360a6823a860b2f0c62081d917dd037e06f85ee8343068457a8a0c83ab0d0c2ff41a183aa1cd20a6c6f707b209e414282830af20c140d0814d019a) (q (ReplayFast.packedGroup 6 0x14d47ca8f650db5045e1028897135504260708021104e1d7440d40e1901e030e010890d20ea246a058c021015b01cc0ee409193de024448c85f5004241fc4dc409180420f2c7e04021804202b408480e100e6418401080c300ce02c404887e313e1024601080ad02120384039844d1c5a192c30584d709ea079c04880c300ce060c05883270d0e09c421d89ad115e0d941d190f903fd03860108091030602c406f80d7019e033407087310e5e24740068117115e05f41bd89de822f02c407080c300ce008405680df01ae033448e87e313e204240c183a3194227ec4d689df07da02340ab40e18042030c03380df01ae0334056810903ce060c15d80e1121a045c0fb8ca1027e242c1268738822f008406f80d7019a038436986d1019e02b4048818310f6045c48c851712260dec00641178042030c3f1806681c300840618067022e095c3f180e084af02b4287802102a6042208bc021015a030c033810919422af482740e1804202b408484f503ce060c455842d113d02b601080c300ce02c44f981171236095c45680ad194226ac48789ba815b0084061806704ae22b40fb89ef0746045c48d80e100b20f3c05889f303ce02440c1807305c20d4430280ad13f62774026849110d5095e01081171236038402c809107a6060a08bc0e100b2008406180670e5a1cac0668ed504ae22b44d581171375038601080c300ce02c44f990c3115a038448d80cd04ae26ac81289ba81c30b4c04880210186019c2bd89ef1c9a02c44f980e105fd0b4e05889f30e5a1cac11e887d1236093c4dd41e78042060c1c48395072e016486188ac812300840618067030602c43f18829104e20942878535021210ec324862b1d7e02447dd90ab1041030e0f38827018600840f382d30dd622b2169c367076a0b4c043834d223d0ed60c18020818700840c1836703ce09ac010805f115a27bc05882d308960c5406182ff865a2772061c2490a6a12441578559018619bc1da860105fd0d9e11a836703ce246c01082d303ce1082233c5d900aa03a2210c1830576007478d80df115a1ae440c902510350d9e010818305a614d40f380df218601641c482351236175c2e742d383ce02c44f941e78162079c4de81e705a6008408480b101be362484d891d0cca0334306880301ad079e0f3802085a7008408483cf0716197413580b1004222bc15cc3a31f1a017a0f3c109079e0e2c32e41239c9244aa058c0210246019c169857501620ae401281e706ce246c6c4871c86cf060c08484f500ca114c29586510ca6135c2d383670fdd107e11a855a8163009406f80cd1dd6060c06b8073083e26ec4d580b1047e1854456441f8212113483b8609133e1016330909a85df40e448642d38042048c03380df12be0b8428182351bb5048e01089bf0af20b4a010c8230246008403389b7047e10144d441238042019c4db8227024622a420289a904de029c4f5412385de3e7c091440585de3bac09143c3830230a2177c02100ce26dc48b8227080a26a44db802100ce090406582ef0246098c36b86a31bce012c02689db075e12942ae83c304760c3c20f8d54880b26dc0108ec700cd0d7629e82271d61048e4f6802100ce26dc7bb89ea804326dc3938729004226a44f5812313da0ee448b812d84be21f2091c02113520d744549025136d00861ae88a91e3e245c4db89eb0c9e27b41ee903909ee01641a18421080a3d646288c812002231c101828108560d5c0918021025910164db8f1f122e193c4f68255010e15dc14189e90e3210141ab89d121ee3a62210c9eb06ba22a44db8f1f122e193c4f6822f18c231142bb8203050e27a4387835686bb26dc1ae89170e963c7c3a48059135227b41d4c61b1e8d0d764db89eb077214ec11789a9040a25b404a805907160844875865b0cc201cc75f80bb017e3f9401583a513da274419f84c10aee27a21a2c4f5205d0bbe4548d89136d0b4e28182e11901087e1e6822b0841043e1d583a9043d042602c810f1c9a257c08480df07b20d0c3408683019a1d9406b87d71d2201b411e85630dca20a2087c10f00b10b3685f8fc30cda13c478382cd2171043e084839b0306257c72683151f1a27ec41287ef1042019403385310af202444144109a186060c08789bf021e042403382d310f63bac44f833111390b4e033839b05a6114c1938345035e1014326854509850b4e1cd8067005e043c15d810905a6169448c42d381be0d72087c2bb0212037c08782d3005e0bbc4f8891d0af6019c1aec01d046a2caa177c109021e0bbc48c857b00ce3ddc48642ef821e0b4c1cd82ef12f217d438989b885df15ec01782bb003a1bba169cfe91155043e084839b0952043c43d897903eb1aac35483d6821f0e6c4fd80010952257c2bf8109051a01cc08785170e5e0f5c48e410f93be143c16941098736019403389bf0306042486189fb021e114c0fa802f02fa3a744d241f5915e1774452410f80ca019c86181090af626fc1cd88ab13e207d4028410980ca019c0c182bb021e39342bd839b07e60f641a1896d13f60bbc1ab804508ce2ed40188b63050e0422177c06500ce0e6c0c182bb021e39342bd82f506ba3ba2146ce4d05ea383202cc28d13ce0164177891504923dc44f242ef93ca1dcc4f080df019a035c392872300da08f40c1828d2196279a02cc067051a) (ReplayFast.packedGroup 6 0x100427f8001081e1024055848d09020cac6a3410d8042121405587bc810b103c20080ab091a00840008481062a0cac04284850f921ec43b38d0b0a7608c438d861e810b0f3408687c90f621d9c0428d0b0a760d3a086c1130f6a1a7c086876a82270f341c883e50c3e3a94528875b0ec21a2a033c33500cd043e24a89ff03a2292204dc09b0cf904361c383e8811305bc0448d1902d235f2070c5070391030e61c8c450396313a055c001065e019e24f829880c3006c62d8c170bb630a2021c2ed08ee0bea018c3dd21190086021806100ce0084102896d0a060b84627402180c2019c02180310042030c80e80ab0e9227ca055c021203a044c48d406184d608ec030404380c2010c11d4059872208fc25781bb0bbe17942e98ee7021e0f9a021c02101c200c40108043018640744f9872b0e5a044c096891a80870184010839321be187c310862b1d4a1874724822500623c7c02189bd1376243412c822909ee021c288850d0b1a152429583b70a6614e420c80db1eb215742c5828308f616fc8a3815b1829010e78f80210726437c30f8e2d01fe01643108f07203a403448d84f106a62754021882680f30e4c86f86290bce09bc310862b0c3e3a941e6822909ee3d3c888825280c3018403c8059022e1d943f780ab00ce01e402c81171dca13c40308021012e206a055c07900b2045c03f896d00ea043204bc3cd0be501e6010838700c213f4806881a80c3018401880210156033404b8067079a04fc45780791d72187c02c8ea509fa3b644de413f81563e7c08b4097815601840188021012e22bc3a58059227e26f204bc0ab1e3e01843a48ef704be0e0404b80e9030e227c0df8216815b08fc17440ab804202b4055890c815b008405680c3203a044e2a789aa81870084061899e821b19d430740ad822e02b4010810d13761c74033813512da01cc7868058821b008408980ad0a461b5c1318357035a015c033813503fa0a4c7d4810c822702b409f811300ce087c010413f804240744f7411780c20084070c8ad203a227a056c03100c222bc39787310042045c02c80e113ae02b4776812a81c300c403088af00f2008408b80590c4218ac19289f315ba434427c910300e626b407083571cae081c4c741178062018445780211dca39d427889d7071e40344de40e180420c940188061115e01e431085f70c56401c74681d3135a081c1ab407980620084702913700b239d44eb406181c2206c03c806700c2038478f890d027e26ea070c02101c2407441340e180c201e403380e100420e4c86f86210bee18747248117010e17bc065813f01b6012c72d8021079a27744f789c122160bac1ab865713a904fe04380210726018403c806701c2437c3108f0704b23aac2058356822f008478f80aa81c300c44de8031004240744f9407981c201e419e802082133cdc86f40e190360424043807900420e4c1e885a1022e018203cc06101c2090440d80790c4218a478385e7022f00c44de80210726021c7978357014626e411a90c081c308f40308e7d01c204260308031137a3bac4864079a2520082030c06100ce01e40109157018744444dd4079933e00841c990df0c3e3a9488389aa80c301840109111004240744cf406180f2018448d872b0e5a04b203cc9ab00420d644dd406193e600c6030803100b2030c03f810900f222b2084c02107223fea061c0610062016401083cd0a6a3b3c0618ee50cea18b4278860f044a3a244dd40c380c200841e68ecf113e17144dd406180c2030a070c0210157407448d4079804201cc78440618156019c03c803100b2042403080e0821301e40108cbf1c621f5c452831f115a143c52d40e1913a0d7444f40ab80f200c402c874b03e901e60558f1f00f202c606681db00020f5a055c067015600841c983cd0cb902ae4dd806707be090c29e803100b20084413872b0e5a02ac1138c01135625dc192850b054e2752048c4f70cbd01e638890250e15018611d8764807b0e1c1e5865c806300c4033846f004100c601e803100420e1c1e583e70c4218ac44b89d4807b00f40308205012a0e9405880be80c300847b580e0807b00f4010806100f226e440d8ec3121a02442fc89b28123008418f802107960e1c1f28155137501e61d48061933e206401083cb1d9e242c06681db134a0c7c220403d804200f44cf88190912242c066825b00c100f61d4881b0a6a0ea4010838707960ca476183e5121a18740668ebf03b601e44d9403180420f2c04883e30c3e3a940188225022d00c601e8357006200841e5809107c6187475f8387069604247a3908504b623c44864109804220644cf84891216096c842403d806200841e5809107c618842fb8323070e042440c899f0cf200f4244848f134a199c485410980420f2c1f186210c56187475f83871e763d1c4dd406181d2076c0258303134900c678f8091027e00c41ab8555021100c63f7802107960f8c314859f0c4217dc1918387035a115c01e86790062244c24782cb055a0bac0308312827f024401083cb1d9e00841e583e30c52167c3108f070646206c09f8357035a25a209fc021070e1554021889e822f13f488b40918122143c312802082130bbc43d40918122038601083cb0b8e22b2048c09101c200841e581091d9e18bc1928e7b0c3a187c3108ebf1d4a18ac08b81b51376))) (q (ReplayFast.packedGroup 6 0x66600081d68323000415b418f800245420c3c00121f501b6000806c830700046c7416f80022cfa0adc0010cd1055e0008ea882ab000476a41518002147209fc0011de504b60008e32801b00040064117963609f45874113800200146c785028123143c29a82390121043e11c8442821b100c874410b821633840b28d3e821705c40b48c9681fb070423840f79766313c0ec8bf0804f009c5d940aba232451442940859cde38f404280ab1f420354613802117e2057c2688d24815711d41fe8e3d05e60214251802101aa1404566808108e1021604281b10c710216251808520620a142e890910995021617c84a31cd203541ad408183c214a2034cc0302ca309201fc1b1020100b623f80d30a31006e00d8c6e800b00140168785005a001403486b5007e03d407d909d079a13dc0408fb080d300b4002803f09ee427407a80fb1dca1de4040863c800b03dc06a800480130f341c8865c800b03dc112803f0012001407e8069015608f4085913512de021408686d51f0a1ab2086c6c9197e1bc2042c535079a08941c983e70b1a187c31484f11d4a179c89682750906066c042802082171bd47c286cf0726042c27b87ce821715443b640ab80d200fc1e680f7044a02ac085835f21ae0e1c3db8069082a22d4367410b879a08945eb40ab87262f5a034c0fd007e03dc112841500d2042c29d901d0cb21bc4055810d116a1eca086c26f0212177c1b0835f0726172c70886ac821700fc07e806901ee089420a8ecd04de1d7c2f288b51dce44a435840698aa6042c36c806922221da2085d01d047e1bc4055874c81fb00fc10f80650ed103de38a841501ea100c07d80f700fe141c82440f7807e1c5403980f7203a1b2411a80f501f60e4c822855081ef1ac41c990df0c4203043b440e19dca121a062c3910492151a040cbc3188101a63b680ab0e6500fe034803f01020314374876301561d1419887be818b1d8c1208f710f7d02ae29180f701f6099404e8200810300b43be806981be105407a840301f61404824403f805a01a401f80810156031436e819b0eaa1e1428789370d6a0e8c7ba89fb1f1a0cdc3ba878106321dc2062c02d0eaa1be401686b5204a3c8439b4069807e020403480ab018a00b407080fd0d4a3dd465d84dd0afd03f637286f081c302040558069007e066c070810b033603f465d86b11a5e1b2207ec4dd01f90386055803f03360384085d125111e1da2070c0690102038407ecf751ee21b22070c081005a038402f867681c302ac04080e10d86066419686ba81c3037c20a80f5080603ec824860f00fe1412062c009010608640628e4d09ba00b42bf40c58012033406f86f9173102ae040802d01561db43c4875101be03ec1138ae4815700b40348081007e3c8437a876d0f12066c11380cb0c461b3c1d18f75197613743e586a113f6292c3d340698102037c01680fb047a02ac3c4876d00d209043a88e7d0de902ae040802d01561d54126824f0e6e3c8436e40ab8492091c12186d91e421cca040c02d0efa1f0c06287c3007e066c016877d046a14d413685df1d7e3eb43df403f805a03d407d803f015608ec04040c584861d8a055c0f901aa00b401f877d046a0184010408581f203d407d810e810316045e4403f81f203d406f803f01be1054201808507460e6c28080810b35021617b83f0807f1624010402d805a00fc13c828501f203dc04285b503210216016803f05060a1401080f901ea126a01fc0ab007e00b420a8403018a0124280808501aa2f62062c02d01f6035421c40ab805a0314055802d01be038438286fd20fe1c22070c0f7004203f407d80f5084902ae01680ab018b09dc07a80fb01aa149a055c03f0042031420a84030a0202ac3a640c5807e008420a80f901ea100c07d85f10406140406280e109ee352c68f815f1979038607a8709033e1a6a062c0f901ea02ac384876901fa2fd410e8bea815703e407a84f71afe35140af8cea810b00b401080f901ea03ec4ff8a4903a2035424a403fa06a00b620a80f50012100c07d802d007e257c10c80e0807f00b4042841501ea100c07d82870a020a8a016c02101f203ec01f8239082203d4201810b005a02ac062837d1972059c72c8d1c8217008407c80f5053603e407a80210b12100c20882f703e20bcc17c848d0bd2105426685771cd2150c2cd83b301a2054415280b50092042a01fc021082a03e407a80fb021a162401f827d1cd20a8a01fc03f00410436010827f007f08e401f40858042104407c80f5080616243f1848c807f008407c80f519ae34d414d815f04f6190a016c085004203d407b800503621a2437e80fd199632140f287330be20814358803f005a2cf2042c0f901f6008407a8d1b1972021407e81b10df903160558021045a08746ca82871b7102ae010822d01f203ec690828706f9021607a80fb0b99020e06f85ce80cf008403380c50b61019e11685d4800f08ac2a8400180ce000414b840f081210040038af91a02185c08686c1073a1e4405586930082123422f8a25005e2dca033c06711d2187c7528001052e2be404191070d65020e0008067052e020c310909706b601cc060408391d2019e0008297212e0d6c03986170f820f34680839d0f2a2be4366818f005e1a7a000c0830002019c041840f080212341394083810a04343e080830826) (q (ReplayFast.packedGroup 6 0xcec7ba87e321ba044c541818b11f504560d18237053d044e08980210676037c11c8c56822714d419d8f7501661f8c08a8a7511ae0c6c53683a108ba1d0c0108239130e29e41a981131dfd045601081a311421bec12481a318e622842ef8123119500e601c800c818303047dc40b382020cec3f1802101663c8436586df032206040e840b380423e341d0839b067602cc08a80df08b504560ae847f07fa2b0a059c7e301be00847c683a106de0ec40e48045067639bc0598b3d16a2057c5ab84d307e902ce06f80211cde3e341d082f90fc60dbc1d881c903a6011419d81cf0066075c0f8818d033a02cc6528a910aae046c08a8268831b037c0c6805d1aae0b040c941d78fc63e341d081cf01be00841b783b10392074c022819b09a6133c2b3818d0c8e064c10d88a10835074e7c6839b06e21f8c06f849d0aea42c42b582130a7e140c1d941d181be084c2b44193832626020e7c6710d2d072e24381411d0a212a0e4c237046228cc496883d146205f445f41a985922b2c58b816715cd067e31b81ef0391064e4c989031322184444a418d90121f543f68815102e0b3485b8fc283132c2458583c8830b0c145708bb682b3313c0e78c3880ab01f402a415582a6198c42a415382a629c4190885282a70ca418e884e829f01fc45a414381c21f6a0a0c3cf1cf104d6838815c82673dfc2434131886a3982008c02100220a4208bc311096612e425a40f19c6a0bea035c0f1111201ac47c826701e22224361846681e303c400c811702620144010806b11f2232411888f701be26fc476875709ea080c2818101204e2262098c8f70772232208bc70711a903c647b901d119102a605d805080d7232403588d51eee23da035c553015201aa05dc55301760064035805f11da0e6c4bc40bb817623b40788cbf12b503c61e68ecf14a502ee054896d01763b9427885351cea32742c640bb845e08d451b40a9804208e44b788f6813301ac00c857f10aa21d4439850f10e6053c4af80831886121a035c01900d621d443980990fce430c07884868133006443980991c9a121c2878152813300647b1885d10e61a5401080df065a218415780a90ffa02ec42383990032037c118824f1626026205dc3990042095402888470e2e08c408b40a9833e020a035c01900d602a405d8131111223e42fa8083119201cc2e04131826232ea05dc7c712c6055447b40a99ec602a454c894b153617d404180730b82290a054cf63005e04cc18a832d026a05044b28953004202a44ad8443046224ca054c02f072e02a4028839b051a152c03986e309ee06a42c88673120902a604580bb12b60a3403986f3015105061cb802f1e3e17d40418da7011601cc17a80a90b2a195429684f1155a2aba09ac3970142008406f896315722a9c2fa801d055e297c1188ac10a3504ce01783f106e639344948e8f12b502ee1a2893280d704cc00c80bb07e23dd406f8135157201ac52f413587420dbc726813510822a3a09ac0871c9a00bc0be813515523b4454f41359c9a008406f82eb1c12388c0c68189030a42140228b27165605845924133803202ec7268f75004223dc0a188f88177006405d8133026a0c5406f832d028223e48618ab109ea2aa4157839503520eb44cd805104aa42120a0c39500420504146814319424104028414391da23241e784f504623f9474a85c8828301cc29a83950042037c27b82390b3a410402881412186239c0d488990362080c7ed414191da2a7c0d48555132904d600c833711c22a6c86180f1151d04ce00c80bb02660cdc54d864f148504ce00c80bb02fa0cb4554864f149902ee55c8a5f01be01ae12780cb004208c4781806a8133143c1ea8019010e3f94336832d0b260daa035c19318a500660a0801900d50216010823918c100660428ab5028601440a08021047213dc0108c5f188a41c47d0820302020062042c141017623cc010874f0686026414180850afa0f74016855e81330504035c1430bea258405d88f314b221b40358ab70c9e2ad2035c1410286014412a80bb11e62964291856d220a14fc31f8ab5013201ac4cb40bb828601440a0896d1556296478f896101762adc108865b1d7e3f9455a40bb8282050c02881fd156a13dc0dc829300422964118853b040a2584065896d067e2aac281838b0db643ac32d80730ba604d405d8223010a0a1409981591491050e0a08a590f7602c40a1419f84b601b20c9c25500a105060a0805114fa2ad41988a588287153c4b0414194b2050c55b81411dd625820a0ca7d0482050202ac055033d050e0a188f314b2064c65f80510e262ad20c9ca7d14b2090c0a089608287296453e82430dca2ad20a0cf71156904c603d880f021f017c2c3407b80f6258401290c312ca256c4b180f1821e008203dc07b127e1ff44b180f112b604c40288095040a24cc6a4844100e60c9405f83a5129504c683f893281e325b40c9893280b3089c02c407b80f60094135858680f7190413589650f960de42c1808300f60152024cacb009205840af8ae680932c040b28ae28023050c0a08131009208e471a8c5916560d2c62a80110bd616e40788c0c82db00c46148bed1cde059460840318b2e316c5f9816d1851000600080308383000431341bf800229720ddc001052906b600082a882570004095419f80020b42076c00101d9) (ReplayFast.packedGroup 6 0x84c0eb84d31b4200840d981b50426040c0e981d7009e134c69381651991013e0d9810309aa134c254817702e60be46d18da5172e33dc6d5804f1991075e0d980210282040c0c941d3828200840d984d9099e040c6d8414d829a213a0e8c1b503662614404831f064a260c1998980837711fc2ff414d977e0c9488e408181020572033c06710b1050e0da81b3042905060da823a827305e43b74111846a08bc518408b808e021c04587f0809b202c481804d1319007e02381111d8e007c3ff822b0a2607ec0a6401f803e020a088c04702221a146c481250fe104460238f21022214ec09c838d090e3c8485785230ffe13dc3fe867b035a1a3c295864b1d4a2ee40104139845609ac06f8801048600742bf8db882233624023c0470fba04e43f5867701d618ca023c1390fd6097401081110fca037c2bc828b07ea0fcc71080470fd21f6c00e82d70fbe08c452b806a8223008411c802102721fac3ed87e90222121c0dd840700d504463f483910a760f3401081390fd61b6c3328ee707ca0c54088806b08a20f8c3f0910b0fbd04e60108239004204e4242806b003a1f944b787e8827304e40a087e10cb63afc3f48fbd091e43b470487e4828304e43328ee70cb63afc0a087e511d21fa20a0c535003a01ac7e387e88273152427b87e881c713f40a040e18a061112058c0e1016208d400480911d5a1ffa070c26b07c2019c2a9858101c221241158c6081c30f342d98ec9047a3e143ed40b180121fa2048c4f109fa0382033c1d3044a0f5404881390a7a019c12780cb0baa0f3437087d90286196c3328e491d7e3b9c7c9855906d20d7c1b1848f01c60fac309804b05fa0c54173830f1061019e048806703a21f643f8813903a6001423580b11059074604880670fe204e40e98f85047a1d0441c4067827208948128f470baa19ac1d58ea500ce1f4c0a1c22503a21722033c13900ce04e4126902503b2074a033c067047504e609c87db0286075c3f94143812220ac128814283af3e1411e81438272024441581d3044a3fdc3358ea5222e13c427e81428273024441581d3000a08940638ac5107a02c43f9409182722124048813903a6002441e41398122074c09c9075044a074c20b88568273074c1e6822512de3b3c3f48cbf0ffd024678f80210272121c4b681d303ae024412786e103b31d043f4409183a602443ff41d783a6024442441398a6a074c112813883a7037c11281d3090e13f40a0865b1d7e211411d8f47106a3c7c3fd8fe510dd074e06f81d30fca211411d9025106a3c7c3fd824f0dca21ba0e9c0df073e01fc11d89a1108a1fec487896d10690746108813281eb38d407a834906da0404083842f20f200320e7c63700de0a8a078ce3d01e105ae25e84b10412357c0b28cb080c305ac03041cb8a9a00820e4cad9158e05c456a419d88f212320cccc1d18ae05945fc419797f231bc0b88c5683272fc462681711889062e5c785bb02e2062a0b4c317032605a40b88c94832734ec0b28cdc831b2ce40b48b408317180c5c7416d83620a1c142813a824b01b4041410b821604920b5c09b02da05ac0b08e3d17d505b660881651c7a2fb2034c45b02da134c0348c6082470e4c81d91288237318463e8171180504567a08030822708fc3484111836a0a2206ec4ef08f902ce11b80dc805f08cc010400f846a003a00fc00500d9007619d90dd003a00bc3f1885710b202cc00e90dd0fc600bc42c8857003e1afc3fa402f803a008419d802f046e14d408880831c9a3e340398487070a43aa088c02f003a044401082370d3a1a6400f800f0ffd0446017801d00420cec11984431c9a121a059c0830dbe3934039823d1d26121a017d0dd003a008419d8877046e00bc0418e4d00e6121c27a844d0c1219840e5402f803a437443b80651001007e010833b1eea43743f1801f003a0cec3f587e9046e00bc0418e4d00e61bfa017c6e70fd1007e19d8f750fba0076010833b1c9a437400f87e3154600bc00e88d311ae236445f82310bc201cc041401d805e0cec86e801f0fc6007472680210dbe08f41188a3b010628e40398e93146900760178f630676393486e801f0fc62a8c06f80830dbe0074039823d0d7229bc5368e9314cd00be19d801f01be00bc01086df034608dc1e1402f86761b2c00fd0e121ba0cec06f8f75016606cc089811b003e00bc7be8021034608dc6ac811106361af44a7411192ae110c4a8402f86763dd4059839b005e001408a402f8676007c08d90dd1eea044c017888d1eee21fa017c01f023643740898111005e253c7bb892e8223044c08d833b003e13dc1cc90dd1eea04442968dfd0a16253c0f984a112ad044632a85e700833d14010401f82360cec7ba87e3022602cc0d9888112761b74091839b022a24e4017831b165e339c0208111003e13dc86e89430a1e0e6436e833b1d42248428f85250332062c0cb84e3047a113c390418b873243744a1848f110d045622e87430229048e19d8f750226046c3f18881108224f208dcf7d02261f8c08d81230c9e13a40c5817d1465062e08987e30236048c274844882470cec7ba8113023613a43f188d1009a18ec45f411b8226019486e833b1eea1f8c08980b314ee1e2446c817d14de0e8422e8743022a210453d411583063bfa089c33b1eea02cc0d987e30226250408a80208227)))) (q (q (ReplayFast.packedGroup 6 0x6a6001876480eb000c03a41a1800619f20cfc0030c61067600185848277000c09d419980060c020c7c00303e1063600182168317000c434418780062e620c2c00317a9056e001815a82f7000c6e3417180062c620b7c0031b6d05b60018d9682cb000c694415f8006355a0abc00318a905560018d9c82a7000c62e4151800633320a6c00317e5052e0018b148287000c6ad41418006373a09cc0031b3504d60018d9e8257000c6ac412980063032090c00319e9047e0018c28823b000c595411b8006366208cc003188904560018c16820f000c5c0410580062d82081c0031b2904060018da081fb000c6dc409381260216001808481f3121406740f78006315a077c00303310186001806081c7000c63040e180060084737829a81bf037c07082c116aa05845af40e19ad6058469c40df9ae6058469e40dd8fe61c7c3f840d78006035a06ac0030839034e049857e81a314d488a40cf8006316a064c00318b1026e001809a817f000c2cc40898006022205ec003023500c60018023006101b60018030805b116c001c23b0042000c016837f1c7a31441408003005a01a66128c0302be30da01fc933203a258a001c23b000604d401f4003800600b4357403f80060a04016803f16220374036403f80060a0401f8158800708ec01680d502ba103483883fd020e02f414780d3000601a205ec27704aa03f2008c011057100ce0c18032810310c40ce40118042004408380930102037c08d408181260bdc1fa40118126037c040810103620042040c0bf017a10c41ff897d012632ec06f8080817f02f421880df209102f601080df098a116a05cc47f0a3102d60498586815702ac25d87468157370425c8d58812705b40168021012639bc08a4093804205b401680608103390c82980d6805b035411d8283005a38f407b88b7004d00b611d828302da008404080f7004e153456d84ed038a0d2401640819e82157a03bca6700ee233a038c15502a60062001c1e1000612fc23d802d03d607b47f083db01dd01b623f808080d303540c24003800645240ae4067804606da02fc4ad14e60c9c5324053905a013402980df004a083c41e80750209014e429882d2222215a026c05f090e014c429885900ce1a3442b804d07221d9475c807f03823b943fa80cf109a13c441e818710ca1164404405f80a6214c1c38e050c4218ac30f8ea510b2077407180c910ad014e00e805f009b011c42b885900ce1a3402680cd01ae1c04036404d8d8a215a01ccfd7008d00d6429883d007200d4039807f1a92121a01ac03910aa214c1c8804d090e3b9477f835509e200d2026c23b069620f42c380e0807320f402387350072215441e885307223bfc05583eb0c3e3a945288020807313dc0238853079a01cc7d840358156213414e84a707d500ce84a80d6805f0014075402380a6008a014c2131889008e0108141006600bc0508141004206d40d980f902f205d40bb8173004639bc01c84d909b6145402680950126075c01a8029025a055c006806900e206f40dd4069824223fa014cf350052111c23140399cde008c0b9817702f2050401084a90072137c17a81d88073007405e8102804739bc01c802f012a05040ba817301a22be40118d170a3e394c0fc9091017d008e04a80f9016a02e409580d700460f041de838302ba1b1c0cf4039805e034457c80690072140c21e40d181a2040e262803881a305e403482f509be007405ec1b50b02422c47e40698366136c02282d50bda052a022c47f05f500be0a08021005e046c7378141004200ce0cd8068805f06d400e802f008a1602017c3c7005e00ac26984dd0992050401081b5036612a406680d108b603e40ba817702e605741fe84690072431c05e80330342314a05ec15b02de3cd2017c0210282134c00e802f09b213740cb845b03a205cc0a18460808b134c0a0802108b6072482e402f89b2134c0a08021036612a422d817702e602f402282bb005e04a205ecb23165605c459940b7884e06340b8816516a50136026805383660402026c0390916013401c83ff0282014c0e781c280a70504010805309ba1dbc26e8039086e10ac0a08021036612a40bb817303b20ce4502804481272c745788171163d014e01c842b003a050401081b50b0204e426f404f846e215a026c1b50366083201cc005023a013c26e8f7503b606cc0e981b500720bb42a0811902ea0fbc1bb905d01a20fe201cc04f023a13747ba81db03a6050401c8003025500e60a080210366040c0ae81a902a20f7426e8f7509b213240068093009a00e402983a505c5014e155839f00fe02f201cc00d00721adc1cf82aa809b00340298021028205a40d486f907ba0bec2d5818f078a0fbc0bd81810316013435b80b701ad01360a08021036a06cc026823703a2053417e85fc809b047c2b7804c83b704740da858083432fd40b88ddf19fe2e7c5b782bd1bb9047601081d30366040c0a0876f02f214540ba804f036a1be40d081d6806b076c01a8ce916f237e45d48d031bca37b402d82c105fa0474172403582e2336c66f8b91006a2d120edcdd71b9236fc5ce803516d907660ec81db02e22de45d48d031be60b646f241db9ba236fc67e863516d907666728cdb191618d45a241d799b236e40b88de083a706d40d9820d0282008426982391b41013e0a081b50366) (q (ReplayFast.packedGroup 6 0x31e06380b08127212404980fd10de44a430e8e491dc23c6c3ff409390de03f402380b110ee13ec3ff821f1091013e049804e80bf024c02f404d81260132029c09300a500a60498028806b024c01a4071812601c20cec09312d5066604985708303024c225413f81260672093c09311f90446049820c821f024c3c0410981261a32033c09300cd03f6049885681db024c41640e7812620f2072c09310a5038604987f481b7024c40440b981262152057c09314e502b6049884e814f024c10a4097812624fa03cc09314fd01de0498a8080eb024c51b40638126083a020c4cd01c100de0498580806338d417c8030805f1fc486c87f2804b3d8c003401781260722005c093003a112a004c23f0205001e00b8037019a00bc00480750016001c5224017802e002403a8037015e04240129129203a18a42f3804110bd009601b80cd004a00bc00480750016001c4714037805e253401780750012005c0e5904700f10096017800900ea00940848037125e25341c8822b00c6251c2c78ee480c700240128109005e00dc4a68391125e01d411585b6806f3e7c00440178012005c03a802f129603340e78a98805f005c03a870d00ea019403a802f003a042442f805703460082017c07500ca2912004c02f0212002400b801d153500be004802f00ea291c6c488e50a76025c32c84f11dca2a4a017c009129e2a7401788e5148e01d48ab80071c622862017c009148e06a489f8a92802f005c05388c1006e24bc017807700ea018c0848083148a04940398399047a107a031c017014e230441f84a901b600dc497802f00123894031804b01d9029e01b8017125e3e7c05c402f8eb2005e05c802f00ea01dc11f80370fee029c08483cd0456005a053c075006e1fdc03b823f01720094441894d014e02b203bc077006e248c39e80eb017100de03b8037105e00dc03a80e503d2217a072c0b90212009401b804700ea00dc6c4883e806f02e403a81af01ca039c0468037021200946da88c0806f01d401b80e780ee01d40328a1681cb01d40d7807701ca29142b28a1681cb01d40d78077224a27dc12280e4817302e401040e5814e449a05cc093095201d411b8485019e067404982f7089501de03b8009148e01dc00480b91e36253a05cc09300ea01dc0048d89043e042415c88e480ef01d403b806500ea01dc00384a91dd602e444180e5021224bc81c8947073627ea072c09300ea0f842c381c48173024c03a8077000e12a408783ae80ef01dc775894c80ef02e4012807711c502e604984a900ea161c522813f0482098c07e40098126002408885530afe0fcc1b98127019a039c072844b07b20db4066802105ee02e40c08088824f024c2a980090afe04442258075065a072c03a8065027e038a07cc02105ee03e2088c0930222049a09fc07504562912093c0930012154c0ce40098126154c03a801d001216040608a4481b701d452181af107d01de03a8d89148901d60498a3100ea042480e8a6c80eb024c03a893914da28c486780930572233c03a8939010e06641758127065a3ed402584a50a1228c406580db0b5e3c1c53682b507321dc486d813f118e25f403b8f30824f024c00e8199038615fc09341c3891e024c5378199065a0074536857f1f7e071c5334199812629b40e1807512720ae4467884d003a29ac51880cb0bde16b4752822f09ee3a5c2a483a709d501d604982b9119e01d45378a31204a3c6c501407581260ae47758a03041e28c403a8111033100260048109821229020e7c00b000d04260498109129229a412081ce8213024c534810914260cc454a4109812629a40e88a9701b22a54718810883a3024c5348f771529073e7b88a948397001c4a641c5925e030611580e2800f03040038079929240744974007818204240038079152e07141218a40838b1b9446f40798212030400380090f2e1e6403c88e4800f06a47c29057047a072c0e284f50b66001c52341cb951a2a5c520822b061107162d98a92821303040e281a91f0a13ec82b823d0396042411589f71e5228fa084c1091d9a28fa0e5ca411426436454641c5818207147758553142622cc39f873b00f344a430f8ea5220e08d403c41c58126078c10782350231030606081c50396251c81c892e8397070c04180730396073c83b8a93003a2a3c1a08486839f073c7908a10839f020c0399061089a1824330909b148d072e04180731dd6072c508844d0c1210144fb41cb8126020c03982b9084641dc3c68125047a28fc115855a838b024c15c842311ba220c27a808300e6418422688e51c5a3bac3258f5f11650306049839b01820ae4441801d07e607142bf41c9803a15fa060c09321660a340e28073004203043fb41c587360d0c1ec80cd07e639340028e910ac604920e1c09314ca2a240e28a8b038625147758a0f066228f20e2c0931512071454382b911b629940e4894517820b3454241c98126154c0e28a87003a15fc544808300e6257c8308a84838b28f480e8a888387024c5328065151107060ae81ca81db033407641bd846a17ea0ddc093041506de0498581036b08d4071400380060d1a055c003015500ce001803282d7000c0b54029800600a20cbc003032d02de00180b68327000c0c9410b8006042a0b4c00302d1012600180488187000c06141b380061ae20d8c0030765) (ReplayFast.packedGroup 6 0x68c0b0805f029501361e083bf160a2c1c15f8188808f037c001401585be001c023804d002a2d6a026c2bf058a2d62023c2df000e35b45ae82c11ad1004e0c78185057e004c2de8ca880170b7c005401f9a2204b200acd67058635b2001c015008e007c0018af31c9e019c0978052802b007c0018e4f0209000e00f801502fe007c00a81790006131c0d084291cc1000e023800305ee011c00f801502f2033c05b810b01aa18d40a8816702c90056026801f02e60052026c04d023a011c027404d803e019c0a48105003e0054033814902ee013417b8192809b01340044015823a0534023801f00b2000c0338149026e005202cc2f7029a033c0b38114802b046c0b68155002a0482029c121027218d40b6404f82ae032431a8128808f007c17a8009008e05dc08e804d81ee016c083404785f2068201dc0cf031605e40b484b70215007e01d82f700da00ec17a8e5d003d00ee00480f7023a017408f4027877603c200fc01f01c602d40018027006b0cdc0034033802201aa00fc01f05ea0ce40038027823a03241618156803f00a400140138256050c15f815e80070b7c001800680170b0c0034001873a00040194009804e0024009800b009e1fc2005c009009e002c00480130fe6455c00f87fa8017011c00580350012004c03287f3004e004c00480650fe2144c29d822b092e04cc32f4035802600443fd8027106a02340048245046a0244056402f8076001a013c009001600bc00480270015007e00e80090026024c00f808a80130084005804d00a6016401a80e70462028c004405981ce007405c84850022011c0298109009a08c406784a307f606fc2198431155a1cd2009c01303c6014c0388059000a02ca02cc01300b22114198800a80b301fc023801322521884315812300e6455c04a884700163f4c7c090bb00b2121a04ac04722521884315812300e6002c7e98f81090e13c4014835a80ff3e7c038c013046a44d403888712222002a038c01d030203e443a40139e3603b411a807f106a004c41d80710161004e78d801301d9023e11a813e80ff3c6c07682350d0a004409280830166011c11e80730c3220ea038c00b106a23a431485e701da09d40cd86210c56187475f8391107600dc83380d11f7a14bc24184b9091e113c270405989e2394400340138026002a01cc2b1000d00be017801d0026034c4af8194805f01943fd8eeb108a00dc0604013800a00bc009853700ca3bac3fd402f8166027c045401387c2004a013c3e1004e004e0098127046a0f1c00480d70dae0f340398038804f0f840db4013804e099c074801308ce064407d818c804f009c77a81e91056089c8628ecd0266067a013c7f300b21fc2009c689105603ac0f487f2801300242788013090e3b940538118802713e4004c027005e00240088f9f027d0026009807f004e01c404a807100fe06ec023802f0026009c322808f0012211a047c26710ea40bc423402f802601c403f8027011e06ec04a86450ffa07a41228019013200bc081408f802601fc0138071011e02563228050811f0044009802700e2023c00c87fb048a168a047c013004e01c41c890d30ffa06ac11f87f28027004c40b807f100a023c0088811100e0e4480c408f80fe20140098817008e40bc403401380e2009c409807f100a19fc04787ed01663e7c0098811008e203418e8f811d063e42047c80503d209144088011005e06ec081407f80e201fc0088f21008e023c3f68e7f100d023e03f80111e42009c05381352102140c09c8455014a1ff203fc02700e201fc04a813f0a46066404780cd013a3e7c0ce8f78811f009c038807f0c8a023a04ac23d04c2098c2d1809910ea03143fe407f80fe009c05380b5020101fe0388065197e1fb2014c0310041009e04a8111026a00a428180f300fe18b401340298052025604a80a7027502560388cbf012a01943f94095997e01c400e8095218a1fec40083911edd025665f801d04c6431c29f814f0a0605bc120901d0ff501c6038801d01ca0e442a880e680e3014c026852301b602e422a83dd018e05c409a8141014e119404a8011074a3da4167807102f5031e06d80b908aa420406440ad9d022ec413740a5814a013c02640a581b2027e00584f701ba192c32885c31d4a135c0638e4d062a0d2c0058011008e0e6400e8065021202e419b832d051a001c05680730306114c0e682af058e014c5dc80a5013e06e40ef40dd9c9a007400580c700ca02e419b90e7000d031e00e87fd003e0382059c02f0249022e008800b090e2104023401f80420e6c0278011001600741ec8485046e033c0ea80cd0fe61c0c400802f003d013e032800a805f013c005826704c6031c11e8f710022011c045802f090e0e6c06e402f805e02cc01040c78022011c00e80938ffa362442340578742001a027c01d01720044023800b04ce098c07080ed01ce013c00382f12175013e0088047074242244588cb68017013c008804701fa2124236800b10ee1a6c075400b809e007443980fd0042015c005883919aa2122005c04f1e42013c00e88730016218c24880fd004206945ed87fe80af013c34d80fd047a092409287fe8017154c027832d0015013e010886f01fa013c0498839018e21dc4249157008e3e7c424853b012620e4027886f01fa1ffc7f9822100ae16b40b18ea52245))) (q (q (ReplayFast.packedGroup 5 0x1274000402d89320002011c4e50001006626680008007000c17b80191e8201b200cc2f704720682001c003143e0042001c2f7005a39bc001817502f2008c00c80b5000200d482c85730a4205741fe8b37047200ca00cc0030046034a001c023017a128c040823900ce006400140338192033c2558152805708e401d401b87e2002c19380568033051c0d8400b8056002c0778020801700ac00c802100361a9c57982f918da2cbc0058c6a805700ac00ccc2f00320082015c17918e200847378c6f032e2bcc63684ab0009009627380008033006471e809b0012069c00080310089007602e8000803302fc737806c802f045c2718000801f00740004005804600060008005011e003a000c00104ce00047758005003200047c2806b001e014400b802b00b20082008c2390005001601980110002020c06680050142061c03780c300023c8403140118a060016002800100aa020a007c00f003201d480e8078801f043c000801100d6049403a82671e4201dc81280508003009400c803d00f2000488880508003009401e8009016a003c03a8001075e02ba000c001004a00640078fcd060e08f4125848f00a202d482f403d807a009601f8075000200fc004801100d6012c057817d0049012e0078001019601e40048399065a0bac2528fb50616012c2798038807700ec027400785b6001a02ec45d000d016e1598006807f000401f824100ca297a01fc001002201ac01f8f7114bd00fe6c48000807b02d40da4001801224cc02d803f003200440358097000201444b185130226384c0fd80070bc610fc4ad4017a2520e4c492400180120004035805b00f6038a000c00f0a461bb400b8007000200f40d6895a807b21044b14001802e001c376800f003244a430f8e2d00021d4a00bc05b001e148c249895b007a005a02dc235012d00f615d80a103e606ca00bc097016a038c1158932801f005c007803d002201ac1e78ea301fe13f4043860912ca19847624059846e000a007c00f002f01dc01e801100d6025c03a864f00f1003e01e801100d6016400b87af0f5a003c5584017807a0e6c008806b07c2026402d80171c420fdc003817d0f421e8c007405b807a016c7b88ab880b70e6c008806b07c2026412480d31c420fdc003817d155101664ad803d01a6257a01ec1b7003200f41c990df0c4218ac03b86e300f100f600c803d00b601644b2896301760a842d9405b807a006404b807700f202ec37b403d80320f3401e809700ee3b3c03a403d803201644b2803d12c5016600c8065157209242379135037a02a2029c4a90169013e05580ce809b05141ba80f515960b741868007009a) (ReplayFast.packedGroup 3 0xda003c0070006000411c804e800f39bc0018009034e000417c803d007600540348013159a01240c7818502d6001c02d8039009615840968e6a800f0004001800700a500560018009034e000417c801505e600f401f8045004e00a400f80428003021400080190012000c00d401980a60006001800500020064010803105f60bb472e81c0800300140018001004600b4010815d011100060028003000201040108e6f028a011c00e8638800f015c003400380060082025c4a908e500a6254804c800300a4000403180620002020c041000101162548130807f12a42d4403d8952043201dc4a907f500d625484a28067)) (q (ReplayFast.packedGroup 1 0x340ad807d00de40c40ac4001800e000c0338011027a0014000802a8013001c0048003000a0c9c005400780c239bc00180070002003c00b80250066) (ReplayFast.packedGroup 0 0x8400380050012000401a803d00ce0044017813d028e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23457 : (runProg 6 (evenMask 217) (s23457,get4 s23457 0) p23457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23457 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4783 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1412,(R Z5662 u93 93),Z1412,Z1412⟩,⟨(R u113 Z2509 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4927,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1662,Z5785,Z1662,Z1662⟩,⟨Z2731,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2731,Z2731⟩,(R (R Z3990 u72 72) u86 86)⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z5198,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z2018,Z6458,Z2018,Z2018⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7558,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,Z4278⟩,⟨⟨(R u87 Z1182 87),Z5373,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2240 107),(R (R Z7059 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7688 u28 28),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩,Z4574⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4806 u72 72) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1490,Z5694,Z1490,Z1490⟩,⟨(R u49 Z2528 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3760⟩,⟨⟨Z565,(R Z4956 u86 86),Z565,Z565⟩,⟨(R Z1754 u38 38),(R Z5840 u124 124),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u87 Z2828 87),Z7423,(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4046 u72 72)⟩,⟨⟨Z995,Z5248,Z995,Z995⟩,⟨Z2059,Z6742,Z2059,Z2059⟩,⟨(R u107 Z3042 107),(R Z7588 u28 28),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4344 u86 86)⟩,⟨⟨Z1214,(R Z5444 u86 86),Z1214,Z1214⟩,⟨(R u107 Z2273 107),Z7150,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3432,(R (R Z7740 u28 28) u64 64),Z3432,Z3432⟩,Z4657⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z4852 u72 72) u93 93),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1575,(R Z5720 u93 93),Z1575,Z1575⟩,⟨(R u49 Z2579 49),(R (R Z7351 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3828⟩,⟨⟨(R Z616 u80 80),(R Z5003 u93 93),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1850,Z5993,Z1850,Z1850⟩,⟨(R Z2865 u64 64),(R Z7444 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4104⟩,⟨⟨Z1029,(R Z5274 u124 124),Z1029,Z1029⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6789,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3145 109),Z7628,(R u109 Z3145 109),(R u109 Z3145 109)⟩,Z4480⟩,⟨⟨(R (R Z1302 u90 90) u93 93),(R Z5466 u86 86),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 Z2324 109),(R Z7192 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3563,Z7782,Z3563,Z3563⟩,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R Z376 u6 6),(R Z4885 u72 72),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u87 Z1615 87),(R Z5749 u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2676 u124 124),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3876⟩,⟨⟨(R Z749 u16 16),Z5025,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1887,Z6300,Z1887,Z1887⟩,⟨Z2888,Z7479,Z2888,Z2888⟩,Z4218⟩,⟨⟨Z1097,Z5303,Z1097,Z1097⟩,⟨(R u43 Z2214 43),(R Z6839 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3239,Z7658,Z3239,Z3239⟩,(R Z4532 u93 93)⟩,⟨⟨(R (R u26 Z1333 26) u28 28),(R Z5494 u86 86),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2435,(R Z7255 u28 28),Z2435,Z2435⟩,⟨Z3615,(R Z7814 u64 64),Z3615,Z3615⟩,(R Z4744 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4789 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1456,Z5668,Z1456,Z1456⟩,⟨(R u113 Z2513 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3710⟩,⟨⟨(R u43 Z521 43),Z4933,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1672 u80 80),(R Z5799 u124 124),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u102 Z2763 102),Z7408,(R u102 Z2763 102),(R u102 Z2763 102)⟩,(R (R Z4006 u72 72) u93 93)⟩,⟨⟨Z936,Z5207,Z936,Z936⟩,⟨Z2026,Z6474,Z2026,Z2026⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7569,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u87 Z1190 87),(R Z5379 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2244 43),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3317,Z7701,Z3317,Z3317⟩,Z4586⟩⟩,⟨⟨⟨Z139,(R (R Z4812 u72 72) u86 86),Z139,Z139⟩,⟨Z1521,(R Z5699 u124 124),Z1521,Z1521⟩,⟨(R u113 Z2549 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3764⟩,⟨⟨(R Z589 u28 28),(R Z4961 u86 86),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u102 Z1774 102),Z5849,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2840,Z7427,Z2840,Z2840⟩,(R Z4062 u86 86)⟩,⟨⟨Z1002,(R Z5255 u124 124),Z1002,Z1002⟩,⟨Z2069,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2069,Z2069⟩,⟨(R Z3073 u64 64),Z7598,(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4352 u86 86)⟩,⟨⟨Z1218,(R Z5449 u86 86),Z1218,Z1218⟩,⟨(R u45 Z2300 45),(R Z7169 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3439,(R Z7761 u28 28),Z3439,Z3439⟩,Z4672⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4856 u72 72) u93 93) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1582,(R Z5732 u93 93),Z1582,Z1582⟩,⟨(R u113 Z2605 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3858⟩,⟨⟨(R u45 Z633 45),(R Z5008 u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1859,(R (R Z6236 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2875,(R (R Z7452 u28 28) u64 64),Z2875,Z2875⟩,(R Z4110 u124 124)⟩,⟨⟨Z1033,Z5280,Z1033,Z1033⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6797,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7639,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩,Z4498⟩,⟨⟨(R u26 Z1313 26),(R (R Z5470 u86 86) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7201 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3570,(R Z7786 u64 64),Z3570,Z3570⟩,(R Z4712 u124 124)⟩⟩,⟨⟨⟨Z406,(R (R Z4891 u72 72) u124 124),Z406,Z406⟩,⟨(R Z1621 u93 93),Z5756,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2681,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2681,Z2681⟩,Z3881⟩,⟨⟨(R Z774 u80 80),Z5041,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1905 45),Z6316,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2893,(R Z7485 u64 64),Z2893,Z2893⟩,Z4234⟩,⟨⟨Z1104,(R Z5315 u86 86),Z1104,Z1104⟩,⟨(R u43 Z2224 43),Z6851,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3250,Z7668,Z3250,Z3250⟩,(R (R Z4542 u93 93) u124 124)⟩,⟨⟨(R Z1383 u28 28),(R Z5499 u86 86),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7293 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3620,Z7834,Z3620,Z3620⟩,(R (R Z4748 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4794 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5674,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u113 Z2517 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩,⟨⟨(R u107 Z545 107),(R Z4941 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1677 u80 80),(R Z5804 u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2795,(R Z7413 u28 28),Z2795,Z2795⟩,(R Z4016 u72 72)⟩,⟨⟨(R u87 Z968 87),(R Z5213 u86 86),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2047,(R (R Z6568 u28 28) u64 64),Z2047,Z2047⟩,⟨(R u43 Z3007 43),Z7573,(R u43 Z3007 43),(R u43 Z3007 43)⟩,(R (R Z4326 u86 86) u93 93)⟩,⟨⟨(R u87 Z1196 87),(R Z5387 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2248 43),(R Z7081 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3335,Z7710,Z3335,Z3335⟩,Z4604⟩⟩,⟨⟨⟨Z160,(R Z4842 u72 72),Z160,Z160⟩,⟨(R u62 Z1528 62),(R Z5708 u93 93),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2553 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩,⟨⟨Z594,(R Z4991 u93 93),Z594,Z594⟩,⟨(R u107 Z1815 107),Z5859,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2846,Z7431,Z2846,Z2846⟩,(R Z4078 u93 93)⟩,⟨⟨Z1017,(R Z5262 u93 93),Z1017,Z1017⟩,⟨Z2080,(R (R Z6774 u16 16) u80 80),Z2080,Z2080⟩,⟨(R (R Z3078 u28 28) u64 64),Z7602,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩,(R Z4368 u86 86)⟩,⟨⟨(R u87 Z1232 87),(R (R Z5455 u86 86) u93 93),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 Z2308 45),(R (R Z7177 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3464,(R (R Z7765 u28 28) u64 64),Z3464,Z3464⟩,Z4680⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z4862 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1591,(R Z5738 u93 93),Z1591,Z1591⟩,⟨Z2636,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z2636,Z2636⟩,Z3862⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5014,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1870,(R (R Z6248 u16 16) u80 80),Z1870,Z1870⟩,⟨Z2880,Z7456,Z2880,Z2880⟩,(R Z4194 u86 86)⟩,⟨⟨Z1038,Z5292,Z1038,Z1038⟩,⟨Z2178,Z6809,Z2178,Z2178⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7648 u28 28),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩,Z4510⟩,⟨⟨(R u26 Z1317 26),(R Z5476 u86 86),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7228 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3578,(R Z7790 u64 64),Z3578,Z3578⟩,(R Z4728 u124 124)⟩⟩,⟨⟨⟨Z455,(R Z4897 u72 72),Z455,Z455⟩,⟨(R (R Z1649 u16 16) u64 64),Z5769,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2694 49),(R (R Z7385 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5046,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z6346 u64 64),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨Z2946,Z7503,Z2946,Z2946⟩,(R Z4242 u124 124)⟩,⟨⟨Z1113,(R Z5322 u86 86),Z1113,Z1113⟩,⟨(R u107 Z2229 107),(R Z6873 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3262,Z7675,Z3262,Z3262⟩,Z4554⟩,⟨⟨Z1392,(R Z5505 u86 86),Z1392,Z1392⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3641,Z7844,Z3641,Z3641⟩,(R Z4772 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4801 u72 72) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1468,Z5679,Z1468,Z1468⟩,⟨(R u49 Z2523 49),(R (R Z7324 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3739⟩,⟨⟨(R u107 Z554 107),Z4948,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5811 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u87 Z2817 87),Z7419,(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R (R Z4037 u72 72) u124 124)⟩,⟨⟨Z989,(R Z5218 u86 86),Z989,Z989⟩,⟨Z2055,Z6594,Z2055,Z2055⟩,⟨(R u43 Z3018 43),(R Z7577 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4331 u86 86)⟩,⟨⟨(R u87 Z1200 87),(R Z5412 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2252 43),Z7141,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3390,(R Z7735 u28 28),Z3390,Z3390⟩,Z4619⟩⟩,⟨⟨⟨Z176,(R (R Z4846 u72 72) u124 124),Z176,Z176⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R Z5714 u93 93) u124 124),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2557 113),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3810⟩,⟨⟨Z611,Z4998,Z611,Z611⟩,⟨Z1833,(R Z5870 u124 124),Z1833,Z1833⟩,⟨Z2853,Z7435,Z2853,Z2853⟩,Z4088⟩,⟨⟨Z1023,Z5268,Z1023,Z1023⟩,⟨(R u102 Z2087 102),Z6780,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7617 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩,Z4476⟩,⟨⟨Z1254,(R (R Z5460 u86 86) u93 93),Z1254,Z1254⟩,⟨(R u45 Z2312 45),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3498,(R Z7775 u64 64),Z3498,Z3498⟩,Z4692⟩⟩,⟨⟨⟨Z359,(R Z4867 u72 72),Z359,Z359⟩,⟨Z1605,(R Z5743 u93 93),Z1605,Z1605⟩,⟨Z2648,(R (R Z7365 u16 16) u80 80),Z2648,Z2648⟩,Z3868⟩,⟨⟨Z724,Z5020,Z724,Z724⟩,⟨Z1881,(R (R Z6278 u16 16) u80 80),Z1881,Z1881⟩,⟨Z2884,(R Z7467 u64 64),Z2884,Z2884⟩,(R Z4210 u93 93)⟩,⟨⟨Z1042,Z5298,Z1042,Z1042⟩,⟨Z2205,Z6822,Z2205,Z2205⟩,⟨(R Z3235 u64 64),Z7654,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4518 u93 93)⟩,⟨⟨(R u26 Z1327 26),(R Z5488 u86 86),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7239,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3595,Z7794,Z3595,Z3595⟩,(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u26 Z479 26),Z4921,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1655,(R Z5776 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2714 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5053,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 (R u70 Z1988 70) 102),(R Z6400 u64 64),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨(R u26 Z2962 26),Z7534,(R u26 Z2962 26),(R u26 Z2962 26)⟩,(R Z4254 u86 86)⟩,⟨⟨(R u87 Z1178 87),Z5359,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2234 107),(R Z6880 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3300,Z7682,Z3300,Z3300⟩,Z4566⟩,⟨⟨Z1407,(R Z5657 u93 93),Z1407,Z1407⟩,⟨(R u49 Z2505 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3656,(R Z7850 u64 64),Z3656,Z3656⟩,(R Z4778 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4784 u72 72) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1444,Z5663,Z1444,Z1444⟩,⟨(R u113 Z2510 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩,⟨⟨Z512,Z4928,Z512,Z512⟩,⟨Z1664,(R Z5787 u124 124),Z1664,Z1664⟩,⟨Z2734,Z7399,Z2734,Z2734⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5199,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2020,Z6460,Z2020,Z2020⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7563 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,Z4288⟩,⟨⟨(R u87 Z1183 87),Z5375,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2241 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3314 u126 126),(R Z7695 u28 28),(R Z3314 u126 126),(R Z3314 u126 126)⟩,Z4576⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4808 u72 72) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1491,(R Z5695 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2529 49),(R (R Z7330 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3761⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4957 u86 86),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1755,Z5842,Z1755,Z1755⟩,⟨(R u87 Z2831 87),(R Z7424 u28 28),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4048 u72 72)⟩,⟨⟨Z996,Z5249,Z996,Z996⟩,⟨Z2066,(R (R Z6764 u16 16) u80 80),Z2066,Z2066⟩,⟨(R u107 Z3044 107),(R Z7593 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4346 u86 86)⟩,⟨⟨Z1215,(R Z5445 u86 86),Z1215,Z1215⟩,⟨(R u107 Z2275 107),(R Z7151 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3433,(R (R Z7753 u28 28) u64 64),Z3433,Z3433⟩,Z4659⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z4853 u72 72) u93 93),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1576,(R Z5721 u93 93),Z1576,Z1576⟩,⟨(R u49 Z2588 49),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3829⟩,⟨⟨(R Z617 u80 80),(R Z5005 u93 93),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1853,Z6012,Z1853,Z1853⟩,⟨(R Z2866 u64 64),(R Z7445 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4106⟩,⟨⟨Z1030,Z5276,Z1030,Z1030⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6790,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7629 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩,Z4488⟩,⟨⟨(R Z1304 u90 90),(R Z5467 u86 86),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2325 109),Z7193,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3564,Z7783,Z3564,Z3564⟩,Z4706⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4886 u72 72) u124 124),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1616 87),(R (R Z5751 u93 93) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2678 u124 124),(R (R Z7371 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3877⟩,⟨⟨Z750,(R Z5026 u124 124),Z750,Z750⟩,⟨Z1888,Z6302,Z1888,Z1888⟩,⟨Z2889,Z7480,Z2889,Z2889⟩,Z4220⟩,⟨⟨Z1099,(R Z5307 u124 124),Z1099,Z1099⟩,⟨(R u43 Z2217 43),(R Z6843 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3241,(R Z7659 u64 64),Z3241,Z3241⟩,(R Z4534 u93 93)⟩,⟨⟨Z1360,(R Z5495 u86 86),Z1360,Z1360⟩,⟨(R Z2456 u64 64),(R (R Z7256 u28 28) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3616,(R Z7817 u64 64),Z3616,Z3616⟩,(R Z4745 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4790 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1460 u90 90),(R Z5669 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2514 113),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3712⟩,⟨⟨(R u43 Z522 43),(R Z4934 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1674 u80 80),Z5801,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u102 Z2772 102),(R Z7410 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R (R Z4008 u72 72) u93 93)⟩,⟨⟨(R Z959 u23 23),(R Z5210 u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2043,Z6476,Z2043,Z2043⟩,⟨Z2999,Z7570,Z2999,Z2999⟩,(R Z4322 u86 86)⟩,⟨⟨(R u87 Z1193 87),Z5381,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2245 43),Z7069,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3322,Z7703,Z3322,Z3322⟩,Z4588⟩⟩,⟨⟨⟨Z141,(R (R Z4838 u72 72) u93 93),Z141,Z141⟩,⟨(R u62 Z1523 62),(R Z5702 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2550 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3765⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4962 u86 86),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1781 u66 66),Z5853,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2841,Z7428,Z2841,Z2841⟩,(R Z4064 u86 86)⟩,⟨⟨Z1005,Z5257,Z1005,Z1005⟩,⟨(R u102 Z2076 102),(R (R Z6770 u16 16) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7599,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩,(R (R Z4358 u86 86) u124 124)⟩,⟨⟨Z1219,(R (R Z5451 u86 86) u124 124),Z1219,Z1219⟩,⟨(R u45 Z2301 45),(R Z7172 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3460,(R (R Z7762 u28 28) u64 64),Z3460,Z3460⟩,Z4676⟩⟩,⟨⟨⟨Z300,(R (R Z4858 u72 72) u93 93),Z300,Z300⟩,⟨Z1584,(R Z5733 u93 93),Z1584,Z1584⟩,⟨(R u113 Z2616 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3859⟩,⟨⟨(R u45 Z634 45),(R (R Z5009 u93 93) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1862,(R (R Z6242 u16 16) u80 80),Z1862,Z1862⟩,⟨Z2876,Z7453,Z2876,Z2876⟩,(R Z4111 u124 124)⟩,⟨⟨Z1034,Z5281,Z1034,Z1034⟩,⟨Z2155,Z6801,Z2155,Z2155⟩,⟨(R (R u62 Z3181 62) u64 64),Z7641,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩,Z4500⟩,⟨⟨(R u26 Z1314 26),(R Z5472 u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2330 45),Z7215,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3572,Z7787,Z3572,Z3572⟩,Z4718⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4893 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1625,Z5757,Z1625,Z1625⟩,⟨(R u49 Z2682 49),(R (R Z7377 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3882⟩,⟨⟨(R Z775 u80 80),Z5042,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6332,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2924 113),(R Z7488 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4236⟩,⟨⟨Z1106,(R (R Z5316 u86 86) u93 93),Z1106,Z1106⟩,⟨(R u43 Z2225 43),Z6852,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3258,(R Z7672 u64 64),Z3258,Z3258⟩,(R (R Z4544 u93 93) u124 124)⟩,⟨⟨Z1387,(R (R Z5500 u86 86) u124 124),Z1387,Z1387⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3632,Z7837,Z3632,Z3632⟩,(R Z4750 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4795 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1464 u124 124),Z5675,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2518 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩,⟨⟨(R u107 Z547 107),Z4942,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1678,Z5806,Z1678,Z1678⟩,⟨(R Z2809 u23 23),Z7414,(R Z2809 u23 23),(R Z2809 u23 23)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u87 Z979 87),(R Z5215 u86 86),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2048,Z6569,Z2048,Z2048⟩,⟨(R u43 Z3009 43),Z7574,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R (R Z4327 u86 86) u93 93)⟩,⟨⟨(R u87 Z1197 87),Z5389,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2249 43),Z7098,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3337,(R Z7732 u64 64),Z3337,Z3337⟩,Z4608⟩⟩,⟨⟨⟨Z161,(R Z4843 u72 72),Z161,Z161⟩,⟨(R u26 Z1530 26),(R Z5710 u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2554 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩,⟨⟨Z599,Z4993,Z599,Z599⟩,⟨(R u107 Z1819 107),(R Z5861 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2847,Z7432,Z2847,Z2847⟩,(R Z4080 u93 93)⟩,⟨⟨Z1018,(R Z5264 u93 93),Z1018,Z1018⟩,⟨Z2081,(R (R Z6775 u16 16) u80 80),Z2081,Z2081⟩,⟨Z3105,Z7603,Z3105,Z3105⟩,(R Z4470 u93 93)⟩,⟨⟨(R u87 Z1234 87),(R (R Z5457 u86 86) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 Z2309 45),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3465,(R (R Z7768 u28 28) u64 64),Z3465,Z3465⟩,(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u87 Z345 87),(R Z4863 u72 72),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1598 u23 23),(R Z5739 u93 93),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨Z2645,(R (R Z7362 u16 16) u80 80),Z2645,Z2645⟩,Z3863⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5015,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1875,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1875,Z1875⟩,⟨Z2881,Z7457,Z2881,Z2881⟩,(R Z4196 u86 86)⟩,⟨⟨Z1039,Z5294,Z1039,Z1039⟩,⟨(R Z2202 u110 110),Z6814,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3211,(R Z7650 u28 28),Z3211,Z3211⟩,Z4512⟩,⟨⟨(R u26 Z1324 26),(R Z5477 u86 86),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7234,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3589,Z7791,Z3589,Z3589⟩,(R Z4734 u72 72)⟩⟩,⟨⟨⟨Z459,(R (R Z4898 u72 72) u124 124),Z459,Z459⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5770,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2708 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5047,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z6348 u64 64),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7507,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩,(R Z4244 u124 124)⟩,⟨⟨(R u87 Z1175 87),(R Z5323 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2230 107),Z6874,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3263,(R Z7677 u64 64),Z3263,Z3263⟩,Z4556⟩,⟨⟨Z1393,(R (R Z5507 u86 86) u124 124),Z1393,Z1393⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7298 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3652,(R Z7845 u64 64),Z3652,Z3652⟩,(R (R Z4773 u72 72) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z4802 u72 72) u86 86) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1471,Z5689,Z1471,Z1471⟩,⟨(R u49 Z2525 49),(R (R Z7325 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3756⟩,⟨⟨(R u107 Z556 107),Z4951,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5813,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2821,Z7420,Z2821,Z2821⟩,(R (R Z4038 u72 72) u124 124)⟩,⟨⟨Z990,(R (R Z5219 u86 86) u124 124),Z990,Z990⟩,⟨Z2056,(R Z6597 u64 64),Z2056,Z2056⟩,⟨(R u43 Z3019 43),Z7579,(R u43 Z3019 43),(R u43 Z3019 43)⟩,(R Z4332 u86 86)⟩,⟨⟨Z1201,Z5414,Z1201,Z1201⟩,⟨(R u107 Z2269 107),Z7143,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3394,(R Z7736 u28 28),Z3394,Z3394⟩,Z4620⟩⟩,⟨⟨⟨Z177,(R Z4848 u72 72),Z177,Z177⟩,⟨(R (R (R (R Z1567 u86 86) u90 90) u93 93) u126 126),(R Z5716 u93 93),(R (R (R (R Z1567 u86 86) u90 90) u93 93) u126 126),(R (R (R (R Z1567 u86 86) u90 90) u93 93) u126 126)⟩,⟨(R u113 Z2558 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3818⟩,⟨⟨(R Z612 u80 80),(R Z4999 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1837,Z5972,Z1837,Z1837⟩,⟨Z2856,Z7440,Z2856,Z2856⟩,Z4094⟩,⟨⟨Z1026,Z5270,Z1026,Z1026⟩,⟨(R u102 Z2089 102),Z6781,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7619,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩,Z4477⟩,⟨⟨(R u26 Z1255 26),(R (R (R Z5461 u86 86) u93 93) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 Z2319 109),Z7189,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3500,Z7776,Z3500,Z3500⟩,Z4694⟩⟩,⟨⟨⟨Z360,(R Z4870 u72 72),Z360,Z360⟩,⟨(R u87 Z1606 87),(R (R Z5744 u93 93) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2651,(R (R Z7366 u16 16) u80 80),Z2651,Z2651⟩,Z3873⟩,⟨⟨(R Z746 u16 16),Z5022,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1884,(R (R Z6280 u16 16) u80 80),Z1884,Z1884⟩,⟨Z2885,(R Z7473 u64 64),Z2885,Z2885⟩,(R Z4212 u93 93)⟩,⟨⟨(R Z1065 u23 23),Z5299,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2206 u110 110),Z6823,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3236 u64 64),Z7655,(R Z3236 u64 64),(R Z3236 u64 64)⟩,(R Z4520 u93 93)⟩,⟨⟨(R (R u26 Z1329 26) u28 28),(R Z5489 u86 86),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7246,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3609,(R Z7796 u64 64),Z3609,Z3609⟩,(R (R Z4740 u72 72) u93 93)⟩⟩,⟨⟨⟨(R u78 Z486 78),(R Z4922 u86 86),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1656,Z5778,Z1656,Z1656⟩,⟨(R u113 Z2720 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5055 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u102 Z1990 102) u110 110),Z6404,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7535,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩,(R Z4256 u86 86)⟩,⟨⟨(R u87 Z1179 87),(R Z5363 u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2237 107),(R Z6883 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3310,Z7683,Z3310,Z3310⟩,Z4568⟩,⟨⟨Z1408,(R Z5658 u93 93),Z1408,Z1408⟩,⟨(R u113 Z2506 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3658,(R Z7851 u64 64),Z3658,Z3658⟩,(R Z4779 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4787 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1445,Z5665,Z1445,Z1445⟩,⟨(R u113 Z2511 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3707⟩,⟨⟨(R u43 Z516 43),Z4931,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1666,Z5796,Z1666,Z1666⟩,⟨(R u62 Z2749 62),Z7402,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z4002 u72 72)⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5204,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z2021,Z6466,Z2021,Z2021⟩,⟨(R (R Z2996 u90 90) u124 124),Z7567,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,Z4294⟩,⟨⟨(R u87 Z1184 87),Z5377,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2242,(R (R Z7063 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z3315 u124 124),(R (R Z7696 u28 28) u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩,(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4809 u72 72) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1519,Z5697,Z1519,Z1519⟩,⟨(R u49 Z2530 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩,⟨⟨(R Z587 u16 16),(R Z4959 u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1756 u38 38),Z5843,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u87 Z2833 87),Z7425,(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4054⟩,⟨⟨Z999,Z5252,Z999,Z999⟩,⟨Z2067,(R (R Z6766 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u107 Z3045 107),(R Z7595 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4348 u86 86)⟩,⟨⟨Z1216,(R Z5447 u86 86),Z1216,Z1216⟩,⟨(R u107 Z2277 107),Z7152,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3434,(R (R Z7758 u28 28) u64 64),Z3434,Z3434⟩,(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4854 u72 72) u93 93),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1578,(R (R Z5722 u93 93) u124 124),Z1578,Z1578⟩,⟨(R u113 Z2603 113),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩,⟨⟨Z618,(R Z5006 u93 93),Z618,Z618⟩,⟨Z1856,(R Z6028 u64 64),Z1856,Z1856⟩,⟨Z2868,(R Z7449 u28 28),Z2868,Z2868⟩,Z4108⟩,⟨⟨Z1031,Z5278,Z1031,Z1031⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u62 Z3176 62),(R Z7632 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩,Z4494⟩,⟨⟨(R (R Z1305 u90 90) u93 93),(R Z5468 u86 86),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 Z2326 109),Z7198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3566,Z7784,Z3566,Z3566⟩,Z4708⟩⟩,⟨⟨⟨(R Z378 u16 16),(R Z4889 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1617,Z5754,Z1617,Z1617⟩,⟨(R Z2679 u124 124),(R (R Z7374 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3878⟩,⟨⟨(R Z772 u80 80),Z5028,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1889,Z6304,Z1889,Z1889⟩,⟨Z2890,(R Z7482 u64 64),Z2890,Z2890⟩,Z4228⟩,⟨⟨Z1100,Z5309,Z1100,Z1100⟩,⟨(R u43 Z2222 43),Z6849,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3242,Z7665,Z3242,Z3242⟩,(R Z4536 u93 93)⟩,⟨⟨Z1371,(R (R Z5496 u86 86) u124 124),Z1371,Z1371⟩,⟨(R Z2457 u16 16),Z7263,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3618,(R Z7829 u64 64),Z3618,Z3618⟩,(R Z4746 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4792 u72 72),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5671,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2515 113),(R (R Z7311 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3713⟩,⟨⟨(R u43 Z531 43),Z4936,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1675 u80 80),Z5802,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R (R Z2782 u86 86) u126 126),Z7411,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(R Z4010 u72 72)⟩,⟨⟨(R Z962 u23 23),(R (R Z5211 u86 86) u93 93),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2044,Z6526,Z2044,Z2044⟩,⟨(R u43 Z3002 43),Z7571,(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R Z4324 u86 86)⟩,⟨⟨(R u87 Z1194 87),Z5383,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2246 43),Z7073,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,(R Z7704 u64 64),Z3325,Z3325⟩,Z4598⟩⟩,⟨⟨⟨Z158,(R Z4839 u72 72),Z158,Z158⟩,⟨(R u26 Z1524 26),Z5704,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2551 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3769⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4963 u86 86) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1784,(R Z5854 u124 124),Z1784,Z1784⟩,⟨Z2843,Z7429,Z2843,Z2843⟩,Z4074⟩,⟨⟨Z1008,(R Z5258 u93 93),Z1008,Z1008⟩,⟨(R u102 Z2077 102),(R (R Z6771 u16 16) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7600,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨Z1220,(R Z5453 u86 86),Z1220,Z1220⟩,⟨(R u45 Z2306 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3462,(R Z7763 u28 28),Z3462,Z3462⟩,Z4677⟩⟩,⟨⟨⟨Z309,(R Z4859 u72 72),Z309,Z309⟩,⟨Z1585,(R Z5734 u93 93),Z1585,Z1585⟩,⟨(R u113 Z2617 113),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5011 u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1867,(R (R Z6244 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2877,Z7454,Z2877,Z2877⟩,(R Z4112 u124 124)⟩,⟨⟨Z1036,(R Z5282 u124 124),Z1036,Z1036⟩,⟨Z2175,Z6803,Z2175,Z2175⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7643 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩,(R Z4502 u124 124)⟩,⟨⟨(R u26 Z1315 26),(R Z5474 u86 86),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7217 u28 28),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3574,Z7788,Z3574,Z3574⟩,Z4720⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4894 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5758 u124 124),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2687 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3883⟩,⟨⟨Z776,Z5043,Z776,Z776⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6334,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2928 113),Z7489,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4238⟩,⟨⟨Z1108,(R Z5317 u86 86),Z1108,Z1108⟩,⟨(R u107 Z2226 107),(R Z6855 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3260,Z7673,Z3260,Z3260⟩,(R Z4550 u93 93)⟩,⟨⟨Z1388,(R Z5502 u86 86),Z1388,Z1388⟩,⟨Z2478,(R (R Z7295 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3633,(R Z7839 u64 64),Z3633,Z3633⟩,(R Z4768 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4796 u72 72) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5676,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u113 Z2519 113),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3722⟩,⟨⟨(R u107 Z548 107),Z4943,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5808 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2810 u23 23),Z7417,(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u87 Z980 87),(R Z5216 u86 86),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2049,Z6578,Z2049,Z2049⟩,⟨(R u43 Z3015 43),Z7575,(R u43 Z3015 43),(R u43 Z3015 43)⟩,(R Z4329 u86 86)⟩,⟨⟨(R u87 Z1198 87),Z5404,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2250 43),Z7103,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3339,(R Z7733 u28 28),Z3339,Z3339⟩,(R Z4612 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4844 u72 72),Z163,Z163⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5711 u93 93),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2555 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩,⟨⟨Z605,Z4996,Z605,Z605⟩,⟨(R u107 Z1827 107),(R Z5863 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2850,(R Z7433 u64 64),Z2850,Z2850⟩,Z4082⟩,⟨⟨Z1021,(R (R Z5265 u93 93) u124 124),Z1021,Z1021⟩,⟨Z2083,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2083,Z2083⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7604 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩,(R Z4472 u93 93)⟩,⟨⟨(R u87 Z1236 87),(R (R Z5458 u86 86) u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 Z2310 45),(R (R Z7179 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3467,Z7772,Z3467,Z3467⟩,(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z4864 u72 72),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1603 87),(R (R Z5740 u93 93) u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2646,(R (R Z7363 u16 16) u80 80),Z2646,Z2646⟩,Z3864⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5017,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1879,(R (R Z6258 u16 16) u80 80),Z1879,Z1879⟩,⟨Z2882,Z7459,Z2882,Z2882⟩,Z4206⟩,⟨⟨Z1040,(R Z5295 u124 124),Z1040,Z1040⟩,⟨(R Z2203 u110 110),(R Z6817 u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3232 u64 64),Z7652,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4514 u93 93)⟩,⟨⟨(R u26 Z1325 26),(R (R Z5478 u86 86) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7236,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3591,Z7792,Z3591,Z3591⟩,(R Z4735 u72 72)⟩⟩,⟨⟨⟨(R u26 Z469 26),(R Z4900 u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5771 u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2712 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3954⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5048 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 (R u70 Z1982 70) 102),Z6356,(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨(R u62 Z2958 62),(R Z7522 u28 28),(R u62 Z2958 62),(R u62 Z2958 62)⟩,Z4250⟩,⟨⟨(R u87 Z1176 87),(R (R Z5324 u86 86) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2232 107),Z6875,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3298,Z7678,Z3298,Z3298⟩,Z4562⟩,⟨⟨Z1394,(R Z5653 u93 93),Z1394,Z1394⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7299 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3653,Z7846,Z3653,Z3653⟩,(R Z4774 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4803 u72 72) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1477,(R Z5690 u124 124),Z1477,Z1477⟩,⟨(R u49 Z2526 49),(R (R Z7326 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3758⟩,⟨⟨(R u107 Z557 107),(R Z4954 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1731,(R Z5815 u124 124),Z1731,Z1731⟩,⟨(R u87 Z2822 87),Z7421,(R u87 Z2822 87),(R u87 Z2822 87)⟩,(R (R Z4039 u72 72) u124 124)⟩,⟨⟨Z992,(R Z5221 u86 86),Z992,Z992⟩,⟨Z2057,(R Z6598 u64 64),Z2057,Z2057⟩,⟨(R u107 Z3037 107),Z7584,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4334 u86 86)⟩,⟨⟨Z1212,(R Z5416 u124 124),Z1212,Z1212⟩,⟨(R u107 Z2270 107),(R Z7144 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3397,(R Z7738 u28 28),Z3397,Z3397⟩,Z4652⟩⟩,⟨⟨⟨Z187,(R (R Z4849 u72 72) u93 93),Z187,Z187⟩,⟨Z1572,(R Z5718 u93 93),Z1572,Z1572⟩,⟨Z2574,(R (R Z7345 u16 16) u80 80),Z2574,Z2574⟩,Z3825⟩,⟨⟨(R Z613 u80 80),Z5001,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1847,Z5976,Z1847,Z1847⟩,⟨Z2859,Z7442,Z2859,Z2859⟩,Z4096⟩,⟨⟨Z1027,Z5271,Z1027,Z1027⟩,⟨Z2092,Z6784,Z2092,Z2092⟩,⟨(R u45 Z3121 45),(R Z7622 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩,Z4478⟩,⟨⟨Z1296,(R (R Z5463 u86 86) u93 93),Z1296,Z1296⟩,⟨(R u109 Z2321 109),Z7190,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3506,Z7777,Z3506,Z3506⟩,Z4696⟩⟩,⟨⟨⟨Z372,(R Z4872 u72 72),Z372,Z372⟩,⟨(R u87 Z1607 87),(R Z5746 u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2673,(R (R Z7367 u16 16) u80 80),Z2673,Z2673⟩,Z3874⟩,⟨⟨(R Z747 u16 16),Z5023,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,⟨Z2886,Z7475,Z2886,Z2886⟩,Z4214⟩,⟨⟨(R (R (R Z1093 u69 69) u86 86) u93 93),(R Z5300 u124 124),(R (R (R Z1093 u69 69) u86 86) u93 93),(R (R (R Z1093 u69 69) u86 86) u93 93)⟩,⟨(R u43 Z2212 43),Z6824,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3237,Z7656,Z3237,Z3237⟩,(R Z4528 u93 93)⟩,⟨⟨(R (R u26 Z1330 26) u28 28),(R (R Z5491 u86 86) u124 124),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7247 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3613,Z7804,Z3613,Z3613⟩,(R Z4741 u72 72)⟩⟩,⟨⟨⟨(R u78 Z492 78),Z4925,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1658,Z5779,Z1658,Z1658⟩,⟨(R u113 Z2725 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u26 Z894 26),(R Z5193 u86 86),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2006,Z6416,Z2006,Z2006⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7538 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩,(R Z4270 u93 93)⟩,⟨⟨(R u87 Z1180 87),(R Z5368 u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2238 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7684 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩,Z4570⟩,⟨⟨Z1409,(R Z5659 u93 93),Z1409,Z1409⟩,⟨(R u113 Z2507 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680,(R Z4780 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4788 u72 72) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1447,Z5666,Z1447,Z1447⟩,⟨(R u113 Z2512 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨(R u43 Z519 43),Z4932,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1669,Z5797,Z1669,Z1669⟩,⟨(R Z2757 u38 38),Z7406,(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R Z4004 u72 72)⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z5205 u124 124),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z2022,Z6470,Z2022,Z2022⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7568 u28 28),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,Z4296⟩,⟨⟨(R u87 Z1188 87),Z5378,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2243 43),(R (R Z7066 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7697,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩,(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4810 u72 72) u86 86) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1520 26),Z5698,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2532 49),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3763⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4960 u86 86),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u102 Z1768 102),(R Z5847 u124 124),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2834,Z7426,Z2834,Z2834⟩,Z4056⟩,⟨⟨Z1001,Z5254,Z1001,Z1001⟩,⟨Z2068,(R (R Z6767 u16 16) u80 80),Z2068,Z2068⟩,⟨(R Z3047 u124 124),(R (R Z7596 u28 28) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4350 u86 86)⟩,⟨⟨Z1217,(R Z5448 u86 86),Z1217,Z1217⟩,⟨(R u45 Z2299 45),Z7165,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3437,(R Z7759 u28 28),Z3437,Z3437⟩,Z4670⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4855 u72 72) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1579,(R Z5724 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2604 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3831⟩,⟨⟨(R u45 Z631 45),(R Z5007 u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1858,(R (R Z6234 u16 16) u80 80),Z1858,Z1858⟩,⟨Z2873,(R Z7451 u28 28),Z2873,Z2873⟩,(R Z4109 u124 124)⟩,⟨⟨Z1032,Z5279,Z1032,Z1032⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6794,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7634,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩,Z4496⟩,⟨⟨(R u26 Z1312 26),(R Z5469 u86 86),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 Z2327 109),Z7200,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3569,Z7785,Z3569,Z3569⟩,(R Z4710 u124 124)⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),(R Z4890 u72 72),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u87 Z1618 87),Z5755,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2680 u124 124),(R (R Z7375 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3880⟩,⟨⟨(R Z773 u80 80),Z5038,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1890,Z6314,Z1890,Z1890⟩,⟨Z2892,Z7484,Z2892,Z2892⟩,Z4232⟩,⟨⟨Z1102,(R Z5311 u124 124),Z1102,Z1102⟩,⟨(R u43 Z2223 43),Z6850,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3244,Z7667,Z3244,Z3244⟩,(R Z4540 u93 93)⟩,⟨⟨(R Z1381 u28 28),(R Z5498 u86 86),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7264 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3619,Z7833,Z3619,Z3619⟩,(R Z4747 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4793 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5673,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u113 Z2516 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩,⟨⟨(R u107 Z542 107),(R Z4937 u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1676 u80 80),Z5803,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2787,Z7412,Z2787,Z2787⟩,(R Z4012 u72 72)⟩,⟨⟨(R u87 Z967 87),(R Z5212 u86 86),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2046,(R Z6533 u28 28),Z2046,Z2046⟩,⟨(R u43 Z3005 43),Z7572,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4325 u86 86) u93 93)⟩,⟨⟨(R u87 Z1195 87),Z5384,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2247 43),Z7078,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3327,Z7708,Z3327,Z3327⟩,Z4600⟩⟩,⟨⟨⟨Z159,(R Z4840 u72 72),Z159,Z159⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5706 u124 124),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2552 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3773⟩,⟨⟨Z593,(R Z4965 u86 86),Z593,Z593⟩,⟨(R u43 Z1789 43),(R Z5857 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2844,Z7430,Z2844,Z2844⟩,Z4076⟩,⟨⟨Z1016,(R Z5259 u93 93),Z1016,Z1016⟩,⟨(R u102 Z2078 102),(R (R Z6773 u16 16) u80 80),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7601,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩,(R Z4366 u86 86)⟩,⟨⟨Z1221,(R (R Z5454 u86 86) u93 93),Z1221,Z1221⟩,⟨(R u45 Z2307 45),(R (R Z7175 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3463,(R Z7764 u28 28),Z3463,Z3463⟩,Z4679⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4861 u72 72),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1588,(R (R Z5735 u93 93) u124 124),Z1588,Z1588⟩,⟨Z2628,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2628,Z2628⟩,Z3861⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5012,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1869,(R (R Z6246 u16 16) u80 80),Z1869,Z1869⟩,⟨Z2879,Z7455,Z2879,Z2879⟩,Z4118⟩,⟨⟨Z1037,Z5284,Z1037,Z1037⟩,⟨Z2176,Z6806,Z2176,Z2176⟩,⟨(R u62 Z3183 62),(R Z7647 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R Z4504 u124 124)⟩,⟨⟨(R u26 Z1316 26),(R Z5475 u86 86),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7223,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3575,Z7789,Z3575,Z3575⟩,(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z4895 u72 72) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5760,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2688 49),(R (R Z7384 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5044 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 (R u70 Z1973 70) 102),Z6342,(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R u113 Z2937 113),Z7492,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4240⟩,⟨⟨Z1110,(R Z5321 u86 86),Z1110,Z1110⟩,⟨(R u107 Z2228 107),Z6859,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3261,Z7674,Z3261,Z3261⟩,(R Z4552 u93 93)⟩,⟨⟨Z1390,(R (R Z5503 u86 86) u124 124),Z1390,Z1390⟩,⟨(R Z2482 u110 110),(R (R Z7296 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3639,Z7843,Z3639,Z3639⟩,(R (R Z4769 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4798 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1467,(R Z5677 u124 124),Z1467,Z1467⟩,⟨(R u113 Z2521 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩,⟨⟨(R u107 Z551 107),Z4946,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5810,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2815,Z7418,Z2815,Z2815⟩,(R Z4036 u72 72)⟩,⟨⟨Z986,(R Z5217 u86 86),Z986,Z986⟩,⟨Z2054,Z6586,Z2054,Z2054⟩,⟨(R u43 Z3016 43),Z7576,(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4330 u86 86)⟩,⟨⟨(R u87 Z1199 87),Z5408,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2251 43),(R (R Z7136 u28 28) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3359,(R Z7734 u28 28),Z3359,Z3359⟩,Z4617⟩⟩,⟨⟨⟨Z175,(R Z4845 u72 72),Z175,Z175⟩,⟨(R u62 Z1534 62),(R Z5713 u93 93),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2556 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3800⟩,⟨⟨Z606,Z4997,Z606,Z606⟩,⟨(R u107 Z1828 107),Z5865,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2852,(R Z7434 u28 28),Z2852,Z2852⟩,Z4084⟩,⟨⟨Z1022,(R Z5267 u93 93),Z1022,Z1022⟩,⟨(R u102 Z2086 102),Z6779,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7608,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩,Z4474⟩,⟨⟨(R (R Z1253 u72 72) u86 86),(R (R Z5459 u86 86) u93 93),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u45 Z2311 45),(R (R Z7186 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3496,Z7774,Z3496,Z3496⟩,Z4690⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4865 u72 72) u124 124),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1604,(R Z5742 u93 93),Z1604,Z1604⟩,⟨Z2647,(R (R Z7364 u16 16) u80 80),Z2647,Z2647⟩,Z3866⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z5018 u124 124),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1880,(R (R Z6265 u16 16) u80 80),Z1880,Z1880⟩,⟨Z2883,(R Z7460 u64 64),Z2883,Z2883⟩,Z4208⟩,⟨⟨Z1041,Z5297,Z1041,Z1041⟩,⟨(R Z2204 u110 110),Z6820,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3234 u64 64),Z7653,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4516 u93 93)⟩,⟨⟨(R u26 Z1326 26),(R Z5480 u86 86),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7238 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3593,(R Z7793 u64 64),Z3593,Z3593⟩,(R (R Z4736 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u26 Z475 26),(R (R Z4902 u72 72) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1652,Z5773,Z1652,Z1652⟩,⟨(R u113 Z2713 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z3974 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5051 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 (R u70 Z1985 70) 102),Z6384,(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R Z7530 u28 28) u64 64),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩,Z4252⟩,⟨⟨(R u87 Z1177 87),(R Z5326 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2233 107),Z6876,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3299,Z7679,Z3299,Z3299⟩,Z4564⟩,⟨⟨Z1395,(R Z5654 u93 93),Z1395,Z1395⟩,⟨(R Z2486 u80 80),(R (R Z7300 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3654,(R Z7848 u64 64),Z3654,Z3654⟩,(R Z4775 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4804 u72 72) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1489,Z5693,Z1489,Z1489⟩,⟨(R u49 Z2527 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3759⟩,⟨⟨(R u107 Z558 107),(R (R Z4955 u86 86) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1745,Z5839,Z1745,Z1745⟩,⟨(R u87 Z2823 87),(R Z7422 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨Z993,(R Z5247 u93 93),Z993,Z993⟩,⟨Z2058,(R Z6698 u64 64),Z2058,Z2058⟩,⟨(R u107 Z3041 107),Z7586,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4336 u86 86)⟩,⟨⟨Z1213,(R (R Z5443 u86 86) u93 93),Z1213,Z1213⟩,⟨(R u107 Z2272 107),Z7148,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3399,(R Z7739 u28 28),Z3399,Z3399⟩,Z4656⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z4850 u72 72) u93 93),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1573,(R Z5719 u93 93),Z1573,Z1573⟩,⟨(R u49 Z2576 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3826⟩,⟨⟨(R Z614 u80 80),(R Z5002 u93 93),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1849,Z5984,Z1849,Z1849⟩,⟨(R Z2864 u64 64),(R Z7443 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4100⟩,⟨⟨Z1028,Z5273,Z1028,Z1028⟩,⟨(R Z2100 u72 72),Z6788,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u109 Z3143 109),Z7623,(R u109 Z3143 109),(R u109 Z3143 109)⟩,Z4479⟩,⟨⟨(R (R Z1301 u90 90) u93 93),(R Z5464 u86 86),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 Z2323 109),Z7191,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3521,(R Z7781 u64 64),Z3521,Z3521⟩,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z4873 u72 72) u124 124),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1608,(R (R Z5747 u93 93) u124 124),Z1608,Z1608⟩,⟨(R Z2675 u124 124),(R (R Z7368 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3875⟩,⟨⟨(R Z748 u16 16),Z5024,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1886,Z6298,Z1886,Z1886⟩,⟨Z2887,(R Z7478 u64 64),Z2887,Z2887⟩,Z4216⟩,⟨⟨Z1096,Z5302,Z1096,Z1096⟩,⟨(R u43 Z2213 43),(R Z6828 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3238,Z7657,Z3238,Z3238⟩,(R Z4530 u93 93)⟩,⟨⟨(R (R u26 Z1331 26) u28 28),(R Z5493 u86 86),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7248 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3614,Z7812,Z3614,Z3614⟩,(R Z4742 u72 72)⟩⟩,⟨⟨⟨(R u78 Z498 78),(R Z4926 u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1660,(R Z5783 u124 124),Z1660,Z1660⟩,⟨(R u113 Z2726 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z3986 u72 72)⟩,⟨⟨Z906,(R Z5197 u93 93),Z906,Z906⟩,⟨Z2017,Z6434,Z2017,Z2017⟩,⟨(R (R Z2993 u124 124) u126 126),Z7542,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,Z4276⟩,⟨⟨(R u87 Z1181 87),(R Z5372 u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2239 107),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7687 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩,Z4572⟩,⟨⟨Z1411,(R (R Z5660 u93 93) u124 124),Z1411,Z1411⟩,⟨(R u113 Z2508 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3683,(R (R Z4781 u72 72) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23457 ok23457)
