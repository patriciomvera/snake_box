import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 134153036005396) (lf 57349)) (node (lf 8191210140077751713934) (lf 756683910691487760) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 9297996775047603634216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 122606552743972) (lf 1925351) (lf 1925351))) (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 801730897383931940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 102264782405656) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082829) (lf 116561655005256) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 1062965522482430002) (lf 15906726059) (lf 15906726059))) (node (node (lf 43431850270731) (lf 1335324) (lf 1098976173398360114) (lf 43431850270731)) (node (lf 29140480991253) (lf 98967589650460) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858284177) (lf 9298167925027583557696) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662517) (lf 1071931485487005704) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509573) (lf 864793387331960867) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115557187765) (lf 11544018974) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810643) (lf 950350790370050062) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 1062926485121531916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3408193) (lf 1071946882005975076) (lf 1597575)) (node (lf 303139) (lf 837748703984304144) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 954855488435683368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 1098994318561935396) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3441009) (lf 936839987327270950) (lf 92919001391241)) (node (lf 1400875) (lf 7600896311467144855576) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 837768495193604148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 116011228954686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 711647915559436422) (lf 13087522846) (lf 1044939574134423608) (lf 711647915559436422)) (node (lf 1098981675319574692) (lf 918833285130780700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728659) (lf 1008922873220038740) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 8560036922513145774088) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 107215269642304) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 7527082316872943042590) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 1062972117136277518) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 103363622862862) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 103366039699506) (lf 4630814725)) (node (lf 125905692598437) (lf 864774695634042904) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035269) (lf 98967590256692) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 1071972720931880998) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3416479) (lf 1062947375842476080) (lf 9597722763)) (node (lf 130303739125901) (lf 7822347312344609701912) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 7527136375461634375738) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040902862) (lf 1071972722542493758) (lf 16040902862) (lf 16040902862))) (node (node (lf 44533509398537) (lf 1134999473395925027) (lf 1044942878306795588) (lf 44533509398537)) (node (lf 4362543145) (lf 1008911876090232860) (lf 4362543145) (lf 4362543145)) (node (lf 778263) (lf 116011094310920) (lf 778263) (lf 778263)) (node (lf 2072701) (lf 882808890184990728) (lf 2072701) (lf 2072701))) (node (node (lf 1946378259) (lf 774702708455309328) (lf 1946378259) (lf 1946378259)) (node (lf 35738356228145) (lf 9298059819944828796958) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 129756532932628) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 104464342564884) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 1098982773421408318) (lf 10134610055)) (node (lf 1035920284480454790) (lf 711652312464211992) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 12080627764) (lf 13758980235) (lf 13758980235)) (node (lf 7047274537) (lf 1098994318964588586) (lf 7047274537) (lf 7047274537))) (node (node (lf 9887797112474236461066) (lf 878304191582781456) (lf 882809985133166640) (lf 9887797112474236461066)) (node (lf 1466419) (lf 954849988058529820) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 7822320312737077985344) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255348851) (lf 5239505895649074839560) (lf 8255348851) (lf 8255348851))) (node (node (lf 936828446616682632) (lf 13423370312) (lf 8781587035567761784900) (lf 936828446616682632)) (node (lf 103916399648939) (lf 1008922871206674460) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 122604942131212) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 7674485122781442850828) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 102265856147496) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 14966816928) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 129749620228116) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 1098992666072973332) (lf 155655)) (node (lf 106113677910161) (lf 98965710602256) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 8265006128515753967656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 116011094540324) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869320014209028) (lf 3162467) (lf 936838887815708708) (lf 79791760605869320014209028)) (node (lf 57728186064937) (lf 113259898847256) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510062301381) (lf 123158993305676) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 14966816824) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961376916589078724614) (lf 109964249595932) (lf 8707908135768241799218) (lf 9961376916589078724614)) (node (lf 64325255864357) (lf 12482723868) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 8265060189303468556360) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549813) (lf 103364831543304) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 98966650126366) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827019) (lf 950357387439915022) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 882808890453426188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3522881) (lf 936839992696242214) (lf 1597587)) (node (lf 1351843) (lf 9298023783451228373008) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 12483657786) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 116009617260582) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 3539313) (lf 1044926379994841126) (lf 6198790635083801870468)) (node (lf 10994736881380117200906) (lf 7527136356769936703512) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 864790092957876276) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 116012436914256) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 927828394321764486) (lf 918841536971112478) (lf 1044949469739221048) (lf 927828394321764486)) (node (lf 7986421811) (lf 1135006070465789980) (lf 7986421811) (lf 7986421811)) (node (lf 102762089264516544363790356) (lf 116007603699720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 855758700152225800) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988180) (lf 1008918479804039244) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341791) (lf 7379535385880762466334) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 116009482878996) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 1062952875682791438) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 127554087092280) (lf 11074117765)) (node (lf 125906229502117) (lf 954846689523630104) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 954875282731991116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 116009885696042) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403045515) (lf 3539325) (lf 104457765847088) (lf 10403045515)) (node (lf 130304812884109) (lf 954846692342661144) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 9298023806540972556346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976881) (lf 1098994320709419076) (lf 7449976881) (lf 7449976881))) (node (node (lf 10035389090457605734408) (lf 1597612) (lf 1062963873886077008) (lf 10035389090457605734408)) (node (lf 35737953542169) (lf 1008916274136809500) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 950373879711924232) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1711436586065690716) (lf 1071960074534895624) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10671579283) (lf 711647907975233552) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 7822347315643144585246) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 116009483894820) (lf 1843423) (lf 1843423)) (node (lf 3440927) (lf 801730896981164052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 1071984265401319528) (lf 13356032135)) (node (lf 31338833174565) (lf 7527028270378879615000) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 116560715481146) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 14966816816) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787531) (lf 107212048416784) (lf 936856480001851440) (lf 112709673787531)) (node (lf 92487031319405306755432466) (lf 11274616860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 7600977398250670227520) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 7010393326728413020168) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 15033172003) (lf 8781713156148537688168) (lf 1204243)) (node (lf 105015911276699) (lf 123153758814236) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 116011094343692) (lf 5973286937) (lf 5973286937)) (node (lf 2072801) (lf 1071933684510261260) (lf 2072801) (lf 2072801))) (node (node (lf 10551960982613777367054) (lf 7084261372214724771856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 113260972589096) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 122608701145156) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 103366038798356) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1071986461069115412) (lf 1106053)) (node (lf 123705863905425) (lf 112159850332176) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899528711) (lf 7822338313941447966760) (lf 4899528711) (lf 4899528711)) (node (lf 1990819) (lf 950367284521107492) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325703) (lf 3342691) (lf 1044938478649671716) (lf 92919001325703)) (node (lf 128104447402149) (lf 10201579544) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 138552290541646) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501035) (lf 116011630624824) (lf 8389501035) (lf 8389501035))) (node (node (lf 9961593097067773902854) (lf 116559171977244) (lf 9003074055346641010738) (lf 9961593097067773902854)) (node (lf 103915996995749) (lf 13825064988) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322190992) (lf 9298167929425630068808) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139104664461525) (lf 738665108900970504) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 204823) (lf 918839882200645667) (lf 204823) (lf 204823)) (node (lf 139100905971885) (lf 112160789856286) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056403) (lf 122608164126734) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 7674701295563557027852) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 103365502828586) (lf 1409359877)) (node (lf 1351717) (lf 900799098767605776) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 13825835086) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 1004407181648838694) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399558) (lf 3277173) (lf 8781505954281794551846) (lf 7379454317793767399558)) (node (lf 1053936882281627786) (lf 9298023787849274884120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 918833288486420532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735147) (lf 129757338894444) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175854093) (lf 1135014319085289502) (lf 1062977062656868408) (lf 26939175854093)) (node (lf 7986470951) (lf 918836583665713180) (lf 7986470951) (lf 7986470951)) (node (lf 134155184283858) (lf 950349690455752712) (lf 134155184283858) (lf 134155184283858)) (node (lf 8523833451) (lf 801715504221143048) (lf 8523833451) (lf 8523833451))) (node (node (lf 88520954929289) (lf 1008922871206674499) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691405471) (lf 7379562407478526738462) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369885) (lf 14160363540) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 8781587005880947834894) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 104466222415934) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 6198817661073102192664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249731208) (lf 102266661453876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257863) (lf 950367284923760682) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 130849266139184) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 94568603435036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523156041) (lf 8265060181606887161914) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315726417) (lf 1062977069569114216) (lf 7315726417) (lf 7315726417))) (node (node (lf 88520417992841) (lf 13087637630) (lf 1071984267280367720) (lf 88520417992841)) (node (lf 34638576115755) (lf 954875276826345500) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 1062965519663857672) (lf 1827015) (lf 1827015)) (node (lf 16980598973) (lf 8707800026287440527368) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627467) (lf 837748699420655632) (lf 12550627467) (lf 12550627467)) (node (lf 12953575613) (lf 9298113863140357341214) (lf 12953575613) (lf 12953575613)) (node (lf 12986944728738600517712) (lf 116009886548010) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 1098968476816801812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 846768000416923684) (lf 40133315338247)) (node (lf 26940786663433) (lf 756688308737998872) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 109964048269376) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 129756532932656) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 878307490654584856) (lf 1071971067906097200) (lf 112711552835717)) (node (lf 1089973376486105250) (lf 900812289282998300) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 6510223433) (lf 918839885556187200) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 639585917098639368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 6862945487022662680606) (lf 102816351084699) (lf 102816351084699)) (node (lf 778315) (lf 1004417075508805644) (lf 778315) (lf 778315)) (node (lf 16913268928) (lf 87970325921804) (lf 16913268928) (lf 16913268928))) (node (node (lf 105014166282395) (lf 711647914417700880) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115943859833552900) (lf 11275321384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942147) (lf 130852622024787) (lf 942147) (lf 942147)) (node (lf 3178801) (lf 107756703383572) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 90170691354660) (lf 1597573)) (node (lf 1008894837821472912) (lf 9664708624) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512007) (lf 8265069178910537269288) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1044957720103157796) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3342701) (lf 8560145024297365651492) (lf 92918464454789)) (node (lf 127554691580068) (lf 8264952076524132401176) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886822541) (lf 14228111444) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 127558314950712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113809185431687) (lf 138551552344092) (lf 129754989428792) (lf 113809185431687)) (node (lf 103366241173668) (lf 1032220) (lf 103366241173668) (lf 103366241173668)) (node (lf 679955) (lf 927853681880711244) (lf 679955) (lf 679955)) (node (lf 2023543) (lf 747672308155727880) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 1135012671898681516) (lf 138549069316126) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056347) (lf 1004417075643023374) (lf 2056347) (lf 2056347)) (node (lf 3162383) (lf 87970460073998) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 127554087092272) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 94568200765464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 1409150) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1004417077253636134) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3187075) (lf 1062952877561839658) (lf 2885787659)) (node (lf 95119232770189) (lf 9298059816646293913624) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 9298167918430513791028) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407344877774) (lf 1004417078864248894) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 44533509398543) (lf 918841537642201128) (lf 1099008059235991608) (lf 44533509398543)) (node (lf 11437512784544167936022) (lf 900825483422728220) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 974937) (lf 116007603929096) (lf 974937) (lf 974937)) (node (lf 16980598971) (lf 855758700152291336) (lf 16980598971) (lf 16980598971))) (node (node (lf 87971199107208) (lf 1135030264486920288) (lf 87971199107208) (lf 87971199107208)) (node (lf 105565935583390) (lf 8265006123018195828766) (lf 105565935583390) (lf 105565935583390)) (node (lf 14832804045) (lf 116011227922452) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 10737811476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 130854501482606) (lf 9597689991)) (node (lf 127004935774343) (lf 7084261376612771282968) (lf 127004935774343) (lf 127004935774343)) (node (lf 7181295691) (lf 113261777895476) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 1044951123436044330) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 878285499884830736) (lf 114361826410544) (lf 15944059559941)) (node (lf 4362477609) (lf 864777994168942620) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 954865384040333370) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260479568) (lf 1071986467847127148) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114908697043081) (lf 12885426211) (lf 8781587032269226901566) (lf 114908697043081)) (node (lf 94905178124557991190806554) (lf 954876376337989660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 116009215295500) (lf 1630359) (lf 1630359)) (node (lf 16980353213) (lf 6124958620587021942796) (lf 16980353213) (lf 16980353213))) (node (node (lf 1279072873654468628) (lf 927820693310242832) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1597507) (lf 1134993975972691998) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 14161281080) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 97859890708500) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 103365099257892) (lf 22541666230281)) (node (lf 57727112241161) (lf 954857689203769368) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 123158187999296) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 950363986925699122) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 1008913529116033048) (lf 103366038847538) (lf 918828891447050372)) (node (lf 1482805) (lf 1008898681950502940) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 927847084810944576) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724904574675183108148) (lf 8781289765007005958152) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15944596496389) (lf 1008913530995081268) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029082) (lf 7822176178857304195102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 614427) (lf 116009215311886) (lf 614427) (lf 614427)) (node (lf 3252619) (lf 846767998806310924) (lf 3252619) (lf 3252619))) (node (node (lf 8191075032088930599054) (lf 7527028265980833103888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 810740300359565352) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 950350791846445092) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 130849266139156) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 1071964470836232212) (lf 90117)) (node (lf 88521357598865) (lf 11543904272) (lf 88521357598865) (lf 88521357598865)) (node (lf 7822338331541218279556) (lf 837761898123837480) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 950357388916310052) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 846774597486788644) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 105563317338136) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 138551887888456) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 1071972721737187378) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204103) (lf 548892) (lf 8707718984583891894322) (lf 17043571204103)) (node (lf 64324987412517) (lf 112161729380380) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573265) (lf 1008911878103760960) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664576181) (lf 1098953083653881864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 864793387533336634) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557187757) (lf 810742501530304542) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810635) (lf 1004393985898496014) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 801717703244398604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3440961) (lf 1098968479770247204) (lf 1204363)) (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9298167911833444024360) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 950352991003951142) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3457393) (lf 1044926379994775590) (lf 110511187435657)) (node (lf 1342104577679573002) (lf 7822257240352062128152) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707854109071898132620) (lf 7527136372163099492404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 122608298721342) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7600770206283894702214) (lf 878300893987373086) (lf 1062953972912341048) (lf 7600770206283894702214)) (node (lf 134153036538020) (lf 927840484519739420) (lf 134153036538020) (lf 134153036538020)) (node (lf 1744981) (lf 1135023662786642004) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 7674611221371986198536) (lf 2023657) (lf 2023657))) (node (node (lf 31337759285257) (lf 954873085252239432) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 9297969747952281223198) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 1071972719321268238) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 936826793187737614) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 12617777208) (lf 9463472261)) (node (lf 99517145063557) (lf 900803493189877784) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455598217) (lf 954865387127341114) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1098994318696153126) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3441021) (lf 1071954575231434800) (lf 10403029131)) (node (lf 103915460010125) (lf 9298086838244058185752) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 7600923351756606799930) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407344877774) (lf 1044951125180874820) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389073414974177288) (lf 1134999473396146216) (lf 1062957276816310340) (lf 10035389073414974177288)) (node (lf 4362543129) (lf 105561572507676) (lf 4362543129) (lf 4362543129)) (node (lf 974919) (lf 122608164077576) (lf 974919) (lf 974919)) (node (lf 14020088513050675347548) (lf 936852085713534984) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378251) (lf 83572547584016) (lf 1946378251) (lf 1946378251)) (node (lf 1441187619047669808) (lf 900806795349000222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 129757338238996) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 130852622024724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 1071964474192019524) (lf 11208351879)) (node (lf 126455045701766) (lf 92369177608216) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 105565599039546) (lf 15772278987) (lf 15772278987)) (node (lf 7047258185) (lf 116010422517808) (lf 7047258185) (lf 7047258185))) (node (node (lf 9887797112474035109892) (lf 878307490117713936) (lf 936853181466918960) (lf 9887797112474035109892)) (node (lf 3959857203) (lf 1008893184392282140) (lf 3959857203) (lf 3959857203)) (node (lf 5436465169) (lf 8265042170506912530496) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 720652915320127496) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233932) (lf 13691805772) (lf 8707908152260916215888) (lf 936836693155233932)) (node (lf 103916399648923) (lf 1135023662652096540) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 950357387305697292) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544365527102) (lf 8781289767206029213708) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960965571011592206) (lf 86871082516496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 116011228725310) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 130849266073620) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 1062977062656868372) (lf 155659)) (node (lf 123705863954577) (lf 102264245534736) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 864783495888109608) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 122608164306980) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3195235) (lf 1044925280483213348) (lf 84122371432583)) (node (lf 57727649128457) (lf 116558433779736) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 138552156323916) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 104459175182392) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593089371192508422) (lf 112161125400604) (lf 8781695112063214223410) (lf 9961593089371192508422)) (node (lf 64325255864341) (lf 12885426204) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 918844283602698312) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 936836692550746120) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910035) (lf 107214866989114) (lf 1677910035) (lf 1677910035)) (node (lf 139100906021037) (lf 102265185058846) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056415) (lf 116008006647822) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 936852085981970444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1062940782262845478) (lf 7158066364012550996100)) (node (lf 1368227) (lf 864770301748576272) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 12886310976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 116011094556710) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3178869) (lf 1071947978161717286) (lf 7379382255801213173892)) (node (lf 102815948431499) (lf 7600923333064909127704) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806735) (lf 9298059832039456702516) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 127557510332520) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394254614662) (lf 954870333990141982) (lf 1062963868517138488) (lf 927828394254614662)) (node (lf 4228325415) (lf 98964502642716) (lf 4228325415) (lf 4228325415)) (node (lf 102762974726248130400632852) (lf 122604673466376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523849851) (lf 882780298319101960) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054252196339615170568) (lf 1135019269370642508) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8523341883) (lf 7600896314765679738910) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 116009617113108) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 1098981672701820942) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 129753110380600) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 1008889885857382424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 936859236700815496) (lf 112161729790028) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214782563847118569510) (lf 116011094589482) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11476787339) (lf 3359103) (lf 114354578456624) (lf 11476787339)) (node (lf 846771849111306380) (lf 9298167903037351002136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092566125265038) (lf 864793391492759610) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449944145) (lf 1062965524495695952) (lf 7449944145) (lf 7449944145))) (node (node (lf 79724190736521) (lf 109962706092067) (lf 1071971073140834384) (lf 79724190736521)) (node (lf 35737953443865) (lf 1135017065582231580) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 1004417075240370184) (lf 1728711) (lf 1728711)) (node (lf 1711436585663037532) (lf 7674701293364533772296) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671579275) (lf 756683904920027152) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 9298086841542593069086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 122606553661476) (lf 1827023) (lf 1827023)) (node (lf 3473695) (lf 90163711868948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 1071986464424575084) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 123157785346106) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 122608297689136) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 107212584484888) (lf 1044942872669356080) (lf 112711552835723)) (node (lf 102816485367955) (lf 810740295393411100) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223437) (lf 7822338327135587500096) (lf 6510223437) (lf 6510223437)) (node (lf 16846315699) (lf 7674476113383164837896) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610995) (lf 138546921832476) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 122608164110348) (lf 761931) (lf 761931)) (node (lf 2072769) (lf 1098955282677137420) (lf 2072769) (lf 2072769))) (node (node (lf 86441664369572064459407374) (lf 7379409277394614468624) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 116559507521576) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 127557510103144) (lf 942183) (lf 942183)) (node (lf 3260715) (lf 1062947375842476052) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3326265) (lf 1099008059235991572) (lf 1138821)) (node (lf 123708011454617) (lf 116557896908816) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 8265060171711282511912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 950373881590972452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370119) (lf 3457383) (lf 1062952877159186468) (lf 110511187370119)) (node (lf 128104447402121) (lf 7084360455804573614104) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 13825458254) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 114354779979832) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365067) (lf 116561319460892) (lf 107764756545592) (lf 87420906365067)) (node (lf 134702859460787) (lf 14227767324) (lf 134702859460787) (lf 134702859460787)) (node (lf 1008921229322158224) (lf 1008916276150272072) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664461493) (lf 846766899026231304) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253975) (lf 918839888039215168) (lf 253975) (lf 253975)) (node (lf 1135012671898730676) (lf 113260301500446) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1728667) (lf 950363984509779982) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 8781587004781436207116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 10737877040) (lf 2483101701)) (node (lf 10773132748219717271556) (lf 918813497277120528) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99135754491495030974873608) (lf 14228488276) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676933) (lf 950367284655325222) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399556) (lf 3342709) (lf 801734195918815274) (lf 7379454317793767399556)) (node (lf 8633913990596238000266) (lf 864774699795087384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 7822347327737772490804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 130856045215854) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361898509) (lf 107212987940894) (lf 1071984262045827128) (lf 44531361898509)) (node (lf 11437512784544570687510) (lf 1008908577555300380) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 134154714497220) (lf 1004392885984198664) (lf 134154714497220) (lf 134154714497220)) (node (lf 8523833403) (lf 7674647250169005228040) (lf 8523833403) (lf 8523833403))) (node (node (lf 87971199107208) (lf 1008922877850550356) (lf 87971199107208) (lf 87971199107208)) (node (lf 105565935583390) (lf 7527136360068471586846) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101305045) (lf 116010422517780) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 8781695092272004923406) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 114361827065936) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 86871619387416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 105565196386356) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1004410480452206634) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3473791) (lf 134148203675696) (lf 1155085)) (node (lf 8707709974640019669132) (lf 10603446300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 9298077849736501100602) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726385) (lf 1062977070374420584) (lf 7315726385) (lf 7315726385))) (node (node (lf 114908697059465) (lf 12080930868) (lf 1071986466303623276) (lf 114908697059465)) (node (lf 11585104751532957909018) (lf 1008918473160097820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 1062972116733624328) (lf 2023647) (lf 2023647)) (node (lf 16980549869) (lf 8781587002582412951560) (lf 16980549869) (lf 16980549869))) (node (node (lf 837756402512576650) (lf 864770297587531792) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575585) (lf 954849990877544478) (lf 12953575585) (lf 12953575585)) (node (lf 12986944728738600517712) (lf 14161281072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 801734195516096532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666164743) (lf 3391835) (lf 8560036937906308562980) (lf 22541666164743)) (node (lf 57727649128487) (lf 11543969816) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 130856044576816) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 900827138058944536) (lf 1062977062656868400) (lf 774698310208405636)) (node (lf 1089970077883973778) (lf 918826688060915740) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750363153) (lf 7822347334334842257472) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329300565) (lf 846754804398145544) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 945853788618670227) (lf 1335422) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138001260109995) (lf 7084306415907579953182) (lf 138001260109995) (lf 138001260109995)) (node (lf 680011) (lf 1062972117002059788) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 103364831576076) (lf 3162371) (lf 3162371))) (node (node (lf 88521357582479) (lf 92368640737296) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747322053) (lf 6862999535715749363752) (lf 117111747322053) (lf 117111747322053)) (node (lf 942115) (lf 130856044986478) (lf 942115) (lf 942115)) (node (lf 3211569) (lf 114354578456596) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 103365100175396) (lf 1138823)) (node (lf 1008911880453079192) (lf 6862999522521609830416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503843527) (lf 9298086847040151207976) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 1062965521542905892) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3285391) (lf 9002947946860493013028) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 810731504266543128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629901) (lf 138553498501216) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 129756532932664) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124972175) (lf 13087260700) (lf 130854501072952) (lf 113810124972175)) (node (lf 1098981675319574692) (lf 837768490630152220) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1745107) (lf 1135019264740130892) (lf 1745107) (lf 1745107)) (node (lf 1040503) (lf 747672308692598792) (lf 1040503) (lf 1040503))) (node (node (lf 10671546515) (lf 1008911880586788928) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 10604232734) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1044951121556996110) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 87970460139534) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 129753110380592) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 10200776728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 837768498280611892) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1044951123167608870) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3219847) (lf 97860293378096) (lf 2885804043)) (node (lf 130303739125925) (lf 900803496814116888) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 1008905281033994292) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040935654) (lf 1044951124778221630) (lf 16040935654) (lf 16040935654))) (node (node (lf 26939175837705) (lf 954855490918711336) (lf 1062953978281427006) (lf 26939175837705)) (node (lf 4362543157) (lf 918839882200645660) (lf 4362543157) (lf 4362543157)) (node (lf 729111) (lf 950357387037261832) (lf 729111) (lf 729111)) (node (lf 16846315707) (lf 936823494652919816) (lf 16846315707) (lf 16846315707))) (node (node (lf 10738671752) (lf 123158389571680) (lf 10738671752) (lf 10738671752)) (node (lf 12886466718) (lf 9298023791147809767454) (lf 12886466718) (lf 12886466718)) (node (lf 16980353237) (lf 116011630624788) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 97867272699924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 134153036365940) (lf 10134560903)) (node (lf 92370185240710) (lf 7526983234382605828120) (lf 92370185240710) (lf 92370185240710)) (node (lf 99740291179273090748661770) (lf 116560312827956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 1044957720505810986) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 107212047613968) (lf 127555966140464) (lf 42333143965709)) (node (lf 3288670225) (lf 900806791724777500) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 1135009369135480890) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260282928) (lf 1071986468652433516) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114909770817677) (lf 12886237248) (lf 8781695118660283990078) (lf 114909770817677)) (node (lf 105016045559987) (lf 1008919572671741980) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 122606285062156) (lf 2023575) (lf 2023575)) (node (lf 139104664527037) (lf 639588116121894924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1279072873654468620) (lf 1008885487810871312) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 565315) (lf 11544100904) (lf 565315) (lf 565315)) (node (lf 15101304993) (lf 14966587448) (lf 15101304993) (lf 15101304993)) (node (lf 3326245) (lf 3758489620) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 1044925280483147812) (lf 40133852274697)) (node (lf 31339370061861) (lf 1008900884732313624) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947084) (lf 138551351017536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 950367285460631602) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 1135014318682636312) (lf 882803388063350834) (lf 918828891648401540)) (node (lf 31339638579237) (lf 1134999473395925020) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 8265096213702441074752) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724936101521842143284) (lf 801715503818244104) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 29139004497941) (lf 98964502642723) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 8264898036627138740254) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007643) (lf 122606285078542) (lf 1007643) (lf 1007643)) (node (lf 3285391) (lf 103363488645132) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104918) (lf 7600815242275805528080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 7084387486198430908456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1004393987374891044) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 134148203675668) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 1098986069003108372) (lf 155653)) (node (lf 106113677910169) (lf 900814493138354192) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 7527136365566029725736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 116009483042852) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 9002812838871671652388) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 109961363914776) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 13422805064) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1098994319501459506) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270727) (lf 1597468) (lf 9002893911361545863218) (lf 43431850270727)) (node (lf 64324987412501) (lf 11543756828) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 1135012667670364224) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549861) (lf 87970057420808) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 878307492936286266) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139101174472891) (lf 900814494077878302) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056413) (lf 950352989393338382) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 9002812825677532119052) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3473729) (lf 91270202982438) (lf 1335435)) (node (lf 352291) (lf 7527136352371890192400) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 1008898683964227624) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 116009617195046) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3482023) (lf 1062940778772693030) (lf 110512261177481)) (node (lf 1342130966965346338) (lf 8264979098121896673304) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854107422429315212) (lf 7600923348458071916596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 116011631607876) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 927820697673220230) (lf 878307491057238046) (lf 1071961172301299768) (lf 927820697673220230)) (node (lf 4228325427) (lf 954862082686615580) (lf 4228325427) (lf 4228325427)) (node (lf 64327135043605) (lf 1135030259856408672) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007273) (lf 74770549178376) (lf 2007273) (lf 2007273))) (node (node (lf 10330428896601853558792) (lf 1135017070347386952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 810734802801426462) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 1071979316391034894) (lf 6510321693) (lf 6510321693)) (node (lf 3522833) (lf 882808890587643918) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 104464342564920) (lf 11074084997)) (node (lf 125906229469349) (lf 918817891967795224) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595131529) (lf 102266125140026) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 116009885630506) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3473789) (lf 1098976173398310960) (lf 11476770955)) (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297862) (lf 7822284280641524072506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976937) (lf 1062965523690389572) (lf 7449976937) (lf 7449976937))) (node (node (lf 10035389090457605750796) (lf 1135014319756378152) (lf 1071964476071067716) (lf 10035389090457605750796)) (node (lf 3825541145) (lf 927851479636181020) (lf 3825541145) (lf 3825541145)) (node (lf 581655) (lf 1004407179635572744) (lf 581655) (lf 581655)) (node (lf 1711436586065756268) (lf 1044938476770623496) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3959660571) (lf 7084234350616960499728) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669808) (lf 9298077834343338311710) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 130856044576788) (lf 1040479) (lf 1040479)) (node (lf 3359007) (lf 134151156957204) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 1062963872007028816) (lf 13355835527)) (node (lf 1384489) (lf 6641584554839210524696) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 109963645616186) (lf 13893197963) (lf 13893197963)) (node (lf 7047028777) (lf 14160429104) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887797112474236461060) (lf 1008913528579162128) (lf 1044939574134423600) (lf 9887797112474236461060)) (node (lf 7717953587) (lf 1134993975837704220) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 9298059838636526469184) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 630578717843881992) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233928) (lf 13826023502) (lf 8781695128555888640080) (lf 936836693155233928)) (node (lf 138001394393267) (lf 116556688949276) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288969) (lf 116007872430092) (lf 6510288969) (lf 6510288969)) (node (lf 14093884494345342271550) (lf 801717702841499660) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777399830) (lf 6641539514444890226704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 109962437656616) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 122608298491966) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 134148203610132) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 1071984262045827092) (lf 548883)) (node (lf 123708011454623) (lf 105562780467216) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 9298059825442386935848) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 950363985986175012) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454791) (lf 3228003) (lf 1098968476816965668) (lf 92918464454791)) (node (lf 57728185999369) (lf 123155503644696) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 13691240524) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 116011227922488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593097067841052682) (lf 112163272884252) (lf 9003056040948131495986) (lf 9961593097067841052682)) (node (lf 64324987297813) (lf 13422362652) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322191048) (lf 7822347338732888768584) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547829) (lf 1071944681372106760) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080579607) (lf 900825489529700416) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138605) (lf 105563719991326) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826971) (lf 122605076414478) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 1062952875548573708) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1071947981517602854) (lf 1089541)) (node (lf 1400995) (lf 7527172381168909221904) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 13423181896) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 122608164323366) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3195253) (lf 1044938478783889446) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 7822284261949826400280) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 900818889976905780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 127558315638888) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 1071971067906097208) (lf 1187857)) (node (lf 7986470969) (lf 864793387331960860) (lf 7986470969) (lf 7986470969)) (node (lf 1098999269653364932) (lf 116009215262728) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 936823494652854280) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330573028832560988168) (lf 112163273293900) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216705567) (lf 9297996769550045495326) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 116009885581332) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 7674701296663068655630) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 130852622024760) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 1134990677302804504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044945627757707400) (lf 1008922876307046484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 122608164356138) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3383707) (lf 127550328602672) (lf 13624270987)) (node (lf 1062952877763674276) (lf 1008889887871205400) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092016033906830) (lf 9298059835337991585850) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449944113) (lf 1062972121565462608) (lf 7449944113) (lf 7449944113))) (node (node (lf 88520417992845) (lf 123158389948512) (lf 1098992670905106512) (lf 88520417992845)) (node (lf 11511056563710483300376) (lf 109959619084316) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2023635) (lf 1044951121154342920) (lf 2023635) (lf 2023635)) (node (lf 16980599029) (lf 7674728314962298044424) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550660251) (lf 9663905808) (lf 12550660251) (lf 12550660251)) (node (lf 175926222979120) (lf 927828393113272350) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826975) (lf 116009618112550) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 103365099159572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3424599) (lf 747687701318516772) (lf 1122313)) (node (lf 57727112241189) (lf 8264898033328603856920) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 138550948364346) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 116012436029488) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743109) (lf 878288798956634136) (lf 1044949469739221040) (lf 95117487743109)) (node (lf 133603213615283) (lf 837761893560287260) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 8265060184905422045248) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 720654014831771656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82814444134824463330082835) (lf 15033983072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015911211163) (lf 92369580261406) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 1004407179904008204) (lf 1007709) (lf 1007709)) (node (lf 16980385985) (lf 738678309214519308) (lf 16980385985) (lf 16980385985))) (node (node (lf 88521357615255) (lf 7526983229984559317008) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681079912863791333380) (lf 123156577386536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 129756533358700) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 1098976173398310932) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 747687708834709540) (lf 1204357)) (node (lf 123708011454609) (lf 123154966773776) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 9298077839840896450600) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 1004417077119418404) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111943) (lf 3244397) (lf 1098981674178215972) (lf 110512261111943)) (node (lf 128104447385737) (lf 7379508360984463310872) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629957) (lf 123159530176596) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 116012436029496) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431691) (lf 123156241842204) (lf 114361826410552) (lf 113809185431691)) (node (lf 134702322573477) (lf 15033171996) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 1135017065716875336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664330421) (lf 7674584199774221926408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893331) (lf 918841539252813888) (lf 10268893331) (lf 10268893331)) (node (lf 1135012671898730668) (lf 116558836432926) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2056395) (lf 1004407180038225934) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 103363622633486) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 12617777200) (lf 4630585349)) (node (lf 10773348927599102173218) (lf 711652306021744664) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99135754527527676485877768) (lf 15033794656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 1004410480183771174) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3252619) (lf 9002812842170206535722) (lf 1138699)) (node (lf 1053944578863022218) (lf 7822320290746845429784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644899552838074382) (lf 9298086853637220974644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 130856850522222) (lf 8523735119) (lf 8523735119))) (node (node (lf 26939175854089) (lf 13087604776) (lf 1099005860212703288) (lf 26939175854089)) (node (lf 11437512781245633052694) (lf 1135009369000722460) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 729171) (lf 950352988990685192) (lf 729171) (lf 729171)) (node (lf 16980599027) (lf 9002812823478508863496) (lf 16980599027) (lf 16980599027))) (node (node (lf 10738671766) (lf 1135023667417153620) (lf 10738671766) (lf 10738671766)) (node (lf 12886466746) (lf 7600923336363444011038) (lf 12886466746) (lf 12886466746)) (node (lf 15101305037) (lf 14160429076) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 90170691190804) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 127555966599272) (lf 4764803079)) (node (lf 1368103) (lf 6641539518842936737816) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 109963242962996) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 950373881993625642) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 3506559) (lf 104466221613104) (lf 15944059559947)) (node (lf 1062952877763625100) (lf 810734797835190300) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 918836587021303866) (lf 5436465229) (lf 5436465229)) (node (lf 7315529777) (lf 1071984268823871592) (lf 7315529777) (lf 7315529777))) (node (node (lf 114909770817679) (lf 13087703092) (lf 1099008064067895404) (lf 114909770817679)) (node (lf 11585104751532957843482) (lf 1135019264605519900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826967) (lf 1098994316682887176) (lf 1826967) (lf 1826967)) (node (lf 16980549821) (lf 9002947931467330224136) (lf 16980549821) (lf 16980549821))) (node (node (lf 1279038238836817932) (lf 900799095143366672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559201) (lf 9298167906335885885470) (lf 12953559201) (lf 12953559201)) (node (lf 1585320401457348696) (lf 14966587440) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 93462246801428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134925950983) (lf 3490139) (lf 801730896981262372) (lf 40134925950983)) (node (lf 31338833174537) (lf 810742501127651352) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 113262583201856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 116010422566962) (lf 7315742795) (lf 7315742795))) (node (node (lf 918813498284261508) (lf 918841536568459288) (lf 1071984262045827120) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 927833887449874460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436416017) (lf 8265069192104676802624) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 7010402333927667777544) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944596496403) (lf 1032259) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010609527555859234970) (lf 7527028273677414498334) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 679963) (lf 1098994316951322636) (lf 679963) (lf 679963)) (node (lf 3187075) (lf 936836692819181580) (lf 3187075) (lf 3187075))) (node (node (lf 105014166282383) (lf 6862945479326081286160) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840344261) (lf 8264952085320225423400) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 130856850292846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 127550328602644) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 855774099891798052) (lf 1204359)) (node (lf 1008911880453079184) (lf 810727106220032016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165191) (lf 927833890671411240) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 1071972720797663268) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325701) (lf 3375473) (lf 91263223595046) (lf 92919001325701)) (node (lf 127554691580040) (lf 7084387477402337886232) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707854109071898132676) (lf 15033417824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 130856044576824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124955787) (lf 878294296917508126) (lf 134153036005432) (lf 113810124955787)) (node (lf 134153036538034) (lf 864790088797028380) (lf 134153036538034) (lf 134153036538034)) (node (lf 1728707) (lf 9298167932724164952142) (lf 1728707) (lf 1728707)) (node (lf 2023667) (lf 846767998537875464) (lf 2023667) (lf 2023667))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 4362592315) (lf 6862999530218191224862) (lf 4362592315) (lf 4362592315)) (node (lf 1810525) (lf 1044957718626762766) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 936836692953399310) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 130852622024752) (lf 2483200005)) (node (lf 99517413531813) (lf 810731499300290584) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 918833291573428276) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 1062965521677123622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033287691) (lf 3375485) (lf 103366038798384) (lf 5033287691)) (node (lf 103915460059277) (lf 9298077831044803428376) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 1135006070600597556) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344877774) (lf 1062965523287736382) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 44531361882121) (lf 954870334661230632) (lf 1071961177536184382) (lf 44531361882121)) (node (lf 3825639465) (lf 927847081589604380) (lf 3825639465) (lf 3825639465)) (node (lf 680007) (lf 116007603994632) (lf 680007) (lf 680007)) (node (lf 16846250171) (lf 1044909887320424456) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 138549404876924) (lf 1269787) (lf 1269787)) (node (lf 12819316894) (lf 864777998329970718) (lf 12819316894) (lf 12819316894)) (node (lf 16980353229) (lf 127557509644308) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 10737877012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 882809991307231294) (lf 11208302727)) (node (lf 126455112851618) (lf 8264852997332330070040) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893214411) (lf 123157382692916) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1062965521945559082) (lf 1908841) (lf 1908841))) (node (node (lf 9887580933094851559428) (lf 878288798419763216) (lf 129754989428784) (lf 9887580933094851559428)) (node (lf 4362477585) (lf 918821190502694940) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 7527172407557188288576) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657385142991847472) (lf 1099008065611399276) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114909770817673) (lf 12885450816) (lf 9003056047545201262654) (lf 114909770817673)) (node (lf 105016045559979) (lf 1135020364117164060) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108007568218308758) (lf 1004392886252634124) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9335178535360133824700) (lf 846754804666581004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164980977407000588) (lf 1134986279256293392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 954857690277511208) (lf 581699) (lf 581699)) (node (lf 15101206689) (lf 12617777235) (lf 15101206689) (lf 15101206689)) (node (lf 3162407) (lf 12616859668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 1062939679261065252) (lf 40134926016521)) (node (lf 26940786647049) (lf 94568201568280) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114897932) (lf 12885934144) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 950373882530496562) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 107212585287704) (lf 1044932977064607794) (lf 1171471)) (node (lf 31339638579221) (lf 92367432777756) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858316945) (lf 9298113881832055013440) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549875) (lf 74770548949000) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190542357) (lf 98964502765620) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 9297915704756752678942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 950349690858405902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 882782497342357516) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843104910) (lf 8264898028930557345808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 7600896320263237877800) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 950352990869733412) (lf 1876163) (lf 1876163)) (node (lf 3227955) (lf 114361826410516) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 1071971067906097172) (lf 90119)) (node (lf 123705863954585) (lf 94567664697360) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 7822284270745919422504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 122606552809508) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209030) (lf 3539297) (lf 103365099323428) (lf 79791760605869320014209030)) (node (lf 31339370061833) (lf 112160387203096) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 116561923440716) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 14161510456) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 107215269134364) (lf 9002947954557074407474) (lf 43432789811215)) (node (lf 31339638464533) (lf 12080021532) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 7600977402648716738632) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549845) (lf 87970057486344) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371454885892) (lf 1008913531397734458) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399665325) (lf 94568604221470) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810587) (lf 122605076348942) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 1098955282677432332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3506497) (lf 103365234393126) (lf 1597579)) (node (lf 417827) (lf 8265006115321614434320) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 12081004596) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 950357389050527782) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3506545) (lf 9002812839971183280166) (lf 110512261243017)) (node (lf 1342130965958639626) (lf 837753102030815256) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898083468) (lf 8265006135112823734324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 122608701374532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 927828394321764490) (lf 900827138461597726) (lf 1098986069003108408) (lf 927828394321764490)) (node (lf 3825623079) (lf 1008905279020367900) (lf 3825623079) (lf 3825623079)) (node (lf 102762974726248130400632900) (lf 1004380791356112904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16510779624) (lf 103363220209672) (lf 16510779624) (lf 16510779624))) (node (node (lf 10330573011789929414664) (lf 109964250038344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 7084387480700872769566) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 14161281044) (lf 6241820749) (lf 6241820749)) (node (lf 3391763) (lf 936852086116188174) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 114359947362360) (lf 13221568645)) (node (lf 99517413499013) (lf 927825091356753944) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035209) (lf 109962706534472) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 950357389318963242) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3506557) (lf 12616925232) (lf 13624254603)) (node (lf 130303739076749) (lf 9298113859841822457880) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 8265006138411358617658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976913) (lf 1071972722945146948) (lf 7449976913) (lf 7449976913))) (node (node (lf 10035389090457605750792) (lf 107213659029544) (lf 1044949475376562256) (lf 10035389090457605750792)) (node (lf 35737953542185) (lf 954873077803057180) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 950367282642059272) (lf 974871) (lf 974871)) (node (lf 1711436586065756252) (lf 1062952875280138248) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3959676955) (lf 9297843639466133225488) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028280) (lf 918821193858514974) (lf 175926223028280) (lf 175926223028280)) (node (lf 778271) (lf 134154579509268) (lf 778271) (lf 778271)) (node (lf 3408159) (lf 90163174998036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 1062977066146562152) (lf 11208417415)) (node (lf 26940786663461) (lf 7084306412609045069848) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 113262180548666) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 14161510448) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743115) (lf 1135014318145765392) (lf 1071961172301299760) (lf 95117487743115)) (node (lf 7718002739) (lf 86869874556956) (lf 7718002739) (lf 7718002739)) (node (lf 5436448841) (lf 900825487046672448) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 846753704886501384) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155217544) (lf 14228676692) (lf 8781713142954398154832) (lf 936836693155217544)) (node (lf 105015911276715) (lf 1135030259721961500) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 122604942196748) (lf 6510288921) (lf 6510288921)) (node (lf 115457101795695841518534718) (lf 76969572204556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 6862900443329807499280) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 112161460944936) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 116011631378500) (lf 827459) (lf 827459)) (node (lf 3195179) (lf 97860293378068) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 1099005860212703252) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 109960827043856) (lf 106113677861009) (lf 106113677861009)) (node (lf 6912811079) (lf 900812292907139112) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 1004407181514620964) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3309923) (lf 936852087592583204) (lf 110510650499207)) (node (lf 92919941079177) (lf 138548666662936) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960662733) (lf 116562057658446) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 122608297689144) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067841052678) (lf 113260637044764) (lf 8781713126461723738162) (lf 9961593097067841052678)) (node (lf 11363446580124630417428) (lf 13690830876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 941365585509941392) (lf 8265069196502723313736) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443416757) (lf 6125057697579801018376) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910023) (lf 900827140743299136) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472885) (lf 109961766567966) (lf 139101174472885) (lf 139101174472885)) (node (lf 1728715) (lf 116011094360078) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 1071960074803331084) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3195205) (lf 93469226237994) (lf 872488965)) (node (lf 1466531) (lf 8265042144118633463824) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 13691617356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 950363986120392742) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 3228021) (lf 1062952877293404198) (lf 7379454317793297612932)) (node (lf 1053944578930204834) (lf 8265006119719660945432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100948774286038799349235726) (lf 9298077846437966217268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 129756533588076) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 1134996726899245086) (lf 1098992666072973368) (lf 9346855575561)) (node (lf 4228276263) (lf 900822184887795740) (lf 4228276263) (lf 4228276263)) (node (lf 120960574963908) (lf 122606285029384) (lf 120960574963908) (lf 120960574963908)) (node (lf 8523833459) (lf 1044909887320358920) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573028832560971784) (lf 1008922871206674467) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341855) (lf 837756400565698590) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 122606955347988) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 8781532962685419290638) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3440973) (lf 134151156957240) (lf 1105927)) (node (lf 8412490009117514285188) (lf 83571339657240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747592) (lf 116559776301140) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577798375) (lf 950363986388828202) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3408255) (lf 129749620293680) (lf 13624500363)) (node (lf 1062944631225090188) (lf 756691601501437980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 900822188511789114) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 1071972723750453328) (lf 7449747505) (lf 7449747505))) (node (node (lf 114908697059469) (lf 11544060030) (lf 1062977068025610344) (lf 114908697059469)) (node (lf 1531963) (lf 927853678659469340) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1044957718224109576) (lf 1728663) (lf 1728663)) (node (lf 16980599021) (lf 8560226073697495678984) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627475) (lf 810727101253779472) (lf 12550627475) (lf 12550627475)) (node (lf 106115691421857) (lf 8265096195010743402526) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843297) (lf 122606687879206) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 936838887815544852) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 747687701855387684) (lf 13745036271623)) (node (lf 31339370061863) (lf 9297915701458217795608) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388872717) (lf 12483280954) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 127557509644336) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552868493) (lf 13087473688) (lf 1062963868517138480) (lf 112711552868493)) (node (lf 837768498751226002) (lf 864783491727163420) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5436448785) (lf 9298077853035035983936) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 6124958618387998687240) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 138001528610987) (lf 6641584558137745408030) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 1004410478438940684) (lf 761883) (lf 761883)) (node (lf 1843393) (lf 87970325856268) (lf 1843393) (lf 1843393))) (node (node (lf 88521357615247) (lf 9297870661063897497616) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115941660810297348) (lf 138549740404776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876611) (lf 129757338665068) (lf 876611) (lf 876611)) (node (lf 3326251) (lf 12616925204) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 801730904363253796) (lf 1335429)) (node (lf 864779649745617040) (lf 138548129792016) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503794375) (lf 918826691416653864) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1044951123033391140) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3309933) (lf 7674701308757696561188) (lf 84122371432581)) (node (lf 92919873962120) (lf 7822230218754297856024) (lf 92919873962120) (lf 92919873962120)) (node (lf 121509793800333) (lf 138552693194836) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590604) (lf 127557509644344) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 87420906365063) (lf 123158389325852) (lf 127555966140472) (lf 87420906365063)) (node (lf 134702859460773) (lf 16912449564) (lf 134702859460773) (lf 134702859460773)) (node (lf 696403) (lf 8265069198701746569292) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 8560027915313891016712) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671562903) (lf 927847087293972544) (lf 10671562903) (lf 10671562903)) (node (lf 1135011022429913260) (lf 123155906297886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1663131) (lf 1004410478573158414) (lf 1663131) (lf 1663131)) (node (lf 3326221) (lf 738678309348737038) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 114359947362352) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 756688302966538264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485861384) (lf 16912842876) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 950373881725190182) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3449251) (lf 1098971775351849002) (lf 1006739467)) (node (lf 103915460059301) (lf 8265042148516679974936) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 8265096207105371308084) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438291535) (lf 134154580099188) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898505) (lf 900827139132686376) (lf 1071986461069115448) (lf 44531361898505)) (node (lf 11437512784544570589206) (lf 102263037575196) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 729159) (lf 1004396184519131144) (lf 729159) (lf 729159)) (node (lf 16980599019) (lf 103363220275208) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268885128) (lf 116561319805012) (lf 10268885128) (lf 10268885128)) (node (lf 105565935583390) (lf 7822284265248361283614) (lf 105565935583390) (lf 105565935583390)) (node (lf 16980386013) (lf 14161510420) (lf 16980386013) (lf 16980386013)) (node (lf 3522841) (lf 91270202834964) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 129754989854828) (lf 2617368583)) (node (lf 10847144904496058220550) (lf 6862900447727854010392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7181279307) (lf 112162266251316) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 1004417077522071594) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3539327) (lf 107764756545584) (lf 42333143932939)) (node (lf 35737416572945) (lf 837756396002066460) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 9298086856935755857978) (lf 44535523155985) (lf 44535523155985)) (node (lf 7047094321) (lf 1099005866588143720) (lf 7047094321) (lf 7047094321))) (node (node (lf 88520417976457) (lf 13087752250) (lf 7674728344649111994430) (lf 88520417976457)) (node (lf 11585104749883086422042) (lf 112158642372636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023623) (lf 116007872135180) (lf 2023623) (lf 2023623)) (node (lf 16980484285) (lf 720654015100207116) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478164980977407000588) (lf 918813493921284112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304800) (lf 1008893186406088734) (lf 106115624304800) (lf 106115624304800)) (node (lf 1585320401457348688) (lf 116010423418930) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260709) (lf 1098971775351734292) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271621) (lf 3539291) (lf 90163711967268) (lf 13745036271621)) (node (lf 57728185999399) (lf 918828892184739864) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 116561118134336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 116011094655026) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891648401546) (lf 954870333587488792) (lf 1071986461069115440) (lf 918828891648401546)) (node (lf 1089973376418857106) (lf 954855485616750620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223377) (lf 9298086860234290741312) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798452) (lf 7674485120582419595272) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46731190509587) (lf 1597566) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150620029098) (lf 7600815249972386922526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007691) (lf 116008006352910) (lf 1007691) (lf 1007691)) (node (lf 3227907) (lf 1062937482385784844) (lf 3227907) (lf 3227907))) (node (node (lf 105014032031887) (lf 7084306408210998558736) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 9297969753449839362088) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 134154579869812) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 129749620293652) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 882795697656070180) (lf 1335431)) (node (lf 1008911880453030032) (lf 7084387473004291375120) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503777927) (lf 9298113868637915480104) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 1071979317867429924) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 3408241) (lf 103365233475622) (lf 110511187370117)) (node (lf 127554691563656) (lf 7527109335172172431384) (lf 127554691563656) (lf 127554691563656)) (node (lf 8117504253868195217548) (lf 16912466044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 134154579509304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 10940039198) (lf 936853181466918968) (lf 113810124955783)) (node (lf 134152566751396) (lf 900818886352863260) (lf 134152566751396) (lf 134152566751396)) (node (lf 1990867) (lf 1008919574685155406) (lf 1990867) (lf 1990867)) (node (lf 2023655) (lf 7674593206973476683784) (lf 2023655) (lf 2023655))) (node (node (lf 711652314142883974) (lf 1135014321366990912) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356244511) (lf 7084360459103108497438) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 1062965520066510862) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 1071944681774759950) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 97867272749106) (lf 4630683653)) (node (lf 95119098552453) (lf 837753097467166744) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147913) (lf 1008905284121002036) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 1062972118746890278) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3391869) (lf 1044932977064558640) (lf 5033517067)) (node (lf 130304812884139) (lf 918817895323631640) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717255) (lf 7379562422871689527354) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040935630) (lf 1062972120357503038) (lf 16040935630) (lf 16040935630))) (node (node (lf 44533509398541) (lf 1008913530189774888) (lf 936856487249707076) (lf 44533509398541)) (node (lf 3825639449) (lf 954868679756480540) (lf 3825639449) (lf 3825639449)) (node (lf 974931) (lf 122604673761288) (lf 974931) (lf 974931)) (node (lf 1135045111048913082) (lf 1098953083654176776) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 2080612379) (lf 138551552360572) (lf 2080612379) (lf 2080612379)) (node (lf 1581121) (lf 7822320294045380313118) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 127558314950676) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3473693) (lf 12617777172) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 1071961175657136190) (lf 13355786375)) (node (lf 1035920284480454790) (lf 9297870665461944008728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 138550545711156) (lf 15772262603) (lf 15772262603)) (node (lf 7047274569) (lf 1071972721200316458) (lf 7047274569) (lf 7047274569))) (node (node (lf 9887797105876965343236) (lf 13087408144) (lf 130854501072944) (lf 9887797105876965343236)) (node (lf 1369129474381381648) (lf 927828389891653660) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6510223439) (lf 7600959383852160712768) (lf 6510223439) (lf 6510223439)) (node (lf 1657384043480219696) (lf 1099009165123027054) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 720655664502898824) (lf 13087801408) (lf 9003074061943710777406) (lf 720655664502898824)) (node (lf 138001528627387) (lf 113258154016796) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 950352989259120652) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529118) (lf 7010402336126691033100) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072873654419468) (lf 79173293146128) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 614467) (lf 98967321215016) (lf 614467) (lf 614467)) (node (lf 1013431976714698912) (lf 14161510560) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211559) (lf 127550328537108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 1098968476816900132) (lf 40134926082057)) (node (lf 57727649128485) (lf 98966247473176) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082885) (lf 112163608428616) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1044951123972915250) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204107) (lf 107212987154460) (lf 1062947375842525234) (lf 17043571204107)) (node (lf 64325255864371) (lf 1409052) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573321) (lf 954868682575216704) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662549) (lf 936823494652624904) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 107214464335924) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 756691607272882206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 1004392886386851854) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 936825693676109836) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843072142) (lf 9297915697060171284496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182341) (lf 8264979106917989695528) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 1004396186398179364) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 129754989428756) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p32090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e632b86ba81f70d6c7a140f781ee004c07d5237832e06da903c24b1e2a08849038232894f195c34384a704c548d634082aea4671d5c1ca4eff9e76092c78a83071dfd48c633c922c8fcf015c11087e704ae17842f48235244248b23f3c2210fba1f7c45c88bb0fa21f9c11a85e3245948be030855ca45b02ec153522b8b6614c2914c66f0e4d489e06582b0a44b0f6c23983f0a44711a406f5187a30e0482910d1e30fa120d643c8834893747fc3e84487890e126c2cd521f87b614941f7521d845e18043048263003a0bda90bc22f0036008c131860305ed481e1258f15007a3bfa8fdc6470cf2485a459c0b702620372355c6590ab9092e7a186ab049647ec1488f4f1e5a0b1490347818f0222ca125cf430496309c35591fb1e760a4418b83111e6648747a583d118561c9c2ad81b7068629ca90ec3251e75486e0e881cf005548660318262a42b013c01551fb9e3e3cec8fd83271e6547ee79d8f1f23f60cac7a551fba3f6092c90a8f42a42f08943ee87e504ae001c15352158622309a8fdd21523f645ba3c8c8bb0f214856355829d1e861aac11e822906b60bc430491f6a4231fa43bc91cea41f182435d47738ee6003a785c3bf1e1648360fa83b8a413018c158860104c547f609882dea3f3073c1bc51f78c9a1aea8f7c6350d49461e0fa8f0a8d131a242cd4895916a2252204c3e1093210227aac3db0c4614941f84f4d892a120c2cd46ab8d563d0a3fcc8b90ff11ede0d687838f061eda5eec595094522c61f0840880d301a42ae478f8c9a19c23bac89b11611aae8c38f551e5a08a46a48eff1e761aac02482c3049e476c3178f4d1e9e1494144853317b91aae8fb83111e663bfc8c38f55049608a477580370eea476c7a683db0c4614943bd83f108d21e3c2398f510c6a1a0412786ab00260e24159478f9dd61dd48ed8f4d230e3d5431191f71dfe149412583111e661b8c1148f23241a18d4127801123de02e48fb83111e66089c79d82290fca0a9c33c83271ea63c7c32b825e8ef71b8c419877b11621be23bad1f71dfe00dc1888f33230e3d54371822704960adc162824704920e347918f510cee02e430e82a70fca1dd43c788ab23f211a42398f4d07c2102429186f8a3f33cb406f82dd05b62f8a8fbcf2d2412461c7aa920b1e9a188c1ed8229049a094415b82c3058a00b47918eeb1ea23bfc11280b90cee11cc29282a707e21f9445c882ca3db018c12f51878c7208a48fb91ec8497092c8c39210a3ef47ec907518785f247dc11491f904a23bfc0248eeb005a092c9058f4d07b647f43118f43056e0b147918f51230e02e423982a723c647528fcc63523f1092e8fb82f90452093431a824aa427130c2ae48998f0222628ffc8b90fb947f61128f2323fe089c799822523fa3c8a8fccf511e5a18bc8fc520b8452013431d82508fc318741ed803b08e60fc437a869684973d4417c822923b6092c7a680490fc23baa8c3cf5105f208a433986771e4647fc8c3824aa3ef47dc799920b1e7548467a18f55058a483e7a88f2d0da61c947a7520d9e9a3bac7a887e1894211cc61747798ef21f82448c5f50f022242905c2fd1dfd47de8fb8efea41318bc31a8f4f240f1b4c7a851d7a3ae3c8a152c6770549481635192038cfa19fc2cd52018cf61aea8ffc2b71e8547f617c822923fa17e42fd8f4306c20bd401182b2a3fb0be41148253002600548eb82f50c120aca8fbc2f923ee47f47aa830b1e7547f611486390dce094c00a82f2a3f70b147a151f79e763cb41858f431eaa0b147a891f7052247e63698f4ea3ef1c9414e51f581720a8a8f9c7df23e322ec3f351ef8eea22ac37c51ed849a0c5c7a151eb8d020ac23ffc77b0ffd47a68f1878ea3cf0f84026863b080947961f0804d0c76101a8f1c8b90fc9478631185250df11fee45d87fa84c3013c13044a780360ac2250c4a70b06128244bc69701c6225c3cac8790f29477e3c991dd916a20c28edc229009a18ec12747d5916a1f528ecc621007a08ea8ebc3611e8547563c7882d01c6060c1f8488d8ef222342fa51d38d0e0ac28e8c5b30bbd1ab616486a98d5217e435651cf844a015c12b51cd919a1f12094c5490f9222dc4364127824e006c09451cb80a6190c12b51c98192471e066859aa38b032c34082b4a38719ec36151c18b92142c2ef51bf8b9246f628d855ca377172427d845d098d465e2e59196a37310e42ae51b78d0e1af28dad1b50dae1b5489851b5a19a1b4486751b3a3561ae28d8c73d0e76184a8d7d185040246b60e5802aa3571a14341859aa35321f48d3c8c110bd46962d5852903ae218445b87bca34716940eb85d323431eec8cfc8c110f9467623284cc8a83151c2a08760a337172c20a845d09f2131a8ccc5c909fe465e20a84caa32b10542e484ff098d464e39c875ca3233c6479282771e5d1b0634382b48d7f1b0430086bea31f1f1446687aea31b171c0e3873303ce462e3b091898f9a221446a4377838a0d4a1bac3770b320dd28c3c013056146160cd81c90401460e16e84ef01b605128c0c5c7037e45e28bfc6990d3a184a8bec1cd03f545ee19d839d05c60cca8bcc3a322e545de36586c7229d45d62e0855f0b3e17528b9c19303c945c62d084ed08ed45be7a98f510d923cb28b6c5c109ee159c2ec40c78ace1742061c0c3018e166a8b5c221046d) (ReplayFast.packedGroup 6 0xd048bc83a305b245ba976c34125d948ee0c1923aa6070fa42175301830607623bec00f10f21df297fc5a5037e4ab62e392aca5fb1c5497751d3845a474a97dc6290c254be61d383c6a5cf07448f5c4610b3545ce2e383af22e5465e3b4919690cb221443247a590561e9242ac8cd10a906be11691ea834b06bc29d81a4a32f2e048cb838925ce309a979c57b0ada0762978c53118994b9e61a8c2b17b60d1c97992e70b824bc453e52f783524bd69528822a5e716945ed83470b9a4bd477f82030b822f6c97983cd104e221444185d709ee280a97acbdb068e0e6c1e38827110a220c8ba8c330a63146c29852958a364a52775c51b1dd54bce16b8a029147229445152f182f614b60c892a887f30fe42965197987230ac8cb8b808a631c1c2985197a32e30d45ed834125e24b9e1d292e6a5e3173477f820317b60e9450182d721a9465e8cb8c34a57f158c95f5197839a2f6c1a09196a5df146c29852eb832e080c0da519787364b9c2d2839b17b64bbc97881f50b8a280c38d82d70796207c41392eb119a221461888cb11061d942eb92af0d5e133c8cb8c2ca5e32f6c50182d720694bbe0cb85cd040607e408d871b18624bac976c2d907954bae2e2881f119a232c35a8764a323428c1469190a5d3220c442882707994b9e9448a72866b064419a827903594b960be81d8a30f171c8c352e3a4a22082970c5b102f64acc96fd28503514b761d6918b8b8a462a92dc5c524b54b6e0e292b2a5b316ec3ae52d781b6075a96ac45d0b354af62e085a30e564af2969c7c1110a231a8c5d18b03c94b462c2858706f14b3e0f2916fa2de0f2a966cf5107914b2e05181b8a593025c045802a900f201c40bc8c1102d2016466880490d323344348548a58f15ec9304829905620a2962c8d310b3229442c52c38d2a036c23d52c180f606b295fc17d03514a862e383af25414af63b092690ba94aee1ce83c6a5730b8c1bb45d18aca13c42e852b78a3e166a061c0c300554ad63959260a56705ec0ec52b18a8a069a91ec07b034d0936317824c9e1706fc39583ad03b23c2c91e52838b9a4a0a950c72b254245ca957c56509e6174a941c3b122f914c62dd8530a4bb169492e47c5903e209c46688850f8a220c94181e4a457146c91552ada4ba063444381e50f9f20ac3e752ab8b6a14242ef4809916e2022954c5a50ace49740d492a790fe4a9645b87b2a5471c7c38e8612a54346249305187a30e079245fc8c1117e1d2294fc72b24b14a7640f8827119a22143e2888303ca15bc2ea5259874a49649324f519ea2232a94dc81f078922be45a88aea51317142d29288a4f349e43e2526d897a1af2299c51b0a651f363e6926d07914a6628d85b90a614a5e28d8530a52b0fcc296529389fa117424f52918b46170440f887b117a0f242eb86d50e914a3e22984a4a51b146c296528b910a220a944c56724e21752943c1c503b14a163dd87b09e3f06fc0c68f1f03c9463e8c781a88167063492740b18162004405952838a761752940c7010e1a184a93fc17d2477145c91d527d8e5a1d1a93dc33f066549de2e29276a4f3233443d523d8b8a48f293bc5d510f6233491ec7c5119648f293ac1cb022607e2920c5630a2e4902406c82b101949ce8ba9271878e49be441926d910a209a931c59f24c549ae395917524c249a643d9267919a232a932c5c50e360e943b0526382fe491a930c5c50e360ebc3b0525f8cce196a92ec5670ba9496e3b092599196233440f83c6a4af071c39685c703260b8c1d48353102e23043e381e4a48b1c6c1d29244a4ab10542275253a33e1d1a928c8c1117d493e2e3839f038e0792926c8c310c214aa925c87d22e949264328885118e1d1a7bbc0db0d2a3dda42fc85f1182210a430c8b710c1491e28b855f0a5646a48ba52458b8a1cac7a78761248722fc46088cea48314ac0d4923f90be23043d8523d83ca151c3b0523b8a56218445b87bd03b148761029219832e06d28cfd19f117d481e3778746a3f71bf43828612a3eb22143e651d7a34207623ddc8c10f7547461d19181230f0f1c8b7c7c51ea3233440f4f4f8e561d1a791c1bf23023c7e0ec8f158f8a3c2e46687b89dff065c8be4ef78b92474211bc041046d3bae2dc83f30a5d1f7604187dd11721e126a4c6870d751aae38f86aa8fcb1824306817105e91ed644287b4890f1fe43e840fb84961f9414b8eff1e763c54796827b01f63d2c1e08d491e8503ee3f28f1f01f63bfc90387d111723cec1258f151e5a09ec2438f2323f63d4c14b8bdb1dd63bdc3ee82211e163524166867b1e9e095c31f86ba9e9f3bac77b8f3b04963c54796827b0fca0a5c2438bdb01f63bfc9038f0b1a920b2c06087d311761fcc16f812d009e461a243ceeb090e3bda775c7e51e3e3bfc90387d111721f7479d824b1e2a3cb413d82210fce015c79182570c8e190c7a98f4f1a971a1c8fb47e581f63bfc90387d111721f94117824b1e2a088490e92171a960ad477b8f2324623d4c32b825d23ee0a7a6a5c063054a0a7c12d4d4997b62f7c1c68be2890f03ec11780cb238a1b048b740fb81f6475a152c653243103ee7a180fb1e963cb41258f151e760f041a7827b044235246a5836506c63bfc90387d10fa622e445d87e50fe647d415282df1dd63d440968487059203da903cf3b04963c54796827b240d)) (q (ReplayFast.packedGroup 6 0xdcc2cd538d87364e2e0e68200a713102c43453878f06235a8e9c0cb23a54de61d7937924c14e163779296a7071054263538183220cfc0d6537f881a12ba9bec04708054dee22f859aa6f323548fa81e8a6ef06340df81e2a35346a429353758b4a17540df937390f647340f152a7814a4a9a9b8d2690ba94a9e33792a6a6df469c43e85d4a6db0fa42948475109a218a9b5c529234e21f42e9485f8b4e0fa442f8528a6d3066c01553678e561d829b2c1ff26c707e40e683b4a6c34bcc3a3535f8d2a1b6a912c66f244a11329aec06d0861230e4618746a6b7197439353598c6e10129abc6af26ab11742625353881a12ca96ec73325b94d462bc84aea69f066c0b9534d8cae098a9a5c77d10dd03ee07d824b06354cf63168404a5671b1425652af8b6249f291fd23f034d4a7694e81aca553013431d8252a53b4a9443f85d8a4ff473443d85d8a48f115425652358f76223a916c5a5268948962ab8726a4131c9c1f3865d085d476635a84aca3ab19bc22851cb882a11228d7c05900be131a063c345018d4696023852ea347017c2ae518d8dde1a3c3a14f1f90aa212a36cc5c30db10cd61a283349e170f6c8ea48cd8b864cf2460c5b11e1522ee2e092a89173170494e48b78b8e3c7a45ac5ab24fd1f162e087c48ef70bfc3bd426184560982456c5cd235d229628b91a4913717048d148938b3e491a447c5b12565222e1d6918c9113170495742378c4e08da442c5b11e9d21e6116920890ef08b491a4875844648b2439c61f2449129e11684a690e309e48e5482b844247620f3c5c703cd17662e085d885d3089c17442578446095a153c225054d0a8e11282a28553089415443ed87b60fb21f7c3db07dd0fc61ed83f0846b088411a423b844208ea257c5c3095d14ae28b852a8a4f145c29345d78b82175a3b0c5c50ec107ae2e381ea83c7171c0f141e98b8e07a23b1c5c50ec51d7e2e2875e8ecf17143b344b58b8612d2259c5c3096512b62e184ac8963170c2584239844208e2119c2210465206e415881a90d72214435483f910a20fa3e0c8850f811dde45a87768f5722d43d54789916a1e22407c8b5101d21b645d886c90a322ec456482f917620ba3e9c8bb0fa5192e452864a909b229442847a3914a1e8a2a4c8b70a91211e460884682db23040b648499182213240ec8cd1091205646688148eff20743bf4837903a20da22dc87908b520ee43c883a8f3b21e43ce478b90f21e2a408c89b10211eb644d87ac8beb22e42fa44139172104a3b9c8b90ee51e6645c87988c97224c32545f5911217d2437c88f0be921b644585f48afb21dc2be486b90ea15f2424c8710af9211e439857c8a9321b42a4483f90de152241ec86b0a91116e424845a9073211c22d44139072104a41dc83d08251e9e41d84128eff20fc209416d8f4e05b2007c77f001d1dde3bb800ea6931ccc0e392dc8ba317042e85347832607962e381e4a68b159c2e9c5c10ba54a562dc92948ecb17143b251798b8e45e21fcc5bb07f14aae2e492aa9dff173477f4f55807e3d52152c22b054948c61129230a44f08b491351ed845647b28e2c22d23894d0e32b91b6a33b172c8ce46c1845a1b02129c22904a50946114825088030f84200440787c2101a376c51f0dd905ce2908172849f08a412742638456098a2efc5c90bbd097e115825e84bb08ac12e425b8456096a297c51b0a5d119e1f2846688070f84201440587c21012263c5cb098d10861f18420856b08b415a42af845a0aba159c22d05650ac611682b08993172c26444c58b961312265c5cb099513362e584cc9e6703ec79942f5845e0bd217bc22f05ed0bce11782f285df08bc17742f1845e0bc20ffc5cd03fd07e62e681f8a2fb17348be41fb8b9a07ea0fec5cd03f946162e69184a68306540d942018b9a080299fc4170ab94cf60f18579095d4a9e20a8501089d031e0c885670b8206b495380c6a677159c3db9174a673117425147b78f6e221a1fcc51b0e220fe299bc5cb082a157299ac30b061a421a93ac5cd24e94cce21f855ca663114c06984a2a49b1bd492648958b9216d428285de8a5b17041a2852c9063225441852878b624a1a91dc6f5247522860df92a0908b1b74450884490a7231c4428852a49b145c2d8924ca65f2194463532d8c5e19c2926c7470306493242fc85f085d49762e0925ca657044c08b802aa47716c491d45d58b821752994c45d0b6a13ec24e53278b92081c77f53258b8e06340f253238b5605f4943424d8452093298dd2a50359220e441876918694c5e41483c4a2df3d441e2488398562f6c1a088828e6b1cdc39a8612910730ac8b78bdb18524c5c16c83cd104e2214441917526354c862c385990eb94c7e45b8844a63b0f0c97a81aca63714c462747b38f6622dc41183c6a62f0e8439993170a72496a98cc887250e1f0e41587c2a597065c10192ca919723342e288cb0ec14c5e2d285c10e66175443d88cd119649923fec8b50ff94c5646688cb26271ccc2e283ab0e361d82988c5a50e6607141d69277a4ee4c3e29d853923154a3e39983ab25711b6636c84ad0d1e4a3a294c5170a514c3606d81daa48305f492052cf8b8e4b3a985c7bb10414c2640f83c8a60f227436e47a1908a22dc3d05305881a10d296bc5af25ad228645b88a0a32f08448e0516fa32e30ac0df85c717b6) (ReplayFast.packedGroup 6 0x15942789466a98f0abc15a80c505a944ae023862d088a1012894d12b21961b4c894506b8d0218d415d86a6a0d341ac81e86d320d103e615c804901f153160ab815d093d3fb615a82ca9e2f3fb4845907304ea3c5a7f6cfed04d20a047904fed9e7a09ac8544f1991462202788c5bb0b7a22c2787cf1104fe09cc1458f0e9e233c44142826d1e313c467f68f10a987124c28853eb8c6a093a96fc7a5110d440606d8148a10b46840ed50818d0e0aba7f6c27920d93f9e2b392de9f933f9c7f6908506163f227f6c309060e3fb27f3d1011fce0c3484041df8cae4faa0eac1d50ade077aa60c4b1297f15ac2e954bd8b42174aa5dc11f023a00aaa5cc04b296f030407a54b5818a03d2a59c04d0a5d52c6302860b0d7952be2fc86bca89351242ea546ba8d621f2a56c5a30ba552ae2bb84aca9534a1494354a78b0a161c1bd54a581de0b428c4c3af231245caa51d185294208044568597083a131aa50c559033a131c232802aa93f012c297532ba91e4cac8d6d48f03fe07f40ce91aca8cb0264046802a92970124a32486f8182049241dc4ef1295115e2b9845508ae21a44378055107552762b385d4a93717ec178549989be519aa4bc595093952560e681fca88351049a354938c3645ac24d8256a9231c6c95e548f8392066c0fd48938dea224a9b7c59f26dd52363ed83eca69f07249a752df82f6169496f92daa91712f42885489808603d2a43c45509614db637582f2a6d306749b451d989ce115420691d8a567139c22a92b326d9463e0be8563037e463a947d28f102e233c98952418b56064492054858d1e1d22a41c1bf2649520634a872d0e9151fe036844aa5bb1c6c96e539fa73e07aaa3ec86b118d4926924852aa8f704ac2818120a8f31f543c951c58596471416a54778c72094aa3ac3ab075e2e2a8c7c18d231e4c92a39c56d0ba951c63b292690ba510f621e855ca8df1944327855ca8db167c2954ab78abe158c2b08ab6a8d7212423d54698e36519ea2b85d2a8cb18d41638252835306440d4546387d214a20d7c2c1035d51861568612901b203446b4803a626499c401480783220b8c1d5871b251e201c19951f1a3e21fcaa2fc1c50b62076a776cf571dda04ec7cc545d89ee175aa03c5a5280d4b8619f92e0a8b7478c153544b82f6512aa2cd2a5257d515e465887aa8ab1f0440c524b8f76492a44dc4ed01b6226aa29c17d117551463298262a89f4abca16d2510f8d4f1600980aa8eff1dfc8ebc76f1855311e2b0936c970b49443a340f3809203ca503c0cb00552816446883890f3032c43c400f912201bc007477f98661dfc539494b8d2a11ea3bfd1d7285a2bfc61a8c2b170a16ac0be925d10fa1eec0ec81c3038215ec0be85ab24ba21f48d3852907b614ac377887f254a21ec93385c10a2e064429688bb034e2f6c01a93c5140a01ec0378c471296003c38d875f10d21acc35a877e940b281ca278a04970b16ac0be925d10fa469c29586ef0a5221fc952887b0b82145c10481911176069c2968bdb278a2e1c5c2944f8e36109443451ef8d0247ba8ebcc3315fe29cc61a817d0b5606fc8eb925ca89b468492e539fa73e12caa25c33f035151269c8887aa88f0f942cd544580fa051aa21c59f0ba5510693c9174a31346243b2543f8dea49f2a1ec65d0db950ee326862b0c2550e61d481c710f647349a352c78d160ac2405c80b101247d446892c6a86f071c1d6873324ed50d631894338cf6184a9e3c107278e12c2a18c10703c54f1603681a3278a4892a17d1dd07d94eee0e393baa85b50b453c8567189950b62b1855f14f550ae03c80c68fb720dc3ed54298c661012a13c1cb023a07e28b9c1bf22e54f0e35a872b24ce4f0c3b180fd073607faa12c1bf03c9508e210855ca843064c9a44f1f8d2a12bc78f847aa83f1bd40c19000a83b0164092541b83264ad438d854911a1506634783e709494f463dc91cd10aa4f440f154178c6e100240dc35310362322a0ad40723421752a09d28b0ba950460838f9ca81f1054262540d812206640d9540b90fa4d863dd925126c150262bb847aa80f06fc0ec5405918e500e94585d6a80302449ffc199036d4ff622a881ca7f71c7437653f98096100a9fbc55b03694fd62cb84a2a7e7041c0f353f1881a491a9b5c59f0abe13941f4936aa7df0464015536fa6de14aa9f6c4070c66128a9f5c06304c54fa69d5875ca7cf1ce41c4875ca7cb49e42e953e3814206ea9f0c0a103714f7e25981350db94f762ac81b6a7b71c6c9b3466d8cda184a9ecc63b11614f5e2ad81b8a7ab216444053d3832e06e29e8c545095d4f3e2699246a79b0ea40e39346a7971c7417853c98d6a12cc2588545278f15e40f153c587ce14a29e1d26710aa1cac35a875f0a8612ca9e0c05d05314e6606d9398a77f21644698764a77b1abc3af53bb875a4c929dcc04b08094cbe9978742907f17140c8871b107e23543af53b7895a4b143af53b5a34a0a7a9d9c783119148fe91f852aa56310dc21a852525614ec635a86bf20d54ebe2d4817f0dea14aa9d6c54503594eae2ca84a4a753177410f53a788f621343df53a5a70e4afa9d1c66f0cda10129d0c05901554e7e42c87caa73b1cac9bc539b8e561d7a9ccc5af0f7621240eb857908ed4e5e35f912ca72b15dc3af53938af61d829c8d1cd24ce4b1e9639172a71f))) (q (q (ReplayFast.packedGroup 6 0x1b0c5fe8ea296e7167ca1b49ff8b9a27fc2e68d7316e60eb46054d738b9a0e7c1d08b7e9ae30ebc1d58ba69adf1734538cc63171a0eb463e4a018aaa28045388947259206da6aec05313f134be2e485cd025a08746974d5b8b9217340968131043a35ea69bc423080a17e415a4c1d80ba306632b825e980302ec1534bfd8b9a0ee2005c00b0d870e441c694f48c2b162c2e4857f1aa61dc2005c00b29fa3ad2160c12d024d0af62e585cd00b204aa005c2bd1cd235ac00582c10c2a350c5fe81590d852ff673482bd1ad6002c30a8d431cd235ac00582c10b96172436486cd0d86144c2238ed28feb0f04744461585821854361c6cf0d923b3230ac2f9006608cc3ec878b106a0314160861508461b0c3fa812d029e020c36480511b411fd62e585c90a211b0e01985cb0b9a11a4077848d0d86020c364804f00a21fd2361c0330b9617242e681350d8608640d080850d92013c3fac1231b411b0e6f78de90c420fb230ac5cb0b923074077851280170be415e8e691ad61fd436182cd0c2a1f443ec91ff23c620d43c5800b17fa189c0208c01183234dc2148d5b092630726adc5cb0b9a395c33c9231054e366405a800713f2457471c4d378b9617341f68469183a34dc0968135028236640608123009e018c4fc8e389a6f020c36780071cae34ae33c82a6983b172c2e4850c983301b42e585510b92108c22584930a2204b40ad814f010601446bd4c018b96393433c9231054e02d46c88d43029650725fecc010cf2394a005c61500961264319840518321b34005461585f208cc30a8234801718cc0258499080a307433c82f90fa21f5c8f187ad054e000c0058bfc98330be43668c1d0cf200cc60c92210465306617c803304661f643c586cd1832307672d84410d9e395a60cc42300960a9c05a80070106304e09680f49803172c2e68e5324620a9c6cb80b5000e27e48ae8e348017012c24c8409080a148c0058d37088a396a005c5c90b9a0a9c05a800b030a068407a812d05be0efc10d8de08c2b186c3138615005a00cc01e8ea7093210145fecd2b088a36fa3fac7f50fe21f548f18233046a000c01e85e30c42370c16082a71b5d2dde02b89f8912317341dd400d85d200344484b7187a637524ffcbfb16e20e9c601425780ae095a15ec6c31aba0af44ff4b7587a6372a4ffc9ff29f2382a4ffc3bf071a37fc2e585c90b9a380416694fd1c3e19e44ff81271afe02ec8f88139298638524ffc6790b96173409680e723e20b7c00380bb0fea35fc3bc812b00c637ec4fcc64704ad27d634d8612857b1b0c15e8d5c93c3015c3218256857b0af470549cb81961b02361c6c305720adc6b546c38d8635ac4e586c31ab608f41248247045216342c485c90aaa17342bf838d058a0c4418b821b043a35cc0b992970146022c0a8815d080e03446b884a31ade00ac23689389397356c2e485550b9a272c1c6888a93971b0c6b5488b836e086a361c2c30d8639a2407c87b17fd1b0e6ad86c3101e222c11e82c716ea2784161858d0b1617242e689f901de08744e5876b037e16944ff872b286e49dc4fa839b06f527e62e585c916ee27e428885cb0b9a049c6cc4b7782b605346d086d51b312dd62e58c1d1402056c077814d17fa305a4f0c5cb0b9a2ddc4f0815b01de05345ba8bfd89a63662445c80f0d86356c11e85cb0b9230644fe815b01de053460984d51b31203e361823d0b9617244078bfd038e30041d6873303ce1f3c46b888b183238fe35a87629117071c1d681e7239a21ec4458539183f13dc2ec4c018b9230942e58c1d09c2071c2aa83a9279a1f2c3d1814300da30042b381b714e130062e48c250b9649fc60e4bff8abe510a5fec2c3047a172c2c6858b0b9215fc5fe8c25183a300c270837d06f60c541cd9297032638fc6104bfd85860b1c11e858d0b1617242bf8bfd17fe0df418a875d03264e746114bfd85860b1c11e858d0b162ff41cd837b17c12ff638d85cb183e2ff42708edb1802168c9bcc72b28ae175a76dc58b0afe354e384875c983f172c2c6858b0afe0df418a875d252e354c60d8c1f09c2064c71fc55f288649e40f44d538e564af429d9378901f173411e8b6c8d87356c11e86c302ae27cc2e585cd16da041c5f446c3a9fe02ec1638d5b0b9654041df880f025a47c416f86730bd219dc33c87f51db61de48e78e3f0cae1b0a407cd5b29fe54041df80bb058e08f417c85c90b9a27cc09a8d3f1aa619dc15387e9101e08640d0834caa0317242e6821b0aaa06daa7fc2c31c9927ee02c812293f3172c2e489fd13f6134c4fc51f1a3e20b7a6adcd5b05863782a7ec5cb0d7d53ee32b91eca9f30e44a7a54f7807208caa7ac5c90ee153ce2e585cd29e3032c8aec06302550ce60c983af10160ce284ac3072129426684c830922b949b633d865724d953be22191e6a3e347c415354ed906e1e32a75c0b9054d201e19f8806a9d30844955527f820e138493f81e6a9cf1b9c17954b78086052ca5b54e5860e0bf483a4d0789d6341aa71c4d509b63422683c4df09e2341aa70c67b0d45537e2dd870725195376222862d008e101aa6dc56509b2174aa6cc5650bb1535e9898c66a9ab137c35a94d10ebe14e42a185d329a74f5425654d191a6235442c928b095a14dc2e953bf8d6a476438d93bea99f025c0d954cd8b4a532e93885d4a993) (ReplayFast.packedGroup 6 0x145c2d38846810f2444489802a8003021c0008088a65f1ad43b292c5290d24be497893100554c362809382a5b7140c2ef52b38b4e518a8dac5a5289144a68da9128a4ff16b4a40526b8b5e4c3284ac1912895217e2b0885e9ae30e946b8483989be538a28cc30b212905b628c816c88b70f7c22d441387be20e21eec3dd08251e9e1ee87a6a4931cac93240f9818a03e291dc563275d08de110823690e700ec439515d832e457290bc6b529561d8a769c1831da545963e681e6a2c71744278888111461b7a8aec2052505421626c840d0959381e276847d1c0e2ffa7e8d23b0af6493278bc1cd0b9a1ce42de859a9e1f07340fc4edb8406065c0dc927525913b4e2cf855f28293b3639994d49d7f0e744af4eb98ace158c4d94eb58ab61c9a756c6f524913a9e38d94c89d4716cc9464e9987ca182c1f186050a06396a747c6b5075e4e7a744c5071c0139ae39f859a9cd3458c87686c922c9396e35d84c49caf3f247fd82fb1fa1394e35d84cc9c9b03f4036815e9c731ad44bb4e359e1e3c5a718c3e107c61132716c3ad1c3f1d8470cc54703c938561b6859a9c1f531c1664e0b875a4fca703c84d110138061f083e30146112a6ffc59f210a2ffa6fdd22d23424b6a6fac23d053d37be0c185ab1e4537a608a8465098d376e20685af0ad20fa40be852910be217442a92b29bab16a4997852a9b9f13bc9af4dcb8b6614ba336c6690cd922d62b188b48e97193434186128e8b1d142b6874a9b8749746dfd269262536be053866f053d36860df92769b2b15b42bd92ac9a4f1f3c46b876292df35ac6934409809618cc204488b8016049c61547f58022004c095458d92de25c430941278fea378409383bf0b9215542e6858d02ae222a6b6c22f045a0df20d7c0c5035d0ce638d83388feb35b43fa4d918d1a184a438c22310e1121e24382e88b1b0efc2c64bfd80924faa4fdc55f28911fd609383bf0fea27ec1df85c90b9a086c5fe8de49b0f4a043934d438c5e012412747f58b9215542e68d4303690ee60ab821c824f0efc3fa81271bca0ee46f0450da44253da093cd870fea14341df812707723652093c5cb0b9a36440a881269b230efca804d878a1a0efc6c88d872a0135b61df85c907121dc26b5c65304b9359e37182e8855f1a041ae82ae9ac309fc5ed457f862e1c9a286cda10afe0efc1dc850c96071c9418f46158c5e35821dcc5c90b9a0ee43b8450d9b420efc30a850d0c6a163400585c90b9a54040228b03049d14366d08e8901fa35ac05b83bf0b1a04b400582f90b9617242e68e0b1cd200e413d8bdb29ee1f643ca80df08d2086c0508161053e19bc2864d61852a01141274d3f85261b0a30ac3bf0c29349e6938d3f1c0d15fe2bf8d6d1ace0f046b0457f8afe1fd63fa8daf071227ea6d7c3bf29e915fe1df8ea30afe53d2581c0a1043515fe2c6800b0eae540475f85c90b9a086c2c4857f02ba028475c84a3110611c45814d3f9a7e0a1474c4da58f161f626d0cdd5077e17346ed8de107823794a7a83b987120ee26cec4550e5653526ccc4470159363648e823a9b0f05442c64d83868a463a6a1c21d02ae06da5bacd431ba927fe2e689ff14e124f633b82a68017173449e838d070e0ee40058d8313f62dd26c1c5c90b9a2c2c63c8c7d171a4c446314d7b993e35be35a8c909a9f195c12e4d458d6a2c426a1cdcf04de376a699c06304b527ee2e689fb18de0e9c5c549fb8b9a0e7c1d08b9a927b002c49e8e6913f63a225bac2651cd63a3c137828705122dd47184d279a4e0a341408e189a4f353c1418d3297d3017412f4b7584ba096c329805d1a9d2dc602e825a93f709bc716493d84ca39a474482870512350c75686c380ba0de6329825e80170de449e800b0b960f4c35f8df50b962fc435a8be8801724f41bc86c30016034c17c823d059627ec5b883d31af52dc65ba94f70fa61fcc1df91fd16e127eea7980cb057a0a5a49ec6c31ade08f470586c306f235bc00583bf047a034c16594fd07ae27ec17c94f70fa61fcc6a2893d23fa39a24fdc0cb13f524f66c68d87127a0cac16f8d8302760a4c6934d459c1e39aca7b87d31a8a1fcc06591fd1b2935be3618d6f1d45365e0978051010135be2e68d5b97e20ebc5b64d458b96173470794f70fa61fcc8fe82df1b2a04b409d812300b23512697c71b284127ee2e585cd29e60a5c0a889fa927b361c6ce86cd1b492246211850c86f32244361800b01a60de41658d5b1a5e24f43fac7f51cd1356e2e68367077134be361800b01a60de416582d517c6224417c85cd12be356c69782ab1ade0ee46f24d5b8d0208bc2e485cd0b1a086c0508297053e18a4329861305da485c15a4d2f8b9617346e58dd529ee1f4c3f982df025a04ec6ad89fb1a5d35fe9a1829a9403159467048918d86002c069837905aa224418d49ff874a17341d18b9a927b1b0c751491da8f20372448c5c90ea61dc22c6c5c90b9a08721bcc9ff0d8616342c5837911220dea1bccd7f13fe08f412382290d86162c2e485cd0afe0aec155875d06f20bac94b8de1043608746cb81a1025a00ac500893f123a2514935893c9b2f17242aa85cd0436087404581b686f316342c585cd07760de26bfc9ff047a08a4361858d0b160c541be82ab0b1a15540b985c90b9a378410d821d036e24d49644d738e5649da4ffc23d13fe)) (q (ReplayFast.packedGroup 6 0x138c9ef422783263a3a006c22700193c2e01d8f0aa943066ca5052e183224b82a0dc5c5283548fe2b1923e9bb713546ed54f98b4653e4aab561b862a1b9c38b53bd85b619940a3843501fa102c2a193bd099957262d195c8ac33078c0838c929c5b071c93391cd0e6638b2b0bc3a70d6a3862b0ac6571a9157960c995e490b714ec42d56138ade175a42dc10710b612c2ab4d569110d58469c89600ac1f537402384070c6e1c9ab06c4e10bae4d4443d560b8cce52fe20b8448a4ab19bc92a48cd89c2041c2b28889081a21eca5f88551199582626f85d6970b2e1441048cb9196207a70cd1cd24ce1d8c3b2857b1c31581e31c87168a830e9c40f88271172499c94594730a8158163959603867649628b1c66522c5545616895150595580643d85d6abff49e42eb55fd8c621c5aafdc73b0e7a19b48d8871f0e4d57e61f283e109493e8e39587489ec33d8409d8fa2abef1bbc7a755f58a42147c1795575aaea1bdaaf9c7650a86485aaf8c06d244957be20d84c6abdb1ebc0d6550188ba5402adbc4f12b6d57ae336829eabc301e4af055e989ee50aaaf3c567031a0ebc38d94491b2a15bc8c555e58e36462aaf1c5a3256a13dca0188d4818f01fc06355e1868a06b29a8c855239a041c0f481e70a8a4d42aefc18d03d1577627b926fa4de1762aedc635047a1a9aa79c50129e5576611e8318abaf30e411e8bf09967137c65955d588c20342a23c51d288d5496a92887aaba713c427b8a22aba3168c7a754c7845e531aae7c093036d573622e84c8ab971a843ae55c9a33e1d22ae3c59f0a4d5716290851f05ed558622e95610999570e03681b6a5ab172c96a43fd87fa14ba94ec4f300f64a729e4c107279157063479518a78f041c9e38545096556fe16d807d1e5d56f622e84f9281d56ee03d8146a97f1f2c8e6885910f652fc25752b78c2646c495b55b983c64f1c2b7885510f64d12a60c7cb239a216443d94c0ab6f137c66f40c38a9e066406155b588361572ad9c6b5167956c60be852aab5f05f4a0355ad87225482ad5c46b011156a605292d8ab4f18cc45855a58066188411c55a3a4b6565eacb83c6ab4313c42ec54d98a5e4d6494b53cf881a536443d8855279d567ea098826ab3b16f407786a12ad9566e1d38b18ab33057c0b380fd099e12baacbc8210f764bca78ccf190db956563e283c6ab271bbc91555918d9e411aac7c2711ab956361e09034aabb08bc1168374a5b3141caae47158e2a4b62ac5c17f163d562631986312519216e42d87cf03c5561e26d9304a5a74b4c3a455858dde14caac1c3a925595136a26945e9a1b13c426f8d0c9d5b16a4756522f80ca48ba956c5a32559560602c802a96c70f2498581da914b036c1f488a496ab2d8c5a583e916a94e7e0e7939ea7db4fb424f557f85ba285aabec0a103720a7c14b819928a155ee04e81baa7f312349fc52cf8746064c967557985b22fbaabbc5091ded55d62fa88aaaae70b841a9557181164fac0b1556f8bfa00aa1fdc3fb251955b622e84fd094555ae16c8af6aad320a41e4556785ba0f22ab2c2e90bca08ea705c1c71c15558e97a83ccaa73018c090549fa93e03d2a3cc4752a721d0a3e6c7cd03c91efe34a85b101b613bc0ed87bf0f8621344649478a7e313449f855618a96166aaafc0ef094155760778166a2cb0b740839164aab713ec2ef55598a163bdaaabc5a30ba9534e20684d929a512e625c855caaab16b43a4857708e94f46083845527a2076aaa9c2dd1385554657482d71399553e16c83cca74f036c9d3926aaa9b2c1c0be8a7eaa9718cc2005549814e06da381c7130e06184aaa3c7790f25119e3458466aa8b0b741e65541a39a45e244fd541113d550e44f86deaa8349443a2553f9f6217747cf553d90460f2aa9dc5dd1dc554e61f386ef1d4554de2818ef69d5b05fc75655358e561cb466555338dde0c723eec87100a61f723fdc7df0ff60ba2a98c3bb06f51c46388869d0eb954be0249502a1f3421c87c83011fdd206e40d927caa5b098c20d8657099954462fb95109cd7183c30583e51cd554ae14b82a5053d394e30283e30c160f947295099a1324482a94c0c12a4f01640905525a4ce1d92a91c44308820a7c9ecc04d27b1100e201840123ce011c316829e9017202c1d7833286b308941138358aa4308f4191551f84b6097403386aaaa3b48ac9ac8dcaaa37033c15a447d845208b4165447988f215ac23e5519847a0b5299ec4412679545e1b382ca8cff18cc33f86a2aa2b18d412855138d021a8aa88c6010d45543e34082b4aa1b0164054550b858e1aa2898d0cf22621b3489b54d58532535414f5509a9a21d92a83c419089d4fbe08a93eeaa0b1a3c16855038c720942a80c41d099953fe1de83d6a7834f0414f54f9a33e49f29e0d3c101550dce18c8373059953ce20a8de8a9c7017405651a989ca0fa48d485d2a9ab017413154c784520c62a61d1a5036552ae1d2839d175d521e27f9254a9030b645ed5421a842410a8c3c3a7230e15ec92d5479a8121d22a31d44320ad50262b69408a8af1a543a2544ba06a177486c54438bba4522a10c5dd22293b467388ed10d9a3b62a0ec23d052d505615985f904a54fce1f1851d0ab94fae07380ed00554e7e175939ea75f153c0d9539f832a05ca9cec54f03694d7e31688b09223233c40b83528113) (q (ReplayFast.packedGroup 6 0x20dc3c68084a8ef14943bd8872a2c3108c0554d19862e51da257c4af1a311516411931f254a15149604f53a3b614ca42dcf53085645823e5c7cf11ae1f2c42c81070d6a216a3edc62707de1f6c11b56c980c60492007c077001d4fc69f8868aad8f087c10e819727155b161d18343231d4c269b4855c90670e9c716930889bb103426e84b28be71ccc3b1416d87b6188c1f6882d10661dd437b85f30dc605b43b95393a7262ffa712ce651cc60c9c71256c38d921b4c76a56c1a5e61d829cad395210914a60be8528aa4b549492e53f190ba21549f8485390a61d22b5fc20907ad4e3e1b8938eab6316acad848c390c215ec46156bd82f60d24b5e81d50f7a1eec9528821034a05041e656bd827e04f4b5dc3cd2d734bd40d243f18af6076a06ac0d50ee620b41f856b78e1e4a62b5ac0430156006c07a539987ce4e62b59c5ab02fa075ab58c19704063c3ab57c39106395ab638493e6ad5702740db56a98e1e4a5ab53d46f0ce15a961c8875c828b05142eb56a3ab86051ab50c0fd026208041cd83c8a7a306fc06d84d727a15a7e05081b6aba31bbcae8553da54a54f2b4ec1c725594fa62de86a127d152e624694b8acf312f435f5625832e59e28e7c6192c4917a68ff91e3239e17a443a4fb39f663ebc2158ef8aceb18a43515623814e06e2967c195036949c6938925c804b06fc967401f803e009409244758a3e0bd2217c4750d8a10ba8ebc6f52ce9033606681249e0b3dbc0978f04a0cb06648d14d8d8c4236321d9c1970765030e0ca80c2919730d483291d714e60844103821317021da461b8a0315fe30ac16e88cb1871587e5c083a71871475e61a8c390ede30ac3b4967f186d419683285b50ede177c9558c392c3e30aa832d1d70ed230dc8329622a2ef5a748bb91470d8a4522b4ed14b22a21b448a9569ba542326a0d5c34500f206aa99ac1cb03f144767f7933522395a6619d91d0a60316ac98053e78b7a1a849f347018c2646c438082ed27f55a5e0cb82071e1d373e35a84e30e56373c44e969590aa499c92396938a861d7ab48c5672579556e2da955aad1f13ac2eb568d8e2e1c9aa5ed24324fd467e8cf94bcad171ccc1d5891185c6244498943778e5a0ddab44c3d121915a1e19d83c6ad0b567c1e454138a72504ab41d2af2d030b84377831eacff1cacb39567da6f6184ab3dc4fb2b9959e610381b4acef1c6c1d295a2acb7168c2b3959f2cb5553e1a3954e90371cb440d56758e5a0b8c40d5393ac6621ea2a0c81f0a821f149338539272559ce1a19258ace33d44989530fa61e38b443d566f8692159c93783c6acdb1df43f654d9874e386498451a5a34a5362ac6c0eb01e200aa908d0512b1a410a2f1d21110e9121e2f185ed090e08ea8f6c65323d9364628e851f0b1e16446c8505b9f7e416c1859042acd718b42034c018cee30026f2c46d08520fb26f1cde51bc61572b34d05106a240c2ab2c7e90faa1ff4ab256678eae1a92b32c6770551598e15d8614acc3406c81a8267204d08860998f6e830f0c341108623047614941ed87d10fae1f643b987ad106a061c06b8f54acbf05ac0c2565d8c4a0c3401e82389b4b00d46d28082a46302ec918810b0f3a1fb282fd1590bba417ab2dc343257506a61a181a8a58315a49605659875e4efab2bc05910dd59560cb81b91db6054cb29c1c903f1594634a85b10e56476445f88568ecf140c3b3564f8332080c08b81f890171c6c405532f89aa4cba6a1c2c31a85593600e8023024959260099648ac971ad4b194b518b3e16842d28b50a6e706fc9b985d6ac93032ca8a5647845208ac14b4da59b4a08da8c9c2cd0eba464c39b82b492df25bca8f5645a4160944317844cac87083c05181baa8d71154269869528d6175a8e0c20b23814b7eb158145a5be0512b20d207245553b630c842b000253b41f6563fa3424a1aab7c2292ade0942b1ec0452c7718bc128563980a200bc097808290e3186443883ed105e1f7ab1bc4e12955151629d8545086958d635a8c3091971cac1d381bf0f9a0f242a388caac672154933885aac6316c4928959324f9589e45e9593255d505618882b706c2589c17a80232829422e83b908b04e641ba7e5cfcb060a4232a11c6ab284558be38d8336916f05ec45b562d832e08140dc51cb89f2472ab15c5a109da175ab14c5c30b424ff2b09c51b0a3e1c5a9b1c207032e4d8cb1455bb8cde029ca4352db89e656ea42dc4b30962150c9ca476782364b6c10585830b0e131c2ac81f8896b13849e3887b2c26216a0f3c1e903ce15142a385790af612d49628766ac53065c10381feac4f00540098361056e0acc30482f49e17187c2398f0aac4b10ac1f655d3825a574c27a8ce2a9030e949669248a7630e8c0c981bf0f9941966178769186e1aa434a93b120ca139c26a8c2d18624a9ca40903aa76330bc34a8c392c46140c9d88c30ac471d046178a030d521a5416e903aac430b74974945cac3f280c27d82dd18621afc35a903cac3b16942ea55c782fa22da1e1c33b07854c3e0e38733261e1762a8dc6b519954f1e42a91cd278d511616b9444a9831f2ca6088590a6e12ca42dc5d70bb215ac42d54ab8b46175a1fdc70b07f551b61d194aaa5b7082c96d53df8abe51b2959c55f2b8d19fe241867e8d17158495945718d16546a22bc57108ad4ac62b492b09d1f) (ReplayFast.packedGroup 6 0x58944dd931311ae20a4976893f1b7e559c4724dbf84064f8249cc20729d24f8449c4127810e24b43b48965010e570447688ff0042009c00c8029125e24b41ce94a5125616a428b872d069e182c30781c51b7e475c93f873f024d475e2e188bd119220744148455079224a416e94e911b936fe2d491d6810f2594043943f1b7e0f84948893129be24ac8ba887b24ce24cc987c3a11c7d4a464b28087287e36fc9879290ac371694a93530f873e259426f930ea523071c1cf85cf07c226fca6f961a9b7f36fc927c193249d36fe9488dbf12654a462d194db0bae58dc49384cf1c022372927c72d073e493c8e69290a87f57044774087ab82259404388ef0b461cb41a7860f00520bdcb7e887b10fa221c933925110521d1c98986ef2e0226dca1f897f25760d044a8831f047a251ab80c3e10a655bf68ba85a329b60f842eb9637099e5bf44748e01134d5bf60cb92450dde14cc0da82031425021e04389bf2626235494596db2df716942cf9526adb758244b24087ab8223bc4b283e129be0064014802700425b6c043963d0b4a4c4c46a928b2c115b6e1ce819722ea21ec443926710524c4c1e481b504060b74474565b847a24fab0dc9bb288226da71fc7331c7d5706482961b2b8258f43999672ac7b0f844db94df137d54ce1f09532ac37586c39696352cfe596c4dd5635a94a59cc4db561b920a57062b1932302fa1ef495281a892471ad47e14127924624a449681270b6a5b3aa99c9b929be26caa93c3e1003200a40138021010e537c48c545b8df2516c45554a587c2372aa4dc73928153ab62b18eaca8a31c3c299540b8b9a0734a23508d871a546272bcfc91cae0bf4180908ca6f30a54b1e52bda62a1ee207bc15b01ed1dd637187ff0eea359c37b834f0e820e528b6d25d02f6502a747c6392c3528160fa9526901b19dca75465f891a03d222dc3d308b61dbc1d8839b0cbe31ac64e8b150e361cb40e285b126ce5bec4678c5d0f76205c928945f06aa1d2406982a111961a3c35bc38d05a1197e22d880d07620e6c2d1865f0e5a1adc50c8b1909ee175c61c887b10fa2054928837725724abc1708c610dde0e3418e46b788b60e6c1d8880d0cbe1adc95e89cc8d6f116c1cd83b1101a197c27b85a30ceb36fc2eb465f8b46282c63784f70e364de222dc76f101a0ec43b58c6d1936327c50b931311aa4a2c8b69219151d103e206840f140902fe27a88cf24a216a446988a310b2234498f88170e6617142b08517038a0ddc9578359108e49fc3a483550dc61bcc1ef8675017e0a9c3f487ed111a116c20786b70cbe3a3c9824ee382623b8a9a5cb0d161e0fa458952f1909a11da5f2c3172a052a165428a6300f62f92542c07900fa2a1261acc3519394b1e38d969114754af66e19219138548c63dd945e9fcf555c29c9366901b20341d8876f18d632747f39313119e494440b839b0e660f4458a85b1038a49fc3a483551196322434782a129493f9e406876f0ed6326a406d23125d60ec41cd880d15022a4453f96fb25d628ec406d23107623f9c58383b124623f9c58c83b124623f9c1cd880d16113f9e92e8fe710fe370c95296d518a13f9e0c88c6f18c20cfc7f35273867e05ec7de523187a21dac97583b124622a3c6368c9f1b862c5a918d2eb07620e6c9188a8115224f6c467881724a228ec1bb92af05c254ca938c2d114e548c610485a3076248c46378b190e5a497443e90430f7649441a2945f0e922fc406995c1187148c62b3839b292140bea4d82509f37028453d4c35951a31744038b1487d70fac9a54385986a0e141d896fc870b30d41048a731f3630e438d96db292a0e1408d872b18622bfc465925d10f6499c812c6b50ebd3e6e10488cb14e630e42b3871b1f3630a495e83849f37232c98988d52516497457f4c35832e08240da4a7b852e514414f4385986e29ec1d8838507ad29ee61c871b15fe04b4b728c371856220c1d293e114f61c24539834324e2046c78785590ab60674393866904c640947cd952518693e6e7cd805709521abc266919d24624b1c81752718d7e58d48264a7ba4e25b9461b8a7b24e629d2938c3a50e360d0cb728c3724e2568c9788c3eadff16f496a56fd98722bfc4658c2926262354945925d14e55bee0e289118e662442939c3a5067649cc938853114f14f860cb93e0a727137c35a9392adf30d2493956f78756203638d880d26254a6e16e83a52be64a6ab5dc17b2d7509a613490ccaaeb56c429486232ae95bd639992cca4f7165c24e480d901a0644171927aadc35b84b1556f381b658ac8d081d483cf138c0f356f18e1e48aaaf9d26710aa1ad427195f283cf0e9c0f356ef89aa1a543958fa30d6a5bb6b4a88bca8fb51f493f56eb917a49fab74c197076a07ea0f3c6b50f96041c0f352cda59a1d8ab73c3a1079148f62b4923cadcb173c46556e3845608a414c54238b564b92920c06928453c561a1924083cb06fca038f1503c95b868d0926aadbf4a140d3517b900a45eab6ec3491f795b6e1d58c28a39f00d48e756d9a15209fc84e41e383c621ec29d85d2adaf141c25156d58ace4252b69c5672bc30644af056d1a3ea4f32b67c0270052074ca2356cd89da50aaae3c5ab2b8d4bc60bf92f0a67b123499e53b98c5a4ee237dc7410df55b2e11280bb00a21dca90fc03f243d359e0b58d668f1b))))) (q (q (q (ReplayFast.packedGroup 6 0x21ec93385cd032e4fcc38c872b204901de47780770ace259427085cf07b2174c43f92a510f600644bf84d9004202ac2e185130322259c28b81011212103403d92c110d20ca47994101832221fc952887d0f7621ec933817d247a4bcc4fd89a680ef159c4b284e10b9e248c4768e3107b2174c43f92a510fa469c43d92670c16181426c821f0d720ec44bf842307ca147478b846907c2251c35a963301fa0414080938b031224ac48c89a3136a400c0d395b12daa27ec03b857b02d9251e2b383e1136e246c0be95b1032214b437781a72be2251a718c8ed07ca14744918f170ace259427085cf07b2174c43d926711fe38c448c892b123538c64d1880f12571ad438d939a91ff2594a588e391f8523b626c85cf12ca25fc10c8e3111fe24ac0be88ec9c63159c27085cf07b2174c43d91cd1c620634a1881bf0d6a246a4fdc6b50e361d7a49bc6b52729136626c8923810e255a486c3a5242d23b649989650c16181435c892291d7199498244d98b9e25941ec84d911da137c48d83af0e36243439594670aca23aa486c5cf07b227eca9348ed89b22594476890d037e26fcb1e944107461dac4d0490d8b9e0f649c8887b2c1123b626c81bf254225da26cc5cf07b224dc4b288ff12661c6c26c8925121a1ad49cd88d5251649742e888ed1d12249a26cc5cf07b20e947e48e89124e103426c94db10f6215493392169f9323fc476897f03220d0ca29892a92ff0f842dc852e926f25947e583e50a3a3c5c49b89050c16183c30285fd12fe3f242c6497f934245741d8928311fa062440788bb067e25fc1c083d69f931c6c395895f22ba23bc92e887b24ce38e43af48eb9212159c74488ea926f0f9428e8f17134a24dcb3f8976926f0f9428e8f17134a173c1ec8fc91b7e3a2477f839b12ee524439592590aca0d0449b503f82fa06a27e5c2090b9e0f9428e8f170ee13f2647d960911fa21ec72bd2672491203e0bd880f12fd38fe91a887c9c63063408384e1298256e20f1c5a5037e138408394c1278e078a705cfc31bf7177480349a58c16183c30285fd0b19268e0be8eeb1369135e26b9410928b4c2caa2493f8b624a1c3e188c924f910be26f8bff10fe4c7c43e88490b3e1594206845507d210bc9e7492f8e5a170c22a947c925b082cabb4913843e07fa486c76b126123762d084551d991e062af91a888b3382c1acc7cf11ae1e02043c359128a259422c808707b223f44dd891b09be48b46fd887d12fe1eec40792870ed626fa407c3e102fa51444db46619cae3f2417f83031f95021e22c8087134111663308459128a259439985670e360eac1ec94988f030eb471f466191de0d661ac8781101e116c330480f928a0f641ac896511ba203c4a2835907b2259448688e511b64c44474490da79a1f3c46b93132c1a26ea46ec92d11ba24cc2708674902742c41939124901f0ea41d589328f03021c4b2894506b2238c4d0899d09c20f6433a46b7814e19bc7184661804e00841028197024a07fa325d3e5284917d6183903e89670f8400c8029004e008449594df125d11664a2896c87b3254448b85b10b5654ca1acc965127e21ec1ac84df08b22ffc1ec435986b225144dd4459927e21ecb6d4359927e22f443d894512ca021c40786b709be2ffc1ac83d98b46586a1acd31311a6216426f8bff0d6a174c2e894d10a7614dc2bc845508b212cc1ac8913121a3bac484435983420f6498883590bea028c744962d0ed62f122fac3e11346537c4d24359a51e4c4c467881707561ccc1ac88d11012234c38d92af06ee1d241aa82e70d261be4455878123c617d440988752c5e192c330834c8d6f1ccc48b81c526260eac94788cf12f2205c3b589b90b6249fc3a48355129a26a434782a101de1ada49fc94524ce24fc98989ba927f4c5449f89518b465bea49fd1cd128a2594043880f041e0f848eb8e89134e536c43e92510ed626fc49f874912a21a3c07784a12bf2161c8b293cd1265475e4a28965010e203c3b584df135a26fc49f891b038a58a493f8535233d203e1f0899d23ae267ca6f89990b3e203c4c78e89132a115476689a0901f0f848eb899f29be203c93393131341203e4ce84d9101e26628ebc99d25ba2654744898f0aca13648eb52dd933a241c0e292dd0e5a267429a96292dd54b7626991d78b461cb44d083ab28d145960138021032e4f4c0fc8153024939ae10592aa928b021c47bc76f12bd049ea528998810f39ac04388f7024e071cae0834f12ca170c0c9916527c211544a2917925ba475c3e34945923247442d793d10682239c4a2943f84224f8a9f0c1930ed2071c1cf89ab29d21f3416e88e6a3af17242db96cf0e520224b1e51659a5e23f2735c08711ee57044b291650e8217241a7851d0052009c8eb88f50b6a074c73551d78b5a5bbc47e5165810e23dc093896523ae064c39681c7073e45949f094250f8e1eec40b925125220d529f0c90d29d2236a948c72d0b62517c9438749006e02e48f4c0df23d224f28ebc72d038e170c22a91d701121f1c8bc51d78e8217241a7860b0c1e1cfc8eb85b32d9d475e2d696ef136d021e04388f7024e34bc4dd48f7873a23da49fc7330e5a26fa47bc0872b8225942e1893f11f2529447588f7038a145c2d591d711b2082c955876911ea23ec22a872d28f9475e16e83c9103e57cc47e493f810e) (ReplayFast.packedGroup 6 0x6430580270bfa24144bf821f12c61a8c4c2c0f51eed25e635b8935068255124b2c96d11be13dc4b2897912a325442eb49799272257c46f83e107c6221c41487a511ea03f40a3806d1d7e1134976866f126925964b6893912c2238c443882912be3afc1e4494d8b724a324a3c5d712d924e64af893785ba237a499c0c1029e12f4b644541874e15020c3c03d030d24c601c8d8c916f16ac45b4871806a21c2495c03529d924a60609648924f16949b949258ad24a7246dc04111b5248e0178d96820b157c082491b8b623e8a48cc0cb1409245e2d096cc8fb701043ed45298ac614a2484c61f1bc91e062d08780920f0aec8f748ff860a359a47ec14f297123ee0a5952891f3158cad848f78c46487a47ace5300ed23ce74c807688cf0b1c5fe40cf819e119a1fdc5b907f5115e1ef845691e3138c9e448ed8b42381a474c5cb2ac1202e0c9880a91cb548c20145a78b4e311a471c5652b4113763af92c509b92386a2793cc8c97169432548c589da4b7a426c5af109a15e42bb92d324d521362d780db08f64e9c426857b118a1d223e6c2dd0f9a0f2429d95dc91b7189ca468236877b0ed422d83bc87fb16e41fe427784ee236c8c88289050e3c8246dc2771e36427414590a884ef09dc46d827104e63cf246dc2771e4a09e4866427784de09dc13a8f2e91b31c94134c8d904d2422c137827720f5236646c96d904f60a0c85148d9a0de41b4144907284d3099c1368268901f08b40098027019646b23e5d10720120bf489747199e7e3c0c17e8f348beb3d9c7b582ff1ec9178683485438a861b2436690668a8740ec362903886e72fd45758bf314ca370c5fc4329860217d20f1d16b0bc2095a0ebc423084106061d8811b2929049e11e8a7a81b316ac06c818103ad048e2d2916c820b05f49b74089ad8e525203bc07712420414044837313410226194876f0652048c2da810512ca265426a81050652048c2d98999120e06fc4b285c30b6e267c39585b5132a115404488cf10ae1ad492385432735048e082832900ee259430580270c0a00841b986b90d6a049c09188e3020e138ca9f412783c6049c8cb94e9131e59644ca41e387c20f941f184cf09aa136c2ef899503c6263a093c6b5024e23c4483817d1c150dce3b7832883c753142254105865225dc482860b0c1e18142fe91810f9e235c92487690b19021e27187ca80ef01dc4b68087040e52941b981e312ca041435a87191426236446d83a50e360d0c0c893a50ec91c6610388e111dd0416a5288e9123626dc47e82dd101e158c080c3432ac606a2043c37303c6021c3b4871911ca0b744c5810511fa0d0c0c888ed28161ca448d83cd020258d2476c9bf0032182c01385fd0b6a246c07a86a31eee26b2472c7190ed2021c472898911cf0e9492488d71052559a472c7190ed225943058605020a1ae447288e111f5239616e80190042373c472889501561ad416e84e307c2418c78688e111e60e9421595f3260d239647a88e186864a6a38cc769010e2384473810511b259fc474437383c60dcc3b78087130a1c6408288f1120e52944cc817d11fd1c66471896509c6081c47894a5120e26640be89650c1618142ee89a10d721ad4803437380ee267438c8077122e021c4c389bb22ba23e40f188e512ca0f94305851d0c0a1ae427186b506e623b406d89a91e2e25fc4dc89b31d721cac0be8fe3027606444fd9387034d0dce1c189171376457447c88e500320f9428e802701ea3c5c4bf89b913663ae4395817d249a401c4bc849109263f8ca05837305b6596a476c07711ca2594271891711f23e4c288897f136605f47b4471980ee25320f1c07703c623dc4b641e380ee021c4b2897703c60ca43b489710ba716b4b77432980ee25b20f1c3e50a3a078c1058203130e26a447c8f172cfe26e20f1c96d0ed24aac4d581e3074a235c414967f11ea4bb449c4101a8b2208a03bc977124601dc194810112c6259426985a108aa174c38d86b52a11174e1cd85d3074a1c622e9c4d30b42525477f88ef01fa159c2e9964b10f51c66104895e89c358ccb0044d789a6168429c85430ba64f54923410180ee258c4b289210202134c2d085d710f6257cb0b89768967028c0db410192ee183c2fe860b0c0a2594080876b0b190ca603b8329096512d644387a5028512ce4b288df09c2173c1f083e30a2212d438c874109ae041c494892509660b742178bff1266249c44086b50892228ca1e44d7896a173c2888021004e048c4b288df09c2182c30286b91f621ad449989ad043a135a38cc4b509b3173c3b844b58b9e144401080270246259446f860b0c0a1dac35c84b5020e24a44998101126112d62708e391f610ca603b8329096a1dac4d244b592be01dc4b288df09c2173c1f0860b0c0a12d4a6f8b510a221ae426c85d710f60e94af944d98032009c07a84e1135a246c06d8e391f2512d603b89a50653248c19485cf0a22168c4b288df09c2006430580270c0a1ae407a84b511ea26b49a286b510f658cc7c9813121e112d62d1810128d6036c48d43298e82173c8ae8770820b065c01380210209078e92489ac820316846ce407789b2237c4b2807702020ca448d8e3903c50ca608089650d6a12d2080c101124105b638d89368203248c0808964820b0494787410187ca147478b897112ee13842e783d90bae)) (q (ReplayFast.packedGroup 6 0xf46fe8e4b1b5a068c2a781b71c8a0a1c114858f0a3e147428d85810c5e094c4a482910ca629ac309824d062e39842928e5127b247948ed84410d36128a126cd5f1c9600f46fe858f0b02093490582c51ca2129472e847314d125264a48e2284a700f46fe862f1c9601241618d4304a60a441888e23064e391a4afc51b0a961134227848d27b1255e21191e492ab18e439349518bba522a4a3c0472b4d242621180b090e718a433840f78c9a03da01ec03d1c9121c628d88728f5b14942398c4887df10ac438403d807a392a07bc51f0a3a18a4a19403d9ba239143d6803d02ae2524711804300ba09ec28d83ef01ee396414994dd17b602b472882c9088e236c72e846d1ca903de07b896087df2524711805d0086055c21180ad052639644ab8e51084e395407bc0f7080500f63d68e450462146c69a803d1cb20a7c1f78873884610ac2168e5127f239521f7c033128e09ec11987d90f16252471186cd0fb6397ca7d8d84807b34d4019827b128e252471182330fb220d43c5803d0fb636146d683ef034624221f7c22b1b5a194c07b8e5d0c4223f44998e511b220fbc31585251cc11f6e0288135010500f66d68d350066251c13d82330fb21e2c4a48e23007a153c0d181b712aa39442148e550fb604d46c289331cbe03dc3648e5c81ef0b2424980f68fb710a472a815b13820e349d447ad9c8a09ec4a389491c46146c6af803904661f643ca878b0fb621cc69a813b12a2108c3d68e510c5a10042348dad01be068c00380808f5b00e44a382330fb21e2c3ca87d70f5a36b40d18081000e002406f83e90309254609d8951000121ce3298d5f0462146c14994dd17b6394416786290ce2108c22388db08de39523edcd5f0072251c722827b04661f643c588350f2a39643ed83d510e636b44b18e5112ce257c7aa88db1cc2109c3aa8e5512db17743b8495f88d211bc72a815d12bd259e7288e59007208cc3ec883508461b3446d88f71cbe11a42398e611cba25963ad863129c1258e4ab844312c31b5c72a4957808e146c2038633080521ce72c8e451abe00e4118851b1a6a0a7c09d8d61010200041678007084610ac06f8e5108d2552a3edce591c8a1f6c4a88d348fb706846af89491c4608ac2c9858f0a3a146c290805d12c21f6c7288047005603440a893a11426110c09f8e548fb7357c01c894704f608cc3ec88351292388c28d87db10e6109c72e8e5502ba284c0988d8524da255a4b0cdad0072251c13d82330fb21e544a48e2302fa22cc6c281df12af1b3472f403d807a34d44a48e231a7e255a4afc5dd0a29255e7228e590d1a24d4201c6d31cb900f66d689471292388c115851f0a3a146c2a7806d0502068c0db8a65152e00f4730965d0a4a1f64728878b0d1a194c3168e4512aa184c4ab8d5f0276000453a84230d36100a4abc231059e29d24aac51b009659ac99e8423121339540a080008d1b1534393403d928e153c03681b71b5a068c1408a65007a25247118231126a3974ad287d9106a1e2c4aa8d5f0d1a36140288081026a3912346ce5d00da08ac2c8858f0a3a148403180c10056012c72889091caa24cc346851f0a3a57aa4aac93501a6255431b87552c25255672889471abe08c42c785811cba129423982cf187924d63ad893492a3068c6d6494992920c9c723851f0a420bdc1ad8e4a92930cac727494785f20becafa8e469273010c28e85210182560249bcdb70346350249ac6312c25248634a8bc68bf317dc2fc86ba920b11c476248ef818254e246fc8df09de13ac51748df945a13dc68444c18b96152c260859a8d6f163c262460f87963d443b14519a23a14647e68309200117f621194288b1b19e46ae91f3054d05161b78e1481571dc4392875c804f0b7450a4021ab92176200cc14500ee00641f2860b07c6009c30285fd00421aec47a88f3098a048446f84fb12c602ac4af820d0ed225c43518985120902ae03b814507c60f9430586050d76131427f896111e6237c01080190b1a23bc055807b00ee13ec4b188df0032009c48280f501b654ea2c6c14511e624dc03b83e307ca182c30286bb098a13ec4b188df0042009c47a81210032081c48280f501b63dba0a2c14512da01dc1f2858d1242183c280930d1c0203f44778567031a4dd4482460f8b1a24840a286050c1625b403b83e507c625842b286bb12ee131427e89630b4251222c6c14500ee046c47a414580ee0f9430583e30c0a05142c685151cb516362c683d90c0a182c0a288f501fa1aec4bb896d11be258447188870f4a241443f92a5263e21f48d3887b24ce13dc00c80210c1e1adc47780ab12fe01ec4b3817d11f23c0436692b08d6f457498989568c1f051c96d806d2c5a23ba1ecc0270042048447a414591be25b427b895111be051416d8935129225b41f083e30c0a21fc952866f0d6e113447794d500da159c11e938112a905164b688df09ee01dc1f083e311ea03f448283d9128e051444380db0f4a258c0a384f928fd163648286050bfa182c307896d12be24e44b088e310f6499c8e6896512ae01dc1f2851d07c6460449086bb12ee131492485151e2e163249cc96d12be25e44b39175110e20a449c86b7126a4bb41d28976927324e44bc8967120a23bc10f817d1f7125e64b688df12be13dc1f094df12e252ac443882912f20f84a6f897111be) (q (ReplayFast.packedGroup 6 0x3b0476f80370dc6179415387e90fda22bc3ca80df08d24f648f08ec68bcb19dc76c82c507a248ca0efc261047200141a8834f0bda179475981df1b1d17b66c981df1d8117962f281df0afe37ca2f2cd79079e0ed22bfc3cf241908e60068261064e08a42a68e4104721bbc2bf80851c7915fe150851b0daa1b4c71b8e3b00e638cc22091e484c30034002835101720be469587e90fd61eac13083271b5608e47158e2f006e37341e7857f0d9238f22bfc2c518560d0c3ab87752cbe1bcc61b448784921abc11482a10a96153432d825d058a3642130c0b91a561fb435785e5090e092412382610ca615fa130c22901720a84112851f0a3a146c3098d910d360b14ad38db71d4a00dc0b583db04c21df2243c5e5017234ac3f687e90cf20a845ed91db05120a1c24386151a82351c18b80751aa9121e05c82251b7a3aac761803702d60c5c2438ed68bcb0a442bfc68d062e09763668eaa801b02e4112800d1c0a097433c8d2b0fd21fb46da8e87006e05ac18b8e9f0afe0a443668e968aff121c74891db058a1b2474d44878dc60f6c311877d111a18fc130425d9d0e3a7432b825d062e15342f2400d9c0a00141a8834f045202e42a68e871c523a3418b800d127a34ac74d8e9d010b03dc393400d9d0e02e43f6879d1bb20f3c1db81e103ea362c09880570211001605c8005001a38146da8e87062e021474f400d800a02e417c8039001a05ac6da400d890e559415440058172089417c80050afe1f441528641006e05ac00688ff05d217c42f6832705521fa43bb804f269a08e237dc51f0a3a08ac32b825f0c26091418f86311c35190617c80b9000a15fc3e882a51b6e36a418b82f9017215fc3e882a51b5215341938dab0c2f353c2f2c2910e4d15fe8f182a2800b001405c82f91b8a3acc0b5857f1c3a0a943e891e30ff20aa42f682e88aff02e418b8edf010b23fc006c7ff0fd60a8a002c0b90542034c17c858f0a36160469587e923c61f543f88005001a02146db82a51b520c5c6e38073064e36ec6d593d923ca537422082910df6128a152c03904f608ca042c7fd0faa02e411282f9006e05ac47f82e9064e17942f8823b0eee013c042826506f208e67158e43062e37e2042d1fd0afe35f41528df8801b02e469586cd0fd21ff43ea82f9001a36f47558ed7006e05ac18b82e91c2e179413d916a801b23fc3668dbc800b02e469587e90ffa1f543f7867905420be411c8db7000a36f4144864129ee36a418b8dc70c2e1b8c00640058f121ff417082f90a361c946e3831f00e61b8c6dd82e923ca53741a08343000a002421180851a5108e605c8d2b0fd21ff43ea82e1044a0be401b816b11fe0ba419383410bca17c411c8777009e1b343bd8b031c2d1dee2bf8eab062e3b5a2bfc57f052208f41218e2b1a32390a2bfcbdb06f2091c7158be51c8501d603980750522399c1888e2480eb01cc2bf803d017208942a781b70c4600ec1ed82f90a3634e47328e671b62068c188852514d6398c0b5877b2cbe23dc3d480750ee50936069858107ce163c252851b0a4a29e462481a308e63a6a039c57f07ce034c2c7851b0b0201cc252892b0f5a3544239877f1aa211cc069803d01720b441888d29049a34ea3d6c0d3007a146c2a7813b0f5a0b4418881b712c20a1c4a48dc10a4a068c5354949807602e44a44963a3c624f24b0c0b91d3636d473a8473049b149412647ad81a616041f3858f094a146c5ed82871b6a1eb474d492b80e600f42bf803b017208f4439813b12563a6c4a4c47323d124ae2bf8073047a21cc28d854f125614940d181b714f124ae01e862f052208f44398265007608a428f851d1256193430986731b5604ec05c805329d647c43f4878906860202439c0d30b020f9c2c784a50a363544239877f989214946944073807a15fc05c82290a36153c07b807304ca0a4411e8873125614940db8a79034634b41a1877e92570a44132803d01723714694858d1b5521ce69e8e9d0b1a38a2039c57f007a08a407b80731b6e1bee1628db51a520a1c5ed407380760f6c05c851b0a9e14940db86fb06220b1453c8bdb00e60a1c1a5877f1a5901ce1128d3d1cea3a74039816b2cda34aa37dc54f036e146c7438d41126e0a1c535457f8c4600f405c82f904520a542bf892b01ee2524292896108d211bc7598ea91a56111c43987e92a2222bc37d496181723d5441691e31a563aca4a4c57f1b6d24d62118670925715fc30a80d305a115fe14a861507ce034c2c7851b0b020c44162838d094a15fc4958e751d0236cc7138e6308e614941378c10925715fc49585251b6a0c9c6d5492b81a616041f3858f094a0a5401e80b90a3624ac6088ceb049a0b646d8492b88e63a6c2bf8871864e38f22bfc2950d8509363118f55105a1dec8f1893d1d3500f628d803d1bfa392c126857f0c2a4de4a6e82c3058a0c5c1888e511abe39747308e491b5a391c31194768aff00f46fe8e4b0d1a100e28f851b0c720c5c3aa8716849b392469a8e4b007a37f42a78dad036e068c1268e590afe100c6af80490586257c4388d19152a0c2c73044038afe093472c803d1bfa392c722892b25520b14201492b9c8a34d409d857f049a39647258dad0346153c0db82870a963944226892b085611cc54a8e5d061624d4730457f849a00f46fe8e4b04a715342bf424d9a6a) (ReplayFast.packedGroup 6 0x3dc343822d05f20c4c006826104d201d401e822d0d0e00344e582a50fa21f648ff8795044a02dc09880df0546389c4f08e7e854711a428d83271c7a11cc71986c10c6e004c4584261800200f402783870cae1b0400d8262844b367c3698d9a830b37042398dba80eb386c3698e16809f000401e8687045a01d4042804f063d05ae1ae9080810b0d848404075800200f4343822d0646013e2538009001b147c28e943a80130a641348bda800b0e1c6154001800a0024000800d062615341178084801b0be4002800d00020c4415080d3059e0a9c02783c106a201d41528dc880eb02e43e891e3127a37b2027c0b91c1a3af40b582a48003034c006800905420be400083230596382415287d123c62034757867b0c621d4c3524001800a0c5400082a10a9a3adc03a804f1d4901d628d93d923ca122c22080739d5e1b4c755400d800a003474383111c090036002822f001215340068e870626021474d400d807202e417c862102d608ea000c00505f20034188831300ea03dc346807300023a5436a8e9a80e7386c36a8e12800302e4152827b0fa21f648f187950f1624f405c851b1b823b2c09f80df00e6139ca6e80011aa103de01c80371b5101d6002800d062608bc004854d010900360068ea90daa3aba039c46f1209005e74d84711d2900367548005001208bc07b86d71d55001600480051b6639dc01b80b90542003470181850fb21e5400b88b301c603746eb8d8908d204b409f89511cf9005e01b82a10172003470181850fb21e5428d854b00e601d473e813f01be11a42388e812b4e552c00b804701ee113a0c2c2f9054a39d203ac0731bae0a8405c800d05f201d40c2867b0c6653841c886a6830b380c740882b02d7258c3e840759c0600dc05c82a101a611a424582cf1d0220ac3ec83d50f2a30ac16e80de80e7375c15080b9001a380c01b82f91cf6189c11d87d10fb21e5441a878b00e63a1473a827b00ea236c06f8423025a04fc0988e7d1b1212f42ee851280eb11a423989651d0101ce1ed8dd7006e146c2928f5501b611bc5098e7d02ba055469d8d8904fa5b2c0ba8922801b153418b8e751d0a003473d804f80ea1c9a006c0370a364f648f284690846003406f87930f12013c69d82870003068c000404f8a3653742218e7f0dae39f2006c13f027639f42218d3a8013001405c82f90a36153c006804f00e60c4418b8e831b66389c73a8e850cf234ac01b864704de1fa42c685e30ef21eac69d8d89065627e473c80091bae0f3c0a881f5042e06840c285251cf64794a6e9549090e2f6a039c0051cee013c006831501720a8428d8e2b1d663adc743826f02d616347558d4100e6537475241df9d3e1494748404f801a001417c822503be382400682f9000a089417c804e844b02e47418e271c0634ac133850c83bf0be428f8521009e38146fc832b04c23832027c039009e1f4415285ef0465013e05c851f0a42478c151834f05ed003600280b905f200346db8db31b8a36d41888d2b044a36a2006c005009e02e417c800d03be0de41898edf1d3e0d6c710437981723acc7438e0906b734ac112d2210549077e18a83111d6d0036002804f04560a8428f851d0a36077c00683111d56194c148862f00e636443098ea527b21a6c8ed400d800a077c3778037009e02e417c8323044a34ac3f487d506b60034702435b854e0be428f8521054a372470683c106a20e1c17b435187aa30aa153c51f0a4209861ad82f6844b08ac05c851f0a3a3a7470e8ed5054a194c3e891e3054e19cc33b86130c523b620efc6ef0a9a4d6a0b5c6cd1d65013e05c82a105f23a0c73b8d2b0fd21f5473a82a51c06013c3668e7e809f0c5c742822b0ca60a4431780731b2239ec16291da801b189411d4005800a0d440278db91b6e0034118834f05c202e415080d305f236d418f82a50fa2478c6958dc5064e36ac115865704720f42027c00d007202e411282f902d6077c1308d2b0fd21fb43ea82330476099413f82670bce1df40278e2906f23a5a130c1df001a00141308351069e1794743857f1d1917962f285ef84ce38a22f2c2f90fce38a2130c1df000a0d4474681df02d60034002834f05f2163c74e85e504c23a1c2bfcdd90afe362a2f2c65704ca09f45f48d3c84c303f432b803901720894a7b87d123c60a9c33985ef0ee61af4027952c83bf05ac0068039046200141a8834f05c202e411282f90a3e14741528319063e1f443ec91e30f2a34ac0ef822b127a0a9c33985ef0ee6013c130934d1be63b641e786310eb6184c3298ed50dae25b4767426184563b0475e86570473147c28e943483bf02e4695893d064e39047178dcd1c7a18c43ad81df026215fc6c041df8172037c23494e0801b00340ef8239064e37e211cc1df1b5200dc00682e1063e00141a88e0d1c120d3c05c82f90a3608e470e8d2b0fd21fb43c487ab0f2a0984698813b050e068c00080df2cbe108c23483e9282e3842130c6cd1a7e385a11cc31f0542034c392823900ba09841e8c2cf07a21d541ca42618d1e19ec37d42399c2e0a246d4854f1a6206dc14f81a314c5077e00682e10542034c28f851d0a9e08a4130823903be0c7475986390cae184c2f6867b036e24dc93841df84c208e42f281de8bdb0a3c5f445e585f2001418b85e50a9a185a2f2c13106a20d3c05c851b1b8a)))) (q (q (ReplayFast.packedGroup 6 0x185a313c1bf0c4e4a846124627837e4f3495087c7239a494443d917524fe3084b5b8c168c432bb40e392a115f9185e9508bf8862313bc34a83108c2b116c1eb45f1a5e61d222f7c0a5244917b60cb81b700da027c0498147079203f41cd88ac896b12d45ff45e78a4a1d0a2f2c3c9103e209c2c6d26725163f9a2bfc5b109de036c34a831124d5147630f83d110621a5a286d31922e9129e253850d218a0bec83f450d86120bfc83a44a7a1a641dc18190ba890f071c1cf959488f715348d592a288eb16c49b044318ad24c7c95293ad08610f6e02c84bd02a60f3a1e8c61f00760fb21e7c0cb02490f0630d828522d50de62758a4a86b709e41ad43618dfa1bb21aec5bd09450d6e01787dc86a331e45cb8c5d192a37bc58a432f8b724b5218bc5b926710c4e18984f118fd0c4e27284ed141d0c462bc857b10a611ea15fc1c50f7d0aceb349040856303bc25142a789ee0a9a157c4eb233e49fa153c5b10bae08ec43e42a5a4fe4a420b5c16b1e390a8e0c1817b155909860bf8b3e84bf071cac141858752061495c425d8b4a222212bd0db21b21b2c86f425585ba2822129c6ab0539093e943945506ed05ae0b590ac849b05fc52541fb832e081c0fd4245970a551211dc5b10e52161492893850e8d089640a881e830b5b4440c416b850a41c207bc52108e902161a390c6802f1b2448d400d8e660e841e3925b2826209a004c1f502aa0872000c00d047606140048001007a0d74042851f0a4203dc00b8ed081ef0614004800d000200f41ae80850a3e1484b6180178e4a0bdc18f4009847600341228009001a08ec17c8017010a03dc0b582330fa61fcc11283c10a3e148416f813b064a0cac17b8d3b1d02389c69f96c2844b3a6c3648e9c801300340c28085000200f41b08387070230ac2c9854f063e002439288790402587c11242459d7a1b24760423b830a000401e8681057e489c000803d030a0afc12283811856021407b82f9002e05ac11987d90f2a08ec3ab8681056202d457f824d0262037c23486a8849b153c2c982011b260f048e88b80848b000401e8185057e21da11dc2bf055d089676086cd1d7506160068185010a1c9419141df88864df20b5c085001a05ac04281df001a09120efc085000200f470486290d020afcb33416b9c3a1b3470b408582d60214006818584ba3aca0b5c253010b005c0068001007a034c2c7851f0a9e16040428239094a05ac15b9415062e18540db818517b60a440ef86c91b89077e0ef8e7b1d220c9c71941df8a3611cc6248a770a4a077c0d18d54830b153c0db80d30472146c6e08d511d8a3a0476e8e9b0a4a068c535829110e105ae042800d1d5e1b247594085800200f48358469120e08943299663002e003428d87570ea638ac6a08db71d663adc09d802f2b1e014c3ef87e3105e1e2c7aa816a802f005c133826f1c0a005c139827104de000401e8d3d1d0e0adc30a8e96802f005c0428e3d001a1b247204085810a005c1328001007a1a0415d8635049e004c1598907071238aa042c0171bf209ec714401784ca0034000803d05f2146c0428037030a08ec8f68653002e093413d827d1a7a537474d882b0d921f646d18ec70f2a02dc098847301bd09363298017048b38743648e1a802f08b428f851d002d08ee0c2823b04f609fc74b423b9c2e0a247024185830a17b4000803d030a0894132823b048a35046aa82b723b621cc6a342458476000401e8185044a0214132854f050e3a1c15b91db1d3e06dc1268e9084770c5c6a082871d0d08e62c7851b0b024f648f2844109450896116851f0a3a1a0431a8612830b194c0c2828705163a5a0c2c653030a35341448d3c830b0994000803d0bee011412782b70ca63aac1328001007a17dc022824f056e0a247434085810a194c6de82891b69021617c8001007a02142f68d29050e36d2042c265045a147c28e851b01ee36a413f827d1b7a34a48f6865329ba35dc6dd80b70262189c11d87d90f2a037c0c280178d024bea006c017001a36d200bc00d000200f400b91d313960e1c743404f84e6278200bc04f01ee0034000803d05f2021400b8e051b163a1c13380b70262015c15f82331d361f443e989310f321fcc08491d123f9005e042804f01ee0034000803d05f2146c74382bf070e38146c58e291d3602dc098865710561b043ec801b0f2a097c06f8469002e11cc4728e90810b0034000803d010a129c7144085809e0034000803d04aa3a1c0428009960600220b5c08312ae3a9203ac2732a8e2782027c001007a003428f804f1d1a3a1c15b9415094e39d41978e28809f000401e800d1d0e0adc0b5400d801a000401e851f009e0adca0a84a72102000401e835d070230ac1e08e2f064e39e2027c00d000200f4343822d0a3e147402786570c2609146a7404f801a000401e8687045a147c28e80750c260914124862f009e2f6a03ace2b0c9a013c31f800d000200f4343807523a62f6c6db80371b1e01cc05b813104ae1f7caed8791244501d6000803d057601ca027c26f051238ea006c001007a08b4069804f00ea0c8c16a82390cae003418c8001007a0d9c715832b1d410036000803d045a1a1c03a8323001a013c06982d50472195c134863f05f2272c70482a50fa247fc6c782571c5501d6027838700ea571418f4075800200f40278387057e) (ReplayFast.packedGroup 6 0x26862c381f886a30efc2918350920f0cec48342a58e5a07141e4881f104220543dd92510549267e0c1833b0dea0f3423a8820933b061461148938306224a4ccc34303524bd4aa249958c121af24c7c7092b59262e195909e931305f42b185ab035217c43d8868f234e12841f385288be305f42b185ab03521ec43dd92510be121ce26d8872930f060c3f542a5854a0d523d9c3430f6606a24c2d3b30e9125fe92888490d2a515c292955492f3509c08f802a86ef5a0c1bb49778e364cba4b8c5b70bbd01ae08b806a8d2707140ed46218b620714396839d2576188440f8821102a1eec928837706aa517c957874905ce19dc05c869328b525b6347933092ab59fc69040d589ea0352498c3872bb1245e2188c768edb136c679443196261dac48b843122ba2e543b6893119311db63b6895492cb1a5443c4955992e245c218876f22ba25545e74963a96a0b324abc0192655185e30b88ce8edb1db464a4917886248746348c99172a1dbc48b4949847a55f248bd311192910c63b784311625231606d88c48a8b4a94af044318ed62a2c21885451929213634a84ef109910c65458c9712ae25246438c95070210c41d88c332d7e284c48b8beb24ba21f492885af047a3264395869512c31d0c377832288af191422b4431951632542188c9892af31a45458c950ed6252464b8567055e321a4aac8a11a4125263b7894885430a84a82494988d232540068b12920f0e7417180c707891796716887b183e14ec29c9348844b028c96c40c7844a0d4a006c0c71292169463b839d120e003497585e492371694a2e400d990e031c4a4800c920f284c243c90728b900360068b952622313a006c5a5001a284c4aa8956801b25b424385a5001a0d0448d834f0b9e25944b88961249e258c0c2497181de133c2de86a12b3a0d7465985950e125a924b2c96d090e3434ace896109e22592243c1c50b4a175c33a887b2a822f4a006c487001a2f4a4b6cbb712cf4c4467f496599c2493c5df49619a464c445e84949818e179490e89491729255e5e984f70ce925562d284f72bfe4f324a4d311193124ee09d9032910755cc18e47c58e661cb469145e5818e2a2c6e18c98818f2c4c63480c7190e25243e285e48df70e2c37d45e5910631dc49d89551426326464b82dd0bc9220e441838912ae30ca49dcc9917d60e941a0893a8bcb0e942f248839106258463b496389be4a9c5e449619932316c1d2833b12770f1c40f882724ce4a2c7f38c969107220c4b08c76910731dc49d8955110524ee1c586fb0e4a24ec4b0ca1318b6169419d9620927716f435080ef2b3a57e435f8c5b127625566df8b94927724ec1a3911722321b1488d493b96f224ec101965522ed1f164a487c5018d2546a0188268f9b18bc4aa47c592a206fc2d28c7707461f1497687cd17d6284c6199401047a3e6a4abc7090df5254663b969918b525260638c9922ba2e543b589318b4a06fc1d792770e56325a488c4df2c6506b643e961c818f321c0d689111516031c5898c9724ba21ec9338c99249231da063cc69018e2c4a495c4cd0ab24e2a063ca8b018e32623fdc48d05a9031e92e887d24a221ec93385a507021c6c64b872b0ebe1abc4fd8c8f186656f464084f1018e2fac11e95f7064506061048180835b321c3b58911162624ac92e85bd035a331462186a10722336443d926724ca1ca46a941ad85f206b41c487090df6313a0d6c19124ba221c414887f254a21ec93388050ace1c6c63b834303520e949329525035a58bc0ba833307961cbc13887fb1ab924ae55196ad14f124464888b1283170e942b383c7031659ca488ca8b0a8b497443f92a52daa316a218d5e71729063e1d681c71221062e2b6959e81ab551441287a310464a9416e807b0a8a4b040d281490862198c0c5818f02f2035248dc33b073a533495d853b0a7245ec40f490785ba55a2482c2dd25d123fe932834322dd23de1e4925b1046151c29c931a8a8b01ec2a283cc91d70a1479b48e585aa0b2cac49512819f033c0a248bf871a383a457d1e70a5d2226a5993b490f31cac93088bf119d15ce9db8573107d21de35a872b0b5a1a5422a9695109622f4a3c48738ad201fc4754871840e4f4a151c5b525a90336032854b0b361304066426185460984520485386760cfc53348359fb6434c18290ba906344d488682fd201d20be03b85cb288d20ae2b2864a903734cc5b8815e90331ce41be435b88560d6a406c3e307ca131403b47ff85d647e23fed0c71fba0bf485e47f98616408a3f9cc3f18822c0461d931117051fc627383e908f11faeaa68c5a8fcf0eac1d78b9c8fbb1f747ea90b7060a42ca3eec7dd1fae0bf485a47dd86160bfc7e947ada206448c17f915e8f530eb4ae341d382e2074a3c9c67b23ed0c063c987a91fb60c0485d47a9860e0bec7ec4793a0ee53947e3477f85fe380a2d3c4550b4d1dee0a081351ec11de62da85de80431cb401047758eee1dd482d801529cd1dde821904105fa3efa3bad05b2a061bf208ec11d23391dce301920e8eb70dd49b6837a8dfb410c80d83071f7d1bee39c86ed8b7a572a354c1c510351a9e0c28bee8d4b083c04b81ba8d2f0bb437646738a0e1a842504641a97a4c4a0c2c18516d9189e2d1927f09d65012310c39d25720894b434617902e0dda0c2cbe10c42189c39681bf030a)) (q (ReplayFast.packedGroup 6 0x32747698b9a818f009c20880c704b207fc1b0425584aa5b9c62841ffa2ea21f43dd887b24ce16ac1df83b503fe0ce427b8a5d0cea31420ffc197040607fc07e811b2726535a1b0cc5d251e31aa12cc5ab18c2327463781830a19062e19d916e818f104401381cd018e062c1d29175110e20a42d58a5d25da2f7c6df84871411062e52e8c5c818f065c6308c9d030645d443e88870f7620a43d281d52a9e2fc46df8a1905ba13dcb5096a2804f005c01380c7031645d443d8815239a157c38485ab06c226941c885ed28922e2a0c5c3bf018e005c20883bb03160e24013917510f6473400c8361074a096410e905084b30e241df83bb2aba45d4443882910f647342af85ab134a0e941c4944925da09645b64361a3022e6a063c0c70822009c8ba887b102a005c38485ab00324bac23b84ed072217b41b08a0a8bdb071439983a1110513b65018a69185111de8ba88870f4a20a443e87bb0e1216ac2918c6f143225cc0e2869305ba13dc2768c3901a632341c883230bda47949f440c7802e10440139175110e20a438485ab25d6031c23b95ad074a121c97689f288ef16ac1d284871405031e0cb9175110e1e943848a1905ba13dc61c93e7191a570c8804027802e009c64e8709172e0e9c9c8881f25da2fb4ad688ca804f104400b8c9d0e124bac013847718d6031c17096af119511de9758a15004e1c241d283c9103e208493387bb24ca15ec93588cb27ce322221bc3490799104623b8411086e297453f44378822005c3a08436898b03bc9f44477802e1d042088437074a1c245468a7322ea221c41492ed2b5a298a21bc17d0686064445d896b12d21922208ca9102fa0d0c0c888bb19390fae32a91b2818f071439983a1018d0d8616e85ab074a0d842af968486c30e4438482dd074a0f2440f882124ce1eec93293130af61ca493586ed19a10ce619c81c526024c4c50e43399436297451041e78332022c0dc418b8e721c74176836082ef0e44123832281b316f494940258686062a00bc025141e17c42d580172afe036463681c5193e0e8450b96f507922d8c6b7881f01b638b46458b99040e556a06ccc6d193e0e841e489b9151d005e06c88e701b2009450785f1002e2284b1289e2802f282c00b89c28253268c8324103a66a00aa06cca0f145e036416e88c281b3589453c4025933e009453a8c9e804b17c450787b3133e327c50b9625004a099450b8c9f2c4a0be428b83bf074a1c6cb7283bb070e08f45cc81bf272246243dc8d6f01b256ec641856109ea04a4aec841105c20ce44fc87df0fa608cc80e85dd212d03fe277856100fa19941f491010f4210da012c2dd0b560e9438d8765037e079c0128193272246241a0918b0f3e1ee442586af0d621acc4a18941183615dc39780d9098a305406d84ef25ae460c23b8177020603fc1f544c58a2e13ec22e95bd098a3034205856102511d9638d83a505ba2df452b92ed2536207c4128bcb24ce1e8c3b286af13ea2f142779183220203f403e9199178127d6b3d95bd01fa27d45e049ab89f64d524cfc7b3141e17c44cf88e72c4a492446a91f5135528be2f88a18933f1ecc50785f114320b745178a952762267c5d24a9585ba4c9c1cd83c9104227f46304a2f8be2283c3d98a1905ba1cc4461d3b117351cc616e82072dca0e1c81a46e38b56230a324c5c50a2e06442b1871b145e1ebc43483a506862014b1786491e2a0ccc37187b1234e499c2d58a5d0e6249923d9ca95151e17c454a8c9f0f660b741d28a2f068654f24e3c34b00f25ae4aa247b3938e0e943d94a958be22a5454bd67f2aa6520254ac5f114f22862461c8b5118623e253cca9102fa158c4cc49fd830627f253bc3a118d929d652e8c5e933f0b744cf4a698742121a533c8212acd2996b3892ec94af0d045be4a55868249624c4ca570ece082c55092ab2dde2a7a152c5092abd005e395932307421ee43e182a524ce232400b876292934aac1df876726c64c9c07e839b19161c6c9978c9082531c6c2e29173032604a22f8ca0f131217c464f8a5d14aa4e4440f83a525da317c4a48bee94bb060c5024a5594aa2e624a4c949186d295610887671b7e1afc6bd9579207926262f88c9f141e29544c496c5151d295638d83a50ece35ec3b288d1254a2a3c517c563207d26261d287b314bd17c650785ab0be222844bfc72b2c0a492492c897f119e0d049288fa329d2173c34a88cb18ae25245f3497facfe492446792511f46294c34a820b25562a1a2f8c5f112fe5b1454845f18be24bac5cd45f19312082c9558c8d0d2a17c45484a2dacfe29524bfc21129d24ec416c943f0376305c051897f09ce303a4c4ca610be21a545e38b870a1203bc4c44a0f877e1dc2398c7312ae9281619d96768f6705f42b187b292ff06fc2d591791e4625fc3e349fd8dea11d24fac4f52889031e06383c8929308444a449e18cca10da4e5c34123a122962b088a486ef205c1bb47038d3e27d212cc23d0142507453d825922fe0b3415687032b5913b627680db1bfd217e20684d110bd26fe2da89bb89f64ce24dcd30b264526de24084910b35261e2918986863f494caab422f845e08a418f49b58ac629724d6c33b04a926563018994935746044f14377a4a20dda4d4cea91d561b44757498ba18e262c86a49a785ba0b644fe49a5a3022e024d1c59303f1) (q (ReplayFast.packedGroup 6 0x1ab442a8455081a0284acc40cd819a26ec5e640cd89ea10349bf84ad025e1b14219401782ea005c2bf87690552228406682be802f05d43b480270afe143c0ba801701aa06a45d28a6117b20cec0bd85b108ee0f3408088210ad21eec928847517864bcc37792950a7511de5d28a6102f60cec91587251fe61b5c7fa40d581aa06a60d48a5f115e2e8a0d4d605145903562e48ba514c22f640d483cf01aa06f423b41a9974a142c2848bc304aa15a434a81a88aff05d4b78850e8a7724843a4450f82ea1da40ba8027002e143c5ca8c972762272c4508c2105ba50fc509450f802e143c0668a8a8a1f009c00b8b9482eb009c50780170a6205d2257d2a3104905d63be8b950b4a05d4006447786922514447435f86be284a1e7c9f113de58144f2435fadc20032193c70f2d6e51440dd93f708ed0afeb4c8a9a85535a6462f425983261594278864a84ab2f1cb028ba084474a6454341e58b4a45b45c441ada80e07943dd853b035905d627595ff230103361a191d0804f1acc3b4802680ef0e9447f40278d66589400b80270d6601dc0668223193e2a3c53b96f102ea317a111c6b3019a005c013807704aa0964111825515020efcb78839318a20d24b5e942084b331bcb18882115220b7415f83cd191a0d242f642559432282c1d0963110420f241e3955306925bc412a4223874258c453340cd802e325c00b80270d6601dc54b801719b217c45644077ac4a088a00fc01f00ee3bdc26785b30a36143c1fd8321237e4904066836b06be410481383272841088e12c822305525bc454788af18bd0b96b26918485532a5c11142598446096464b8a130e624a7c4d6948084b3088c12c8941158d096611188e71425088e2578c991432088c64f9327040e0e6c0cb82a92c4609641e488210f7615fc64642a9840e16cc0cb94c32a39088eb4b9327040e3bdc2d99679032e530c28d81cd069e17341fd96b7112a556c03b801f2c9a0c842ae924100ca033401583cf08420dac1af80b50c7e51bc81390312082415482c82230cf20aa46428c6112ea1fa433182e5111912be5488c992de22864a5281cd0b9a12bc4de8cbd05ba05ec1a483cd2d76208403d87bb1a2a07543df80db1a3512be0e685cd01ab035440c817b10025af40bd83430b6216cc16e83cd138e266417496bb103e208429b8c1700da21543dd823b0cde0754a43812f095d20662d882e9196120062d8899905d215a468540d59dd611a41a1880102f625f44bd80d5195920061a1922b0dde11d44109544835305ec2d892e1035215ec4c247bf8a0a0fcc94a86ff0e4a52fc199477d8a6232523a3c531142505d61a4817b02e91cbe2d892448d6722ec0138017141e14c45098c95001a58ac43d926724ca15ecb70450da3ce0b3a269d62b2dc2134c43e857b07ce4944ac2874689a7036cb1596e110fa15e4424917088ef44ac39343338a360fec2dc91b12cf90c8638f92a323624dea11dc51b08a608ec2cd4311a5aa1cf48d892a32b690ba606d83110f7d009e00b8477004e0c8417483330416556473587670ed2143497584d28a1b07842d89249119e58c497589888667005c23b80271cd61d9c3b48c87192e16bcb778c8e864339ac10587670ed2078417483212ab20ccc4a484d395862af455c83a5277d0cce2d8897e86430ba4735820b0ed2078464385af064225fc4a4432192fe2b1a174c7691282082caac8e6b0ece1da41d283432cfe5bc41e38175103e05ec42a8cb5195e476465541798b0e4a5a013c01708ee009c2988a0e82eb565c06b4027804e4bac5454027804e325492e8179110e20a40ba83c70692316a0bccc9524ba221c414887d24a200340138175078e0d2c634927f1866325c4c78bea82eb0e8463440d7a4b60f1c2a3853925ed009e06b83a5004e14346438c951516031c2d78c5b191e220cb4340d7804e0d0c1d292891185009e9758a8b004e1c242868c8706860e9494489af136226cc0c8871b0e7207341c48d6d05f216bc1a79673078e568c2bd872f103e20840bc8175100a1eec19981db05c20ba462680d706424d3c40c8801048e0aac90a877c804f250401392eb158d009e1d2850d190e16bc3599249004e524446a85652516175c26992eb158229ac9538ab4928359fc64b48c3996e22be0bd8a048d674bac4aa8ac488ef0efc35988bb0ed21d9c10588c3191a16bc4578941072637744a18c6f038a589c39684771925250e10587670d7e35ec82c494191765bc446148af841632343b481cd12822a442e687690b6607344a1820b1dee556428d876700ee065c99396972c9e49d4a6788af019e053c0a982cf2682253c01549438a3656249024941993e0d0c2d9851b0b9a48ac38592050d2a412a461c017193122ee00b8a0f0a623262441c4d312a1209633387268f43497443e925110921e82405d25d10fe4a94b6a8c5e8f67131c03b47a189d61a54aaa876587ce14ca359ce6b002e283c298850c8d271bbc94c46498d363fb2310c5072c1517c600b83430c4117b6b5b8c608a1b11a40068c9488230f9c20844ed9342177a272c2e1101511de2e193fc8823114c24e435189ca4c0a19cd69f043a06d212cc2d717e104a60cb85cd284e25e4094802a83ff006401540278e56295200bc0170ed2009a063c11b2d61009e063802703fe0d442af85ab14ba51245c441ff98c2) (ReplayFast.packedGroup 6 0xc1c7f4426b84d64244789828d210d09ae135828105063d12135c8eb222d05ae0b5826b04da09e4789426ba1223d1413590ac933306c42ae498f8d0e46dca7982b4862f479c18b91e4931b173498448658532195ca6a45758aea0a7a0c2c86515a503960c28afa81c3012402684a48007038400180e4931300bc0414001800235a24c2c13b1f1925fe75b8ea50a4a36da207c40f20ad25f6211840492f7108c21493b9228525e6096812092eb056c82b494580b225124b9c447128125ae0fa88fa85270174149894e92d3042c25486bc92ab00cc48e83c092a311048f3494f808605646cc4949800e020a1e8c03b08e60f448ef80e4928b054c0564943851e30724a0c64d052a4cb2490c0b7025e037248cc71b230d244625e91b691ff23fc16e82db181123fe4d38a2691e31c7ca6a48c38086543245dcb3b16862cf49df8b38915f56cc5a1488f9616223658483a11631220e58582dd139921de6a28b1890db292cb7b8b26907320e468784e71a2d21964e68107162102ce93f942d0165215e2d68fa2873f215c678839f19a9215e1d383ad19811a262b88688907f005c2d785b119dd20969508cee90471d9c7358cf719de1cf622a86b509aa1cf20b2d3ef02c90406661810110331354b4a4801838a1cec3be457d8c82321a208c51707be10442be446b802e081c4508ba683bb05f428b81c50b6249fc45e88c7103a1f0443281dd08d60f7a3d3c5170b621ee43de87c3103a2184464845307be50643a4406f8e3606442e2885d10ce499c434878313f61d7c32281a7247a1ac4436806f0f4d1efe0c895e1034e48f4605806d244a339a3bec0170c822eca30bd3130756185a05fd313075602fa31fd313075618fa39ec5c5108e215c467969309591aa600b8ba7143e33243548cc28aeb010c9e0401f8e7a15d400f8c9d0ed606fcb4d473d819e15d63b485748e770ebcaf24459998a1164679473199a63334b2c8cd68aeb007c3b785748d5306fc043465f9c5a3312303ce2d2c4d15d633180170a8f228463d4087810e1ad4a1888f10a8e2164469939a803f007c3b586a9003d15ce35a8c748203546c661401f82021dbc00f8c5c8a7746c429d453782fa4a64218401f803e04043b785368543034c15045378a6e232a2b4c45b2d7d14de29b81a1186a31aa29bc38302f60cfc7f74101803e0404067447589b608ea080c65f02020d8211dc5690e3608ea080c01702f6198c080847519fa14dc514876704164aac67b8cef09aa1ad46ed8ce50a161cc229bc101002e11d467e85630a2e198c2e2817b002e064438d90950f5e1ec493388690f76102c97981d50ebe036c3578cef13561ad467b44758cc61cac7568311802e31da080c10103e7005c63d41018cc616cc00b81f302020c448e08a0c8623005c1888a2319ba1d9c66f833389aa21da188c72b0b62005c2b483110ece0ccc51243118ad21cac2d88017062233a4199d0950d2a2612188c5690e561ad4206883f0aea4b82080c017125a3bac0808a2284771ad4206857283e716c400b81f305d231ca0f9c66303e63bac00b823b251e32fa11dc5692b2605ec23a87b1212907ce1fd94a50b66146c0bd85c9002e0734775823b0546556c39e873b0a6e07cc19986bb131a13d46fd41f3aab6117427d81cd0b92181c20d831103e6131a29bc4fb0b921abc9aa895b0ab20c4211dc1cd0e5616cc2e480170202337c38d89fb0d6a138c46788d104764a949db8537212904063958569212a04043d847318d7e401a397c4fb26ad1ace2b18fd08d5b1ef446896c0803f007c3b5801f0d531da406744bf897e157221ac1350869007e00f88ca8d2f4a3c5de4673a43a2e5a1b0c01718a5007e00f867306c23272339c673003e2a348ae8b968ce7007c067c01718f1007e00f876f019d14369478a80819f005c067850d174e2ef49478b9e8a1b0ed400b81fb037a31f4631968b18a5033e00b8a9d15264a3c559401f8ede005c5c680170c964c9cb4b8207073603f400f8767255614340678ca9194a25dc651450d9a0a33dc4bb8cee819f081c3b39697264e198c39585b1255603f41cd801727b61c6c467925113fa1d247a7868f0dde033c643932f19e5033e95585c90a3616cc77b928d2ab2033c0a7850c8cc7005c63e401fa64e0e6c10381972d2e07342e4801718a631ec5068c7d0b624f6c17488cf18e627f444a955b003e31da32fc0171719192e00b8a828c7f0ddc46745f1a8520b522f6c23d053115de00985768aff1ad4488457b8b5616bc6434165aae205922bbc46127d914eea30837a8a53012c32f450f81de19ca1e0c03307810f4623983d088ef1cec34b440f82a224621efc5ab0a510f3e2188b3e879b012c99e42bf87be103a061c55501850aa6101965484ab3bb478281351dc50916377817883534c4c9339626834b0bac9a741758546107490d41018b624944b2040cd86920692013c5b10d51005e0ba850f004e005c06681010ed216ccb5482a8820346043e788d70b665aa4924969918c103360668769173103561089536819b16ccb54874124561bbc3978ba5067603341e7872501a903362d885b305d255141228255103e2084411857b0aee21543dd9251263e076c3a280d30d1e372c77583e7019a2f0a06ac7410b6653a4108919704aa3bdc824904317861a54a2b85030cca412c45e8bcd16fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fc0e287be84772254aad882519fe338467987c5047520960e285ab0f7f158c0be88b503b21bbc3dc87bd254a21841ef83e7262a1efa188d31315390b9e3b78aa31616197c3b7882506b21dbc5518a0d0b621dbc18881a1042e2a8c17382e917662ef444a955b17622ed403d86b50d531afc78644598cca211443942e78ede2a8c00283110ede068410b8aa30e8221341cf88952ab60b9c3548cca85cf06fc173818d10465bc422c8cfe9047158c0be96df250d0e261c48c7a901306fc5d3431186b21dbc4d9876f1012176c2ee8aa32d5216c41748c2b070e208c5de8cff19e2332c28b831090470e1cb54881991422e9c5db8bb30a2e1be2404c3590ede2a8c2d881bb156629644e282e9037e2aa4043955b15551ebe2b98c7c8e634c4c95a87308f4f3c1c49d8f70835306a43b6caa3160506a60d4865f8b9e007a29fd2bd03b114f629e853f276d171e735883f038a1ccc41141a983520d62235c76f0ed231ea208d6f119f90d663b4876f154631ea0d4c76f03510c460df85c70b621cb49e687c70f76494442381db12da1d220d4c82506222a8c0d494e9150639ac28485b506b22ef420896b719fd10460c685c7082205f495f928525e50d66002846b06b21cac2e28e6b0a1216c42da8741072a03bc3d384110cbe1a3c25184530f5e5adc3b68ce08f5f06fc39585c50b623a4c43588d525691e9e5d88bb50d6a136c9cb446b800a39ac28485b10b6a1d041ca80ef2ada1a3c32f96a909610d667358eeb000a1cac2e285090b6a1d041ca80ef08d612c42088cc519e60d649dd44b18e5617145d38607176d11ae2da956d082a26ac3c99486835320941888aa3035211ac30e8005076e12c45de8ccb07524112258cd71208911ae55185dd0c3a085c23584b113d111ae00283b708d62ef466583a9279a447c79c87c7027a48c2235c5b51ae23a2c23586f98e5617142d881c52626233c3dd9251108e517c4b68fa28c3b21c454144b1914228aa173c07b19ce021c66f41a9862206a455182e6866f32fc11d8cc285cf26cc44a8a5f1e0d06a65518c2b0bba209418885b515460e1ca9a81a91456287c2e293130c0e499c51641a9870e177455181a9199606441738cff10323bac67342e782fa52a495f41a995460e1ca9a85dd0b6a17141738337103232fc0d48ce0866f0e1c3038819197d0b9e1c385b10b6a0be477587a7198a071438d81912626185c1d588cf11a2234c17387bb102e4944404885903b60d544428fa3066e034c30e86f90d1e1a444dd84a3115633cc22991e30d6a138c43a84b08f4f171428b856302fa1b8c30386f10de626044c1806f0e3606441ef92bf07ce1ebc9c4844a8c0f07142d8817d250e181c16487a690af0b6c03c8f24904b2a8c585481989ea01ec79d460794ee4b92188c31115461dbc585860719e206fc3a088248c0f181c5858819156621344978a2a90332a5445e87b5a4ce4ad2303c7b518e50e7e678839f1982571c3038c868f6b16b434a8b0b000a197e0c695350e9222f446387b5257e5bc432f8cfe86230c44551876f1032215c52c892f842206ea42bc8710ece2acc55485d3155520663b78aa3160616c440c8bb305d227a240cc5b110e22aa417489c486232a8c3b78b3f10320c445c641dd97661cac2e281dd2de22eda188c00502035bc463995350ece16c434a8749117a0c440808cca86231d9c2d881c5062233e467f8517125d0c462e281dd0621206656c8b3b16861d9c34a88570e562cf4457881911792cfe3b78aa3167e2c0a5b1c5b1144a0ba46788cc103224c4c4689267254a589c95f857c944b28ac5128641143d2cfe63985b105d226ca581c76f16152b261c396e4958f2b7493f8ad695472a2c5518ac7159229aa580c6b5148d2b26a74872b002e59cc51d4ac794d6239c54549d1802e520416e89d11a5e2722562c0172aa12a8e5628a8a953f494454f8aa2958b29ac53c8ab995722a52561c01715fd2b0600b8b19157b29e43b380170ba62c42473c01711ce273255cce5711792ad600b8b571642275c16e818a9547005c54a945716561bd45b24aa1802e566a54fc6951b962a5e1f3884924a2555254ac69510ad062e92483a50315223600b888c9527138c9a84a8b8ed2297253cc017161d0a8e151812a882305f42d881bf03b21ef43e18861119252142084a778f7a1f0c430841094eb005c5694a6b802e2c62534c139027e3b82533c13d1eb5297e03d8c7094bb005c58b4a57874e2b4a52ac01715d128be00b8b0c945b589c509499b83c2086a146c28d1335245633d92388f671ecc48a4a1b860e4452507c14b2cad1fae3f5898702fe28ea502c16f05dd266e8a38f43085644fa41ccd0710711ece00b899a8337066cb2943e587c60f943d949fd80364f124fac01505dd00060008e6693df0a446b549e58522111c02294e29397086c82b49c782ae5222079c0c5057203ca4dec07b1e11145621185149373193448849b3941a26c600b89cc935f016c8d1482b832620aa4d6c0452a05269e0ab9056934b161c93d4945808a25cc2238513015a2514a8049a38b0a2f724d0c5852755267e2c393f48403065c100493798f223ae00b8b148f1f24dc74346858d061aea2fcc64d0d7e1aec2fc868527061e3a46fc4f511bd0a361469141085a3d02146c42708523d1213cc27921060bf47e6427985f6) (ReplayFast.packedGroup 6 0x524433a81db03b245d429a84df017200dcb2f88470f56104a1e1c56714750de61bc8a44873f157c500431f8b460c7a1ccc0190cd90e56904894c8713001447543878a2e16a44234365800a2c521aac3a928810d0e1c18b08864b1cb4192433790c615e49784325838a207218bc0db0d2a1fc2180c343067628f2173c72b0e662cd216fc01718e5071e0e38b2c8593005c16f40d59082210c42a91a701aa12b2162d46d14e1096e395847483bb0e84b7a41a98cca28da080c05f237503562b5852a817f4c4c67840bda192448c369912081631ccc1aa408b8e4623c2037c05b00be46fa002c76900de001405e8a5d14ea29ac7358abc80df1da40028a5d000a239c535400588d62c0c2e7801f0ede001403780bf0e8202f43b7808b02020772045c76f0e820e5405e85b51cd614245de96f1096101be05f85b10ede06a40378b63144a0ba41a28c0480df01bc04581a901621d0406a876f072a01b42da85051dd6318c3a0833703224c4c37c88d10a6a4c6a0d4c76f0e820e5406a825b18c503563b7806f00da332c0e2819101aa06a215fc56302fa069a12dc23d0c7d02fe04580be82cb005c58440bd82ca096c54580bc84b702f400b8b192cfe02f20b2c0bd002e022c51d40bf8ede2a0a05ec769017a02fc3b7800481ab158ca11817d2dbd02fe3b78b0b0ede0e4c045806f00da02fc6828ab31996063441181a8817f1dbc1c9808b11420e7c558408b8ed2022c05f806f02ca02840518a5d29d2005c56082bf01aa2b3c56d825b15b90afe00b8b5715fa2d3412dc69505b2139c3328a9f2a85035610894e9074e096c28180d50bbe167455c801716422bcc643834705b21bd41e292e31e9d096e395801704b6174c54a8b2315ea23241a382d9262d096e00b8b21169e2bcc35a834705b2183a0b2c08b0ede0e4c05f8165002e096c52e82bf13be2ae44eb42bf85ba005c15f8b2b15ce2d5c99382c5073620841e142bf956a492416288ce84b726cc00b8b17057e208400b82c504b62d5a162c4ef153d0afe16e8aa10791096e16e8017074e0f24410925103172a545874165817e005c0c5820715a61dbc4d9806f031617743b785b501160e6405f801700da0b740b2845d0592096c05391952b7a111490594fb0d5e09a4a6c8afc84b716d40c585dd0ede022c1cc806f00da02fc1c9816508ba0b2416e85c90476096c180836306ca166c2a6851b2c1d096e16182c5062d08ee00b8b0682cb059400b8b1082cb138c0b2418b8ede16d404580bf002e01bc036955b0bbe133c90c818b15ca27740b28b5c8317062c20882dd002e5204573418b8b6a177c26788952ab6005c036823b064a273c4ef89d9081a1cac1d386b50ec6233c46888d324a24c7c42c84ad0ad63d3c7d186ef0dea284c75183e708661b4c0c5423b8b6a177c267955b002e2c440b2c2dd020e051c3cf8aa1152502fe04580bd8ede197c585408b817a005c0458769162d02f604596250ede0e243b787691a0a33246978bba8117022c04bc76f14d631f2045d6f1017e2b2410892cf2de24bac3b7806f29d2028c9be80a1076e022c447809726fa2ba416c934b21c1025e59d83cf11762ce41f4850309ce455a045c76f076e1d041ca821100de022ca7480a3012e0284479801705ce29c405e87b5117a2a5429f8cc102ca185c12d86bf0f5e204a05ec1bf0b62005c39585c50e82133c281823b0e62064c28b88cf11aa494442391f5152a22147d181eb1322337434880bd057d02fe3b780bf070e2bfc1bbc017185502fe1bb80be85931274164849e86ef081c395876f06ee27442e3857d1001171e6978ad88afb11a43b7820713a2176c2ee8818817f58943b780be8a7f264c00b890a817f0ddc05f8d2f0a7b2edc00b8ae0817f0ddc29e80bf0efa4c4c9218ac6817f0ddc44a80be8a7b34bc1bbc377174e005c56b437793a2228459640bf9a5e0ddc05f841193d2005c4e443779762005c56d40bf93a202fc56c43259446005c4ea42bf8de61bc428b8561057e506a11dccff0e5633fc6438cf30d6a5bb454a406f95461dbc58587690ede2a8c2e7801f000a01ba0d4d6f119fd01be3b7806f064a082c2ee823b03522a8c63d8b8d2a6a173c00f8c7d18c616c446093bb075a38b40d187c70f9e22f41bb88d71f46092c3638762864b1dbc55185cf003e001403792ab0ed208ec3b78aa3064a1d9c2088d05199233bc67b85c70e661ad422a84d50a791046037876f04760c9495585cf003e2a8c08043258ed24aac2e7801f154607741928d05073f33243d48410864b06fc3b492ab107e2a8ca9a839f0d2a1d2445e88c7239a1f049bb81db01fa034c0af41dd8b9e007c5de8bbb03ba2e9a11dc06f0ede2a8c11d876f154606ec54142e7977a1df45d3423b84222a0a037c76d0ede26cc2e7801f0ede2a8c002876f05ce1da41ca8aa30c3a173c00f96f10b9e007c3b481a9154608ec2ee85db0a7e33244c0898319963314a9a86e303220d1438d85170ac605f437886f317f601bc1ef83e723aa32fc03d84f5247a3ccc95283250d5914fe2be83371a0a33fca9a8191068a181c4118c0b0b8601ec67c925519cd0cde19b8cfd068a18fc11e8c06866f07142d5817d0a7d08ee11d84cf09de177c2da8cc10f7e321a11dc23b1992332c2d8953505d2330444a955b066d08ee11d857d8f7e33fc2be8cfc8f7f)) (q (ReplayFast.packedGroup 6 0x1c2418e95c502f60f8c08e83b525fa1c9c38e82f700520b940e285a5002e0d7c8ba887b10fa499c3dd857103b65b840698c2b017e45fc2de81268c2b1c8c999457f92c60b520ecc5a503b2492c1af450d81620d3c08e81970b9a005c26c870918560c8c11e850c8ae34c4c515450d836e0c8c18e8045015a007417b851f0e3a419226cc11d09b113862e884f10cca3c6223cc70906450e5e10196e887034bac058432f808a55ba0fec6c521e106062b8859a82f71c7c99f411da43a02c608e84e10162192a08ec39701631dac08e80b1101607f208ec1fd24ba21fc9528567212a04740588c6082470aac3ad411d82460cbc0fe925d10fe4a942b3909502f61cac1d881cd03fa497443e9251109221ec93380b10b9a169400c895309ee309c1c1942b0e3627ec5ef939b18b21abc0c086ef0e161bfc39287210e8614ec34a841b18ae46f408e85b911124da20c0c4f701624a6462b80db0d2a1d9423c417b83fa02c4218925d10fa469c1ef83e7020a1bbc0be887f254a21ec2b385a50b8213dc0c8942b0e3610940d38bdf2be23152091c1fd24ba21f492887bb030202c42d28381143a05ec09186b325e61d24377843125321a54519438183fa0e0435984310302048c377929924ba21f49288a9514210e060c080b114110cbe1c081fc8447146c19741fd8ed62a3c0fe850d112610c448d887d24a2213454888850dde088a286c181138513862b3925d10fe4a9484a439781620d820fec0b114fd06060fe925d10fe4a942b381810162005c84a8c5283fb005c54181818ed6082405883970ace497443d887f254a13840e683b1030207f484a80fd18c215fc62c44e1872e0e06058925d10fe4a942b3909510fa49446288dc3197a0e0493f92af08621a4c6584397872e13841c183b12d7d13860588a7f0a1a2a421cbc2090b4a0e5c0e683b1030207f407e8a9115121ad426f84e0872f08241cb861481631b8c35680b124ba21fc952887d234e21ec2b385c1002e14c43848c7702fa14b400b8c7d0dea2f8a37cc0cf2a3117c68f385f08deb005c63b81910e3605f41ef8425034e0f9caf88c708dc702c426c46ad8162192a1abd2a52da50a8695782a10dde0b8418e42a1838a517c396874905420d5a192c5b10649148e29187ea8d230014a314675800a510a336c005284118fe1f294a08c3b0f94a5140fb819e03ea180c0170601181e09688de8ba7033c00f45c7805e24822c6c0cf2a4114f6218853c8afb052c4614535819e1c5218ec0cf06390c8e06783228637033c18d4397819e0e5a1c9c0cf07250f8e06794c686431534190417587c605d2295c2f90ee91476067953081ff0b6c07f44ad8742299218cc0cf063111ee2a9847a866b0014a2542e988e614720a3c4770cda1c9a093c4f9267102c63b5812701620ba42be83351872497443f92a50ace286427b82db028e575c5f884ad18dd0cd617480b124ba21f4928887b24ce169419a44ad833a0abc0368191034d0cd638d939b0d923e8a174ca91016215f4539872b0b4a033c4e1891b05b61c6c43d887d14c6499c928823d27361b244b042af819e05f4191870f086102c60588127986e15f4547853f0b4a033ca908534816315f405881270a7e169406782af143257a4aeb8322855f497443f92a510f6499c43e853f0ace1cac15784f703221c6c4fd939b0d5e0cd417481a7247a01b40ce8c2d095a48949cc8c2e833b0ec411e819c895b30c4ade8c2c85d314fc2d280cf0a6e0c8c11e82e9185d0cd6067852a855f033c501871b055e54844f9419d94f654ac0ce42afa4ba2204451887f254a21ec4028567019e14b429b831d14220b842758695066a1b7a093c53f024d051e92e887d24a214fc2b3944d055e11ac93f802101a614dc347908d182d049e92e887d24a2159c2c6812718de11ac93f85371919049e2b385a5019e049c6e195e92a422f82093c4ad141502c62be80b10762169453989c3152213dc48d871b0e5621ec43e888724ce21243d289fb0ebe2a2435785d3125603f408f81470b8e01b409345d388a611749618a868b8f23140a38a872b7a2a120cec19d271514ae1d8852a81632a0417c80b11521163692e887d24a2159c614846b24fe14dc617457d88b6033cb5f4541819e0f5a29fc6ef0e1e04142184535942e57a45f7452b8b9a399ca8f898a87230d14821438f8abe159c52440cf819e0e4456180cf071e0e4461544258a2e05f41ef8869084a069a258cc7d074f31dc9c98c74870b0e9c1c243f190f621f493387bb07e21d82256d3712625040e0cb92cf020510ce573801717790e3645e858d118d0e062af838086ab2ee400b8ae2819f0d541b2800506aa033c1c6835511950e1640f8541239a499c2b7856d1c3d0d561aa838503e707cc58b438586aa0e3461b438182fa11aa157c2af16090d561aa8413071a0e04614435588260d541c2838d05f234bc0588ad0870b48741c6871b07560e14b488a38870b4c4c46a928b1b86246c1c289c086ab10cc1c684ad096210c458281c506a912c61ea832686ab0d545c344ad855e2b9c12f8a4e88eb1bbc29b4433a43a10ca235d63f2aad10ce1c68b05071a0abe53e81c50b46159c92e82af29f221f462586ef0f7614dc0ec4413800a1dc2058c5a32626233c9288fa30756071440b80b10cee235494587bb0c82185c6e1872d0b82) (ReplayFast.packedGroup 6 0x189c519424584be021a05fc627157d021e0108087038a5b840148b90810f008404380bf00524a3c5cd40bf80522e843208ba4810f0a8401480bf010e0c9c10789ed0c8227c205fc02924ba21ec93383dc810f00a43138a5a804302fc63682a11dd60a8405f8317004231bc0df872b010e31941538c670aca088c122831e8663405c17e9018817f02fc1f8831780522e2c0148b99017f008415080bf24a21a4c957402186be31bc2d2802905420c5c1af833100420e547758377287217421cac2a125321bbc47040218b722ebc5ec89f101de083c7758bc30aca1744278802110fa21fc3479251263e55b493e8bcd0dde10344a6839507ce4d749eb433186be0c5c15083e3037e0cc466d8a21154e03bc2b3818d24ba0cb49ba887f194203f4952870f252a253429b8ccf034e01b403f81611806122c37c4331993e0a8477583311576159434994f887c700a45d78bd9066229821afc35f26222284636435f862e0a842dc80290b4a0d7c4f38bad01de1cac7758ba90ba221ec43e926724a23e8c347956d13f62eaa1afc2a10b725aa4014928f17110cc62b3846b08ea53e218bc317188a0a8418b83310052173c61b96b724ae1fca198c029170d0c5e18b931118510cb671f925c862f00a45c042a18ed60762058c431112602c20ecc43101623b4c21880b111260b92090d26713f502c6218855f01620e9c1af80b18862157c05880290b4a2e64082d449193d02c605881210b4a10c42af82a10baa21f4424887b239a06fc27b81d903264dd4a1880fd1926466c64680db0d2a502408241d9854206fc218855f0b4a175443d91cd03b213dc43e8c3910fe21240678517005217040c9944126ea321418b8c8d065a1abc1988d5b2bae219433487931a920b32198c2db09c10cb622e80fd263e5404266952d08161524198832d213a42ac366843483b3064cb0c412183b202c2082c55f0b4a175443e925101b61a5447685e7113502c608280b1005210c41508121171e157c2d285d510fa4944424887b24ce00a45cd872b0e3613dc4fd875f17261abc1f184152b7a13345c880fd01b61a5447688c5096a1d0c1f382db00da1bbc9128b6c82430a8427985a5005210c42af85d510fa221c3d2887f263e4944424887b24ce21545cd816d17022e4c09083e380521694229845d25862e42090c72b025a10945b681210e4a1632090c23d1bea17b404883e32a5a0aac090442580fa4ef21bbd3111a2902c61bb80b118a10dde1bb9311016231821bbc0b10862157c2d285d510f6499c014837726262e921f8d311193d02c605885a50862157c1f8944918dd0fc6218855f0b4a50e42ea43e3819e0c8c8c682cc816300a45cc8029170210c42af85a50baa21f492887bb10f6205401480b117150f765cd947527b504160828029171200a45cc84310052157c15085a50baa033c43d92670b9e04b410c83d707364f6c5cd42a1854210c47698431054201542af83a7a36a3182150c76b08620154172802911262e220bbc0cf0ffd03fe022832280ab10c402a8a1902ee0a8202ac055074e10c4067820f037e03fca2043a780aa0416218917510fa1eec0bb95af15210156218802900aa04143b58b98820b083c96780291736083c0f386a50abe1c6c39580290b4a247c00c802b0a820e6ca3394c909be2e3ca798b9280ab0e9c17c84310052294c5cd925d10fa469c1ef887f254a05f42af8191034e00d429681050c4621ec93385170b821c6c212886900aa020c3c2878710a21bdc2f586e113f60f721d3c4310abe16942ea887f254a21f48d3887b0052294c0be853f0a5a0e9c5bf858d170d0e9e0c883df07ce157c01485c129221c6c6ad84250bde2e3a1c0c9ad03750dde0148b9d11262eb21afc02917110b960148b9885bf0c247da42a18052278a0ecc43102ef157c8da40ff87360f5a063d5bd0c421aea058c0cf0b4a0a82044c1972d5606e4967812880530764172811d002e31dc08e8017018e03fc0148c5303065bca014c0290162022400c80c701fe036c8ba84d9032e169438d817727160e6c1f84177816204740bb837681ff03fc08e82de8113047400b8c7701fe031c0968029023a169400b8c7518e615cc26b808881ff03fc0148469001a13641af919b0abe0f8a1afc11d002e31d4234800d018e04b401485a50e36022207fc2e506be0e0408e801718e20ddc08e801718ee31cc07f878126d62f8c37781830b1a314a0bbc1cd0e720e2c6b68709273e05dca5d439f8c0a182c35d880c86bf005c08e838106be00a405884d90b7a1ce40e683a708d200342d2839f032e0f8c474938b0d5e0e6c38d947087c71ce40e685bd25aa148422e949b0b4a175443e91a70162065c08e83770df61a841c586ef0a4e0f9c6b684a52976010c0db43a78b9e574a1afc2e5023a005c1cf80290162065c2d283a701fa4e2c38d839b06bd0e9e00b83a68703031c172c53109b1031e08e80b1002e00a4063811d002e283401480b1023a5ac407e82e486bf56dc2b9947085cb005c25840898abe173c9c986b509be03f4a38839b0111076e2d284d2818f031c50641d9823a198a014c017023a00a463141278e1e5144b5b91e7064502fe43e891a80530e0401484d90a62071408e801703b20d7c0c18c5280530e0426c850d0e1202c41a781970b9a06dc18e95c50c2a17340588197069e))) (q (q (ReplayFast.packedGroup 6 0x33c3928723045e4fcc094810310de4712013c0e5020e062c07a8021004d041e0c584f301eb0394083823d01ea0e0c0c585b1024245741d8819d2aba05e4395812306461bbc392870f0aea10c48468ab70d1e37540a3c2af1519048e036915d0b6219bca6a86010c0a1c7c0a38a8d055e0644091417981ca0674036915d047a2b3415781910646048e377870f247e10c2090c0f50ae6062a083c0f5003e062a07ac18b01ca0a8407a823d0e1e0c8a07ac18b01ca03d401483d9020e08a40918179054216c43958da1024105e6014891b10f647345cd81bf268d048e01482a10b622864395838d110a36847d186ef02461a5494a89ec820f00a4083866f1b5e53541768a530e3e48a437781e4820f00a42d881070e5636845c785652921048e75389ea820f041c0148b9b190a13dc4154107805227c412c8a3081eb062c1508029070603941cd955d07ae08641ec80f5047e041c18c88a1024300a40ed891b172221f409092512ba24a52083c02907b20e6caae82a114322e6c0ed84f7032632341538927020e088a07ac02907b20e6c091955d1b5e03d417083191142048639585b907f6146c0148b8f0aca097418f887b0dde57ec0bc812125aa2e4a18cc3af13c50b861fe8daf00520f641cd955d0b6228645cd8c8503260a9c46682239926088ca00921a849f093cb40893e804f0ea411e858d06321bbc170802718d50d5e5b4886d16650c5e5718b691666063c593421390fa469c583923b1475062e58a89cd0a7e03940c584b116324874963418ba2ba0ddc43e925110f6499c2d18a3b16321cac38d939b13f61abc588818b160e08f490383228317064419f8925161a56f40c5420d814e58b2072c31717de084c072831706ae08345b688a117e1084e18b82130342039410c8357023a2fb2109c31701ca0f4c1098a6287a70c5c072835707aa0c5c1e98b6c87ab081408e8a6c87a716c418b81e1037e0dc46ad8d7317e10d5e574831781ca0f543b78357062e039408e8435023a28541f8807907a60d147928b7113150c5e18b83570ae6326a29dc3af193d0cb6a1291cd10f6246a18bc0e504320d5c01082a101ca0f4c122851b062e048c07a832d04d216e439292968a570eac64e43f1823a081454643a9875231aa1bbc4f729550d5e3b7835706ee2c521abc0e5040a2c644e68ad30a762c5a0c6c18d06ae1f221c8cc9d05da2e6a1abd2a5057d041656682ed14c103963b7810506ae2be42a480e515f215241d8837086af04141f883570052356c1c8856725fe2dfca488b7c872300a452882ed14dd0d5e57481058a560e4408283f106ae15022a4c5d307ad15065668acb154a185c947931305c22a644679251255e1bbc18e452b820a2c521c8c10507e20e0c1c88a8c86af10d41a29032820b0fc41bb802909ca4974082887f06ae278a272c02908b7294c1768a8e87e31dbc27283f10706487435343f189ca0f5c1f880e588b603921f8c4e522ba0dc42958ae905420c9c1f844e58ede15042a484e50706008464d44e58a92150464d82a1023a0c9c5cc8c5f067a1ddc2728c9e8a9315042a483830042174a2a4c5410a9215c43394573972e15c60df92a1193915262a082a1064e04741eb839b0a924f6c46a91f522e614ac5c445498a5631822a0c541162d151630a96a68a83487429fcb19139a2b4c29dd5e3162903964ce802101c914de5ea82a115c902c65ec8bd701622b9a296c9f5205d13ce010801e87530ea45cb44d989b2168ca1b84f28a1b00a400f44d389a64c4a279cae724ae2caa26ccae72dee2b5226bca4f146a063c51e44d38a8a234225acb6b16525bdc52644b196120eac58c44af803e2c5223ac5970b0e127c163849c88d7026c0af81670a021fd21eec3dd15f110d616d8a1486270c4c50a442595fa2b3c57d896515e50ffe24587fa82470744011812287e32dbc5fc88a117ed0f965b58ae52bce29321f1cad31632579c51d43e1a4ba21fc95296d517110f7657e8a372bce2b3a082c5a505da04142b38a8e86ef2c5c2d189cd2bd228ea1b8cc2516f62be44508c22865b2dc44b7431786e20c5a07ac37701ea0cb21d3c4f116190e5626f84f713b10ddea4f88e481eb16e496894a729ce0aac00a80f50afe18c40454371a416540c297801529ce4b42196c5b90a660cb41ff804b01150cb607a857f0c66022a18bd20b0a650bb60df82ed065a0c5a176c2ed037e0e9c2b392a115350d7e36886d521b50bb604382a106be1c3c09382ed2a92156c914435f854200840438245819e1c3c19396a906460c741e98245294d021e18b85cf0052021c10c81bf0a820e6c95642e591f605641f293ea817f159c0c687b72939022e16582d5055a1a8a043c35f017e0a84010854105ca021c4508c38810f08f4045870f045e033c0a382ad010d02fe05f835f873606fc9568316817f0a843878021017e0c7218bc8a1152102fe38780bf05db3d4c19140bf817e1c3c122832285cb23d40aa839e84bf3d3416a4245855a0dc4176870f045e033c123824905724a6429985f107c212bc29d40bf8e1e033c043d4a7252d00860438c6d010e008415080291716228466a84eb0d2a52ac43e92510e8a1bbc54b8532810f02fc9888087193d02fe17280878042021c05f81c52dc24c4464640bf8042021c98882a1048a02fc12f820f064e189c92b8cb084bf) (ReplayFast.packedGroup 6 0x3a9c4678b1f24a2089493f8b20810f021c058405580160e0c0108027041e015458c818f15a501562d18b3715ae1cac43c83af0d2a01541128b30820b0d9400540c78ace52b2005c0270ad2002a05fd1a70f765accad583de8017031c013800b042a326c013800b042a031c5cb80bf1142002c0138215193a031e0638b99020a02fc0058027041e031c54785672369041664f80c7817e076409080270016083c17680c7020e2e4438787a0818f02fc013800b041e0412043c08709b2031c59b41218242009c00582151936002c09080bf004e08542b94121817e0484b5b81d8824302fc00f80bf004e002c107845b0ace497443f92a5020e425462f41078016009c10780bf08b6009c10782ed07c104161768a52818f0ebc56b40bf804e002c107821507c62c52058c4d7147d022e32482d4810f159c0588146801753fc00583d707361dbc0458087162a2a3464d839127b623548fa9483172d021e005808b07ae0e6c3b780bf018e021c0ed8a8e810f021c0838390818f031c1768105020f294c094925c820b0bb408292731749031e54792ff24e62e8a045c027048a4f8c35281bb036a079c09380a3032a048417285f10a661c2c1c0808a817f0f5c005839b0ede02fc1f285a3018e0f0c08340c79dd64a64b5b87250b46031c3958123293a04a693493da82473a9c52140c78b46293c5958ae7293a0cfc6ca95c920921b4c81940bf804e002c12293e30d4a06ec0da81e7024e028c5b8819502424694172859d2a2a17c421282ab0a6655bc46c40b1a922086202acea7165d002ea7f843107ae0e6c3b780b1024216fc063800b0252015458a8c9b172e048c9ed88d523ea45ca02ac027025a01541c78b51020e02fa094c02707ae08f4498817906460bac1b4836b01ce1c9441794651be9041e0838b18817f01541c780bf0a6d041e569872b2bce1c6c1bc94668017031c013876f016216fc09083d708620e6c96796430d4a4f8c0da81bb273a079c0c4855905ca041c58a8c9d193617141cd872b27b62e5c0df800b0736233c46a838723ea114c0f5814501fa0b2c16888f50492486c902410780da10c4096805516a2157c58c810717fe21fc98f812915f62d2c5aa89e0825310c42af872b28d1041e2678d07073e37a496440c78ede02c42df8121018e05cc25740c7804e0f5c9f186a5037606d40f3819505ca5454155836f06da20bc96440b1804e0f5c218839b0ede04b407780c7020e04a455b8179016214dc64d80bf8862015410940b1804e03bc40d84310ede02c458a8b97017e2a348c7817d06e209d47db4123959a360c61240bf962a2a340c69482816310c42d480270ede04b402a83dd1476527443d91cd016202fc72695de816310c42d480b10e56048a05fc345017d05e611e9517126104a608380c7004e03bc23e83d707361dbc09692cf0d4a06d40dd93f703ce0624036812901fa054c1cf92c924364fbc1558577059616141be83150e4e19740bc8537162e01540df8d111a3a349420684db044d05e621885a902f202c43958123172d05e62188179162a06fc0f587c90f9e4c7c46b93db1a26347c2b0958682f310c42d480550abe2c64395871b074e519a094c0ef11ea4b2490d82ab2ba9041e06383d707361dbc08384310a6e02c42d4872b03d2048e0ec8ea715b5041e218876f018e049c55b83d70736048c0bc810702520764109c59f28922daa0bcc0fd086216a425781d9147605e4a4e4123824e009c07783d708620e6c3b78163099e084c091810684271dbc257843103b2084c5ff41e9803e2b8a0b9c1d907c5049e01380ef08fa0f5c9f186a5037606d40f39515032a0aac1b7836d065e4b2441782d5091e0e7a063c02701de11f41eb843107361dbc23595a925b2141c40d808f01460e7c0b1921b01fa031c09393ef2b7a0bac0b986af063a0624377872523960f9c11181e90a6e02c42d4872b0ec6233c8d392b3136a149a111c7c70446469c9598b6707be2b2a111c5a90f8e1f3c8d388d72566149c29c856326ce2b32093c127001611f409586bf00460aac230819f05a21a6c95182230b02152c92f92b684474a8c2a2817b1b0d031e283839f01de11f4047921b2a2a24a4156836f00560af40958521018e482c12f4219966e293cb4e8ae6841b181c18942058cd20a720f2c5910b1651bc39a41ab965600a465d40278ed6009a0ced20b2966540c946418b8ada1cea0bcd2792bbd049e386824907ea1a7c335863c824317fc114822d0c1a1a8c16640e5832206aa013c76f02f2009c0c580e50242033c013821907ae0e6c0f240e58ede03940908179047a36bc09381d9004e326a090c1790cbe04820bcc027162d0486013812102f2009c0ce839b0762079664d8027162e13940edd2ff173106761c1802707ae086458b818b823a326a090c0270316048401089dd16d62cd42f2921d15c9062e013915d19362c5c50b8b99032614ec1964179824200840a3c4b51669048e091812996ce22dc565412385422c5a090c01f16cd041e59481d91971040e34482b4804f1dbc0134095812a541a07ac725064502260c8923e804f03940c580f50042041c0138089047a31ac2958147049d0226102823d001658b41068197259e0c9cabd809102065b8ca6a82990bee1804302871f0d5622fc351802b01121604ac685130aed040e96781970016)) (q (ReplayFast.packedGroup 6 0x53e00b824304b2329a066c0c7010e041c02694df009203640bd80cd07622d045a18b3d16722ffc43d885524ce05b2066c3130cba031c043804d00920364a6f8107056205ec114801506520f4c1c2814f019a1c24154887b10aa499c0d48eb5057a2bc45a68173168d0af63328af515fa103435a9353261e485c07e938d15d906a60d48a42819b0f5c06c817b057a293c5238a490d6a03321ebcb1f0cca2baa15ec17b070e1bbc15e926316b22d1c57b86b508b1053e026804901b205ec6df824307ae2c94524814f086d0f5e0bd8bff110e20a406681ab0d6a0f565238437164506ae0d58437149d03365ff887f254a21f48d3887b10aa16f436d868f094a2684229875d0dde4f7c95980cd2b16290a066d0850856291c0668b22870b031c043804d29be0c4c0838b611692199457c8dbf0486292c1268b2706923fba189c0c7010e013402480d929be041c158817b002a08a4189838516820b6411f8af8870b013402480d9070a0ac40bd85bd07a60ec459c88af17fe10349ea86d887a70b6411f8104870b2cf416c823f15e90c4e06385bd29be036436f86dd0d1e03a44d0875d0dde1c2419482bd0d6a2c8c523926316b10af60d58a4f24c62d92158c17b113a215493382b116822da45ad8b49081a2432158c8a72516227442a8bff16ca2d645a386b50ba215ac84242a982f6090c97582a914922ffc52542a982f60084102c17b16b62d2457c80e908b105ee0bd8b5b09b62d220bdc4f109be2d12083c0c7010e01341c140e996d21ad45ad4087818e021c28385bd045217341b08383070a0ac4083863b0b1e117c181831902f646e435c8054818f39ac3b84087810e08a42e685bd29be031c1b080ef070a03a425284a11342163c229845f08c20c0c154875d2a060af43558205062605740a9819a855308a41b6850d07a60aa44478937162628ecb7c81d887a70ec45968b4116862cf42cf8ecc804300842ec414f804249ba074c5bd019e1c243ae932103ce26840a7815b01d20f0e18181f887630f3c0148cfa854b0ed44ab41a5834a0ed2063c3610549021e8f2892d0ee21c1c94c4055818e0154369808687570c648de43a99686290458e96f716590e9e13a909e85431c7438f82d105421d721cfd3cb0e4d0516b568144823b04740a242b185620512045c08b02890a961528144873b11d40a24391a38a0512198c33102890e3e2bf8144871b0ffc0a2438b8b1a0512190c32102890e1e2628144870b56740a243838a1e05121c0d5ad02890dde9f4814486e7464c0a242e585ca0512150c2a102890dc634d814486df1a640a242c7858e051211fc23f0289091e123814485870b0c0a2436d8716051215cc2b9028903c6078814485770aec0a242b7856e0512156c2ad028903ae0758144847b08f40a242d585aa0512167c2cf02890dae34f814486d31a740a2424184820512124c24902890b2e165814481cf039c0a240ed81da0512155c2ab02890d96376814486c31a840a2435391ca0512077c0ef02890d0e99a81fe867b0c64393424d849a2c9a0f2c68704bd006600c81e486630064ac6432f803252ea196c01913190ca600c8eda86430064381431f80320c8218cc01925450c5e00c847a86270064a32430380324da2061c01901850bee00c87008553006415442ed803257ea173c019256d0b9600c93ea85c300643a542df8032486a169c01923590b4600c8734859b006494042bd803247ea157c01923610a9e00c88ac854300648bf425f8032184a12ec7570449096617c801e849f0cf4429402b803215542a780612436471c0154245ab6e338c26d8cf4804f009c12283070ff10916827830d203108be1178329066108be7dd8fbd05f63ed2013c0271f89089e1138e051d3e0c0c73a4227844e1dfc710422785f60c247424225800a088e00587708433086411190ff060a44e2111c21906160bf48884219a0263fac17f8ff6842b159c1a494ca8427241460f420f841e005c480420f8016256a104c47d028907f6166814483d71bec0a241e98bee52ba0f3c585292d076e00c822d140d07661b08b068253064c1d1855f0251002e0058144837f1cac69340cd82fe033203bc72b00ed063e1688144831b0b4c0a24127873a0b8c1e3881f104e205494581270ba905e61c292f882e70d2c2af859f0baa221c414887b100a0e940c8962f079609c499d41478e66580a0a2c8cb15fe00a45c08aff037e005c615876b186e4a8461c412991724bb2093c56f0ada0d4a02ac055010d048e676801716a5048600b8b4e823b16ec388410781d211841ae410594aa2f8a063c0b121da43cc36390f4816302c436886cb21ed02c60fe90ee810f39a436786d522d1015636686d722cd009e16f8fbc8043159c2b28a4280171dac010800b0ba60414010c02100160e0c0678027023a01545b58b351652051c17383ab2d161c6c965856f29922d2a02ac00b000a009c010811d04120e0c06785a300aa06ac58d872b07564c4c75388cf11aa2c7c928928b25961d2454a8a3d1642031cad486d506e60d14b44405580420474043805501625bdc51d40b18042047458c40878016008408e834280ab4874010c02100160e0c06780050ba60c5a010c00b0706033c010805516d62b9459a818f1651015600583830042033c01385a3010e083c02a8b1b16562b543f3872d256a) (q (ReplayFast.packedGroup 6 0x24e402e919b0d7e01ca024c03d0a364f642c785812dae08e425184430a0a002c2a781b7009101ce2a5854d049d00060008741007a146c31d851f0a9a08f438b92288093087c28d803d27b2152c227848b07c5000601e851b27b2163c28f85210a9e16040008005019e036400582c304ba5b5c251844300920db417a81b7043e0c22024c03d0a36000406782c304ba08e431d851f0a9a5a32000c0490e4a012401e851b27b208a42c7852100e600041b0835d06620254384952e800300f428d8073000210244d44001809200f431d851f0a36000438b4073807a002c28d93d90a0a141c221854f036e0c7a035c4090001012628d803d27b216441b2803f801607ca01ec03d01c6012201ec049019e108c11480d101e600f40358939058e01cc2238db71d4a363c7578ea9007e187c600846d285e1fa2039c2c700e503ce02480f300010346068854b0e4a1132068c04901a2038e0678e6681a301ac02480cf12fe0344071815b1bbd038e11485210a96038c22540d18a36284c024851b001608f406840f381e603e2127c65b1b21038e04782e481a30b6c16e8c0680d70124000c0cf00010126114804900d601142a593790892093c15b8261007a097420180050016108c2c985910b1e147c29082e904a2024c0ff80d101c60024179837e81c7001412e80e284c3164c2c78521011e054c06881fe84a3002c10f80e2849f01ac022854d049e029c3e68250849f002c2a5806b26f211246ef815d275101ae00583d104ba036403593af0a96113402484230cde093c9d787a704c10f462a5844d0e4a01ac9d783d080d7152c22687250a9e06dc03583d18a3625fc3c783e087270b64585433faad60f3a035c54b089a112c02480050016097415b806b07a10ba612e800b01b2147c290839305ea1d0419f83e507f619dc17443d181b20014211854f036e087c096824f04c3146c6da8d651d363a44130801707a101ae00582290b26163c290854b0a9e08fc14881b70436087c035815501a10fee6ab8d75060a358a1f2cdc11dba0c14740433f9d9236ec1828e7a81c735646f68de708e6038a024c00b0092152c19f844d0cde591219fc94b0a964de42248159067e0904053868d2c261da410f83e39bda374c3698dea867f0124128854d0f99038e28d8d591bce37dc6d380b901c503ce19f858f0b020f9425282290a3e0c8400583e30a0a141c211854b0a9e06d433380f308990cfe1f185070016141410e858f0b020f94252851f04ba0d8428d833f2bfa399c1fd888287fb2d0416e89da87f7005c0148d01194e507c67d433f8016087411e833e87e300a444143e5845214842a783312b9e0f9219fce67158a23fc19f802905b62bba1f2c2c300160f8c2828507063f087c6ef40f3843e379c2348229063e37ac6d38619007e0fb441691e307ca0b1c07989391bda00f46008d7887cb163c2c084a504ba377a1f1c58f0b021274163849e87c310c4556801714910f765808a4e87af14640ec40358856473c01a878c872b0f5c1ca84e316b50f668be880f06050f5e1ca89da847708ec58e43cb874a0f2c40f882724ce4a2ca39926483b3002c0ec43d58b425a3a1e9cb610a622d9a176c20f05d90b3630882cc86a315941a843bf841e0cf20c2c12d03090e5e1d88b0a86af002c1cb422b89a2169a060c22b0181079611681e4863f0a544a241758a9605d2122c553063d035e1d08733069205fc06b424381e2090a110c05903b505ce0b982211eae04fc7cc422182720882066c0cd04960d5c12242cd859a11da122c2451de10ec600b8a571631090e11f82d4819b03341214387a0ba3f042929060870b0d84250437d80522bba060c0c100c607fa1b1c2df06f90d5e1ab877b04950d5e3bd8a6883cb19340f2433f944e00a44e9410180b20402194c157059d0c4e96794e6861b0014005836d0ee10c266ec8dd705fa369a15ec2bd0612433c86082fd1fc10c26184830d05fa3f8c3628fde861b433436290d08613430c36290be857b0af436486d3201a442c17e9132857b44c415e82fd20161b3480842bda2121b3488742b198fa151c5c642a98a1a2c2a102c017040902be21180ae84b3002c1c94245827204cc77240cd826e0332121cf610282299a113c91d22d508160a78ad2835703dc11341a9a7f6097a071c03b00163d5429288370f2e038c00b800d801a33ea0c9c5cb097105ee067836302e20bba0bcc1791f9e426c185908882f305e480483091fe505e6183830d225d05ce81b8f7502623e720b6c005018e03640b68017155e201c681416d819e00141ab412189d6137c09084eb09be33a20a7c0d90676053c0bc8a6a829f036419d8193002e001448c8b68820f005c52740d9819e03640058c5281b30efc06781d881ab002c08240cd8ef63d840978f7e818f331c00b8b3280d70c0c03581fe8043008487140878602290419f8b1c80431b4487240158016031c3b48107018e021c02694df0092036400a85bd04520ca406680cf0eae143425084a5099e114c06a83d30042292c11f820480431434010888710520f540a78a43086e2c7a0a7c50d10f6221c42a8829210a1ad40d540d587622d0459e8b39115e534c5ff40cd8452021c00a8329020e031c02694df009203640668017005209141d88aaf1a06338c67a8ab702fa103435a814f181221cc06a86ef070d) (ReplayFast.packedGroup 6 0x1d443ac8755003a0364067888f005a426401282ef094e1b4c3d6402d8ed60db41da40258b9a14840e48180803f005c00f4005800a009400fc36d0ed61d5406c801f03064bbc07b40258ed62c2c002c36d0ed61d0406c801701d2009401680c7000a03e452740058ed60db4002802d043e22343a0876b06da031c00b80d901ae28fc07cc3490ace084a06bc757003a1ccc16e85432599031e00b80d9000a031c5b48a4b01ae0f4a012c02501d20db43b58757003a03b40778147029e083c2a1838901f210cc090839b12ad03e60a78017041e03e41cd83a112ae2b5a07cc01701b203e40934147802e03640ad8055111a1abc1c480f90242049e3b185f30ada085451f4121802e03645278b5709d659ba07cc01701b2235446b928b10520f541e38349148903a6012812106da005c0a7876b086603a444780f902da00b207cc36d0ed6083c07c4121802e0db4584814701b103e610180ed054903a60a7801706da1dac06c8005018e2da457183a106765a2c98981bd11ae0d5c41483fd078900963b58005126e04840748757059e049c1b68231019e0c04012801701b20b8c07c830f1006293a093c01706da1dac447816d024e00b20b6c01701b20b7424383c90ade15b440f882724ce4a2c60f85390ec2241c59b40bd802e223c06c83b7067602f2093d2eb04090486074812106da1dac00fc0cf003e143406c82c5035a1a5c5d341218ed62c2a07cc567024d009600b8005004a2cca07bc0cf000a0f3c6628cfb0a1a0bfa074c75501d20db400e80d9019e0e7c18f86d310620c1418590fc81d31d5c1b68755019e007406c839f0431037e2918b1281a358442b7818a804b2cdc0128a3e817331e40148b0a812b02540e28808812b071c56c403d8142522201bc337241500b601e801701290076392801d005a08941b68036805b002c002877101a200b43918725003a002c3ab87590ea2037c1b680b90b9a15743378669041e03a4a0081b71b7e108404e80f702e2072c0ff40f781b200142cd96ff096e08340bc40e98a6217341b680b90cde19a40748181019e1f940e582b481d303a4067850d0b9a02e410780d9000a0b3c07680ef01ee0ca40a6815b052e05e492083790c3a0e6c0b683a916a2085207bc5cd0aba083c4ab80f702f607e207bc1f700ca0bd2074c0d9000a087c01340df800a0ce417440d18e4a007418440b981b2033c0d5402d85ca002c00e87250e460c3412c87590ea200b406c80cf000a14c433080f7006e02e42e6850d0a8a51bc0db8671266e46e421e8179072a0e0c090837916c203a40bf8ff9069203e205cc00b003a1c941868037019e036433080f704b214c4172800505d206d40db821d29ba055c2a2815d09660e142e5883902f100de06c8661019e2812016c0d9019e193433080f7005a00dc50280b8806f036433080cf0c120bc2016c0d902f6198200ec0cf003a00b400580050ee20db4296401d8cde033c01695f502f608fc16193790016083c00287230cd21dc43ac875106da281417781b7003a008c01b84210aba0cb44ff83b70436378a01bc0050b96166c2ae84c1096e058401b83b5122502e635c85cb097e166a01bc161019a10440a78a0c805b0b0c12e82b701b20bf412c87410eaa094410c87dd0172034400b8531005a24f43f487ed23c61e243ca803704c100b606c82c304a2097410c82b70fba02e433b82a9005a037c19bc66f23c90aa601d82a8805b036412e8219056e1f7433b82c304a202e4067920b2c7600b406f82a98c3e11cc44b40dfa24e3fc418290fa81a3002c06782a905fa09643aa80df019e002c002853101a20bfc56c8b4316e60f3a17fc0d9038a0bfc5db917523424c0217fc0d91da6259a17ec34f0e4a037e161825d056e033c9bc80d904a208643ee80b90cee59943f487ed0fde478c8ee87890f2a226401b82611dfa3fec7ed802f02761f8406f8ff108d211c44a88ff284c3036412e8219056e1f7433b82c304a202e4067937904c20bf417f8efb050e00bc09d833685fb1c64017813b01be11a423884730f962544802403781b20adc3ee82c304a202e412e8219019e4de4785803706fa098418582fd1e6a4414143813b0346482c040829100a6429a1bec0d90586094401b825d04320adc3ee86770172033c9bc837d0e32434c893813b01be11a423889510f950df601b80b9019e4de406c8305217643ec798920b0276099419bc0dd002e47c218fc2611069094612885f48613198406c42f589821082174c0d9000a086c01342e58bf618bc31580cf01b2198418682f084f313ec35f426184c20c2c17e90c484c33f9417f8fd884a309447c282fd1f0d094618583051f0500f601e89de849f036c2d788a50d160fa419b4239800e36920f9c229045a07f207ccb3b09aa2cf2079c74d0e7d038e03e824a81a3007c5a040c1843a0df46044095807a28aa039d14f07de450a035c27921f1017679383a7218d0126343867b03f900f601e80d913620124014805d001610445148ed30e8d017601e8049001600a44508410809326c400589d2807b00142e989da801b284c16e800d079d000601e80012416146c035803d0a360174a6e800100920ae49ec8229091a482c067800b009a18ec7338d4100e638ac138810480e7148406086530bf2364202ec03d00920ae428d93d904521484198863b12be))))) (q (q (q (ReplayFast.packedGroup 6 0x1428c4041a25a44cc368913680630014821402f883e1574033865a804b0014847800514350036a6e96b7225500260058109000a00248a9802f1d5e07cc86e800b004a010c0188fa9026a04c47a390571f1a01044b9914f00ae11a424684912286087c10e9119036214bc7ff8289001a149416e9155018218e405380910a260cc40c981c9062d015e00280311f5243740988f8d00820ae485c80bb004a04d47a3800922a625cc8a790570086002c01785110952250c8578057009e1f8c3ce811103c20872020c00521ba00c47d481311f1a07f40629093026a3d1c0179489000a43740188fa902623e3482b80250086002c017848d2286087c020911903423ffc183827b04660b740fb87d6806300140049153004a010c01784bd2916144c234842300e6424c0fe82d5006226e41ed848d02d60202039c005004a4374004915300e60f6c7a382b9130901ce0028025005e00248a980432916063c2468933215e12f423480dd00e6283c7a340dd800a0094017800922a6010ca458491097a002c7578eb10c9a415c10e81ef2365010e0d18025800a037486e9149027e3e3409c8fa902823d1c82b896b008600bca5b846905b6009427a914f11f607bc0fd93a10afa111414a914311b6424a06ec005229202f600584f7126d020646d91428063001432b893312220632004c00521ba05ec00280310d5e020400490af052202f2004c00501ba3d1c86e8183026a3ea40c081050016133c33a8008820b001489d832b22310206005808102090376005800500621abc0d580050286016406e818f0d5e253c05e4143800a037401890dd005e050c85789e50d9a453a0a1c0051f5242e433c80810c8e178a06ec005028603748574143800a00c4357802f13ca02f206ec00500620ae47c690dd0d5e050c3ef879102fe3ea409880b701ba06ae14a80bc82ff001401880450d5e00bc02c80bd052a36620a1c005223202041958b772276103c7d440dd800a0204018802f13ee005c06e8003007611a4a7791428103001486e826501023d1c88c828904de453c36190ae810300140d690dc80630014849808103f2050c0188f4700b20b540028265129e453c1419118806300140184143800a06ac857808105aa07e484986af02fe001447e9143005e002c4d980d3099e03f47a38143141e52dc3d184bb08d226ac44088db11c624da0d5c00521ba0204017818103f20b54477800b099e00bc33a83f1126d05fe00282d521ba07e4849958f093605fa0d1c4cf0d21062e00281fc830700bc085c00b1365020600290dd02f600147d490dd02163d1c09a909304fa00cc028814f0306068404087870fa605fa0c1c0051f5243740858f47026a00bc0d189c282ff00141e08237229e0f348a1410b800a4374085817b8d9e4522085c005029e07f406290dd1f52424c017810b215e015c13389f90fbe1f4c11b85292285042e002814f0d5e0a4c05e4109805e26ca018c281223100be0bf8183005e0a5c084802f800a062c0bf8265038e3ea40179153030642bc5bb87e30f3a015c0968031217202ec08584ab02f5062e0028183215e05fc13281e2830700140bf90dd005e454c36780bd22920a440c1417f800a00bc05e800521ba05fc857818b000a06ac7a390dd005e454c367914902b2078e16a8031031d06ae00290dd04e203520bfc00521ba194c5f489ef1e8e424c13e80d482f725d48a44109800a05fa018c005038e3ea402b90dd005e454c5bb87e30f161e743679149057206ac0028f47038e3ea40968f8d02be02dc491800b0cea04240d0899a805f001401790af006227bc0028031005e42bc86e81c71f5204b48a7818112863d1c028828b040a3e340b0818f2686140427e91e7228610ac0f189888063001401790af2c2a07f2017c00520ae00140bd864d038e3ea402b812d0062056c7c6818f016e1a1c01787850f3225a2017c0050062056c7c6815d1e8e00bc86e8271038e3ea402b812d0102068e88c81a31ffd078e3c3878b0f221fdc16485c6806300140bd864d03e6071c018816105aa063c9bc89410c5e1a1c17d898e806300148a4817b038e3ea486e812d02ae3d1c13880ef041a078c84982b9217217a43c287db00623ffa0f1c27100ae00cc04187850f0e47fc3e981e2841b00144bd41f790220d320bdc00520ae00148a7817b1e8e43740ae81f682f7001486e81c71f52013c3f1879d0f1609cc02b812d00da415c1028f8d02c20b5405b963906b6248c0848423228606840f091e70a1205ea102c00502b607de36b9148838f00140e381f683f300148a486cf21b907de0028181029a063c8a490dd0d9e00948a98d4b229d071e0aa9056835b0a1c88c41ab82ba415a0c5c26f2231060e4ba82d48303001482b417f934e0b520bdc0050016272a0bcc00520a905b60028f08829f001416a4147800a063a093cf4d2b4d04861c98ae8821f0c0c787410d8072089a00ac21b002a087a07cc21b0df903de30185fb05a20d92074c2f705e60aac12381fe81b30434003810e81af09b485240cf9da25b0c73786c51ce5031e1af91470da6436205ed0dd229e1b348a94095800a40d2016d3d9112a4792012c6d10dae437200fc323003b0f5c002c00b0826001400f836d0ed6036400e8b2d16860254b45401d800a0db43b58757003a02f2002c01f000a0adc1b6876b0eae) (ReplayFast.packedGroup 6 0xe8c1d7422786c2089a079c6e501e50b3611683d881a31c741664029805203420f8c58103e10d761b0835c815b108c056440d8846144a200c4230801101e211840685eb113c17a440588920bd2201c44b05e90ffe27c82f487fb110417a43fb88860bd21f9c3f305e90fde1fb82f487f3141c17a43f58a020bd204dc09b05e90fc621d82f487df10e417a40a5814a0bd21f2c3f505e90e0e33382f486fb10fc17a437b8cd60bd21bac44505e90dbe22382f4811f023c17a409381260bd204fc09f05e90da620c82f486cb105c17a434d841e097a17ec2fd06990ace1ba8017148d0ac61bd801716ad041e0838364840b0df400b890e83c70e0c00b8902833b53f48d940d1802e0d4c15883390e0e03440f584eb075905863a082b0827b0f2435f8204826f0bd48e0810a826719bc17a412f85ea142c08540a18142042a08ec50505e9040e0818ee902663bd2081c137027a3d7a07acfad1f2204bc7a540c7818e0022066d3d90e0e4f64026863b1e224a5a053c0cd01470584085401d808e0074051863b27b2479c78892fd014e0672012c02503c5028e02380a30c6e14c445840a3a256028c1b7836907de251a051c01d008e03d405182b281eb4bbc9be401d808e0f9407a8531116218dc00e40f587e20f94023838d07f210149ac937d023a0a9428d85bb0e7203d4b5a89fd02060b3a1fcc3e5008e0fe4458871306450fe61f8912b07f214d439b83ee87e3251c1b4836f22560fba1f2d12b0c764f641f2836f07df1c1c1df43e5808e18ec78893d922561c1c1198737077d0f3e3a789a283e3163c000849c824f013416f812683df114417a81ef03e20f3c79641f1884e10b479541ef88a207c417a41ed83da07ba0f8d0ed1e5e10a487541ef83de07c415343e389b60f3206ec229045a03721bcc37909be0d8a0a6c10b029a051a1f0c4ff05e90846108810a87b717740c1429f853e09ac06a43d78ca2193426542fd802e28d207ac14f01de05640c580c5138e01cc0c5814f018a03bc4e382fd20761b5c07a906685fb1b4436a80f520710a6614c82fc87a30abc1c843af875e0ce21e7d0e9085643b21e6cb11002e0c7a1e4c877002e0e821e3c44d05e90db61b6801716b50f1627a81a2844f0b442de8232825748bc095413b8276063a0a0c16b044e06b209fc13f0282068c09e817a8283050409d81a0827f05ac0c1813f03250eee0a78631077105ce0b181730215057e0af8255021509b6321826d292508661dd86d50d8e08621ddc1a30d920892143c28700610d0e0cb8342844f10ac1284215842a089c21582128687066c1a1402d9dee00b21dcc14f2a26015a1dbc41505e90ed699b82f48767133c27382fe86e70dcc00b8ade86ef2d7c00b8376875b29e41af4015840e177a005c00b002908ee005823a834b002c0d2435580160d52043c00b010d0ea600587b28247002c091439780160e5a1d3c00b08650c4600583108743002c3d740ab801602aa1cac00b07650e4e00593628723002c28e438f801654d21c6c00b11150e2600594f4843b002c10e4383801625721bfc00b12b10df600589968437002c10d42178016085a1bdc00b19e10de60058b3c86ef002c67c437580162aaa1b9c00b17690db60058cf486cb002c559436380162d021afc00b18e50d6e0058c7886af002c541435380162e321a6c00b14b10cf600583ba8677002c1db4339801631f2127c4e9049d0cde71a832b85360352194c1f30932082218fc00b18e9000628d800123c90c5e0059364861f028c17a422b84564fc4362885e861b1b94375831c84eb09d414390a0851b0a34184c45105e90ac600582b0860f029c17a4305912a0bd2180c45d05ff503c17a42fd84d203520b2c00b02ca318a090c00b02410bde34a800885eb28bc17a41bfa7760eb40df42f5801631c210fc00b043d07560be87b903a9093e0be824e8173002c05c42f380160ee207cc00b01f10bbe0ca82f280d3066403442e981764804ae642e5832a06da171c00b126d0b560058b0a85971afc02a40f787320cf2002c00501ed095e0028256851b001414640c7800a031a07cc00501f107ce00281f280bb001402e4049800a0122121c00504850b2600283628543001415042c5800a0dda161c00506c90ade00289bc84130014104411d800a0472045c00501150ad60028390856700141c742a9800a0e32135c00504d50a960029320852f00141a94293800a1ff2042c005010902ae00280aa85230014159428b800a5982140c00506e509f6002921084f700146b64273800a3de2133c005229909860028f8884bb00147d24259800a444a128c00521ad08ce002875c846300147d34227800a4512112c0052295086600290de842b00147a44213800a4542106c0051f1d0816002913c83fb001482c41fb800a399a0fcc00521a907de0028f9483c700147fe41c9800a37820e3c00506f506b600290da8357001483c41a3800a43620d0c0051f15064e0028ee6831f00147b9418d800a423a0c1c0051e850606002902682ff001488a417b800a3dea0b5c0051e4d050e0028faa827300147ae4135800a0dd2098c0051de5044600290c68213001479b4105800a3e82035c00500d5037623c8080818300148a340bb88ba57ba040c00503fa00140ec87530a3101ce002905280cf001402b849303f9015e00282ca8087)) (q (ReplayFast.packedGroup 6 0xbbc0db40fd86c203bc0a740e58b9a08740e44029841e00140f582f0801f003c32f802881b739b473886c71ce5027e04f831481a315640d882f480df01bc096401784320022007c02906b2005c00781608113139c039400f8052003c10580db0ef2003c06d80e501a200a41058017011203b41078303021e0d5c0be8317002e0d7c07680d301a216ac014820b1dee03f408d814b079a135422a822b083e10542db840b1e3e00fa087c20b09da052c4384089801e022406d80e50052082c00b835f02c6051c0a7810b048e088408783bd291d043e10780290416005c08782cd01fa046c1cd83cd12ee0ce2072c0290416044c073816281b7003c014840f025e0f6400b835f079a00a400b83392ca20d62044c029001e005c044840f025e0f643b483cd007e0d7cb288338811300a4044835881a300a41058ef7070d02260078089005202fc1e687412a22005c1af91c30792135411240bf8416177c2c1811b098e156427640898052082c21a400f801e03941c3400f81a20eb40448029002e0c9c0f1837f03220ce438d83590b8a158c0be80db0b56145c34a872b1baa1bc437980bf0af207040e181d51076499c434884f2736191495286b1001e0afa05fc72b0b8a158c2d585172d6602fc3dc87b1119e20f440e82bf08ae4e6a044c0d1040e022400b8357122e093c1af408981121bbc91580288113081c068808901cb5bc401440898af60222068c35b007e034401480e50b62081cb788089802e0d5c48b817d002e0d5c48b807b01110396068825b040e1bbc27a838b0052035410f82d281a300a40d38393023a0d6c01f8207002e0e1c06883e707ee0f940e2832702fa158c1ef885d10ce499c3c1820f06721c6c07293db273603541cd82ed02ee0e841978440838b005c0e287b90f7a499c43083df0622041a0e2c165038a005c19240d1840e0d6c01f8029034e0e4c1c38517002e03440b2838f038a09ec192d42306ad09ee01485b5023a16c43dc87c311921d243479329093a0f3422985c3064903460e68029023a111c2da827b06e20dac068834c84f7079c24e827b08be0bec1bd842487270fcc7514387802e245a0d3c1a7002e1c3c48b41a78dde00a408e80170a2e1c94193817d11f2158c42e88670f060ce40c8871b0b8a069c434806d08750dbe05482f4864f081c00b835684b700a43b48207005216d4221877909f600fc00b8357079a005c12d8338840f00a400b8207064e1de408e955b079a0d6c01f833907260f2438d872b01fa13721adc76900510c9e0148359002e0d7c06d84ef0b5e065c0148207064e0f3422a883b10964f0c19c4327841e065c0148207284e0c9cabd940d259e07fa193c029040e03a218ac09303fd0b4e03e83da854b0d8438482a484931c2416183230e6e092400c83be8517160c2ca8232817306642144029802e0d6c05c83530516245c014816526220ce2145c01706b602e42af828b06a50a46298803e851746d419c4289843602ba143c3f90871040e26784f50842138c1e640f5820603d2138c16727ba0bd2137c36505e90606245897c8277025409d816c82f3029408541738316126402b415986d226bc17a40e981aa02be04a828701d205e4132816d02e602bc0c581470c5e06040ac894f05b6016c6e98544830306040578289205640ec137904a83030a2404a86d5205209bc82340af84ca02bc233828a82e70a245ba40af812a05e43148181051205cc16c82db02f205b4074805726f20e340228209089a054c1b7827105220b4c0578353062a0c9c006891707460e1a226c44d04de40b43679028889b5644826427182f205b4074805726f20e34022820904ca054c1b789350c9e02bc4d78343067905ce0b98dcc83030824314864d0cf61dcc12f40e981d205b4144818104e20252074c0e905170a2414540c5818a304a074c28901d237346e9817384de3762074c17904ca01149bc862f071a05cc05792cf126a180c32789af01d2113a057c17904ca02bc39189ae82e705e49bc804505720dbc0b98221089a05bc227c725063911360bc9379071a18bc0bc82650a89112e4d780ae851305e41328d6a82f30254018828902f10a46148813502c911261db83f50805111e1c1842286930d243364445880a007417a4443823a177a220c45d082510fe0778384887b0edc1fa84ca8877102c17a430b8d5e0c0212cc30b04b110e6077810a886f084421ac40f0ef110ce077835c8863044c0ff442d8c6e101a214c3690ab9109612483e50c7906e605081b888470d942024421876e132a20fc12f0bbd10660998417876e0bd220ac2f526be100a209c3b7098d04b60969160815b04b40564411825a1452206c12d081902a609680a8824b04b4092421f825a242210ec12d0439085e096821e82cf04b410b410b82ce042a0b1c16302150fe61fc810a87eb0fd4085409b8136042a052c0a50215023e047810a861f0c3c08540ef81de042a207c50902150fae27e810a87b3140c085415582aa042a0adc15b0215054e0a9810a82bb0574085415982b2042a04cc0990215082e105810a811b0234085414b8296042a08bc1170215046608c810a8237046c08541138226042a073c0e7021503b6076810a82af055c08542038406042a08ac115021505460a8810a81d308b407443af8aa20faa07bc20f01ed09364c3824c8747) (q (ReplayFast.packedGroup 6 0x35421b802b0002044c163848d01c6045c31d8229061a0b8400b41178b320bd402a83b7075d038e27a80e2822702f431d804d036210dc08e813e817b02f40e0822902261b9417281bb036e06640cb8331043a0fe44d180d107060c82089c0bd038208a4089855b033206541988223079e0ff43934113844608a412440bd847a08a405e80ef091a0b940c88330817b0704015804d00024ffc1c6822905ca07fc230859b0192072c08983f9014502e61b4806585ca07fa015c63b009a16e420385b5092a125c244802b00ca0c3c03fc1470196029a032c23d01aa0b6c02fc0bd034500ae015863b009a16e4203830f09120e34000822905ca06240ff402b801a16e42da8495091200ac10e8197036e537402f86c100a9017e24a8497028d00ae9678126801b017c114804d273e00041c6813502da07fc11e863b0056003408b82ad00fe019418c80b880ff08a402681ff0c760e34000807e801b035416d939f045201340ff848d001a06461c6800100ca062605c83690e460bd208bc23d01aa017c114804d273e00041c6813502da07fc31d802b028e0dc42458189022e029a0c4c2db001b027c00684f502ef1994876416d83a203ac1558188824f013411481ff033206d203fc319135d017e02f802b026a08f41c6863b000208a406a806500fe03f42da830525ce059c0e692d50b36117c24280a7024a045e18c922e81fb085c057407f891a047407e406581aa018616d807d02d5017e11e802b043e0fec02680a900b2110406a82db07921afc08190f0805700ac09a823d071a0134000822901aa017c1fc848908fe103c093859b039a0b7c9ff821b02da01fc07b405f81de017c051402b80be03bc09a838d009a18ec000822900ca00ac03082df133e48bc1b8831880c304d402f802b273e0134077838d00023d340a3806103b500ae9cf804d045212240aa802b0365019611e80d500ca0554057406581de04d41c6804d0c76000411481170b0e073c16f899f005601941b883190ab9045e02f8135071a013400082291e9a018408b81c705920bac218833c822f03bc15581db021605dc00581f5054501861c6863b000208a408b806102320e4415682cb28de0bea0c4cf4d028d049e0ae80e880bf08f406a805f02ba02ba02fc127071a013431d822903120b7c02d805f032106261c6800d045200040268135024e16e40c48f4d059506460778229133e0dc41d5418987d64b5422e91af05bd049e0778135071a013431d80010452101ca6e83f9011e0b7c09382cb137e5bfc1114135847a0e34026863b000208a42c287290b320abc0e083f306ca070c07783f913460aec0e48305086e082c06a82450706157417a8159031201b40a895d5237607fc17581350736069c0c881d50682183c08380e50ac64c720eac33906a60d5c0ea89168323035416c819106720d4c1ab81d58ac638641a295ec834f069c1d082d906964c7447b856301c9070e0e1863b04520abc0e083650b32161411e838d009a00040e48305048a0e0c0ac855d01a20dba0e4c7390445071627b84e306d9070e0e08739023a088a0e0c63b009a06c6b5b8406835b0b5c079410d84ea3cb2007c00f0219037e00780de8243003c09041a7801e0f72043c00f010d0646007833e830b003c0c2417d801e0e5a0b8c00f12a9058600784b0821f003c4594003801e000a07bc00f147503960078b6481c3003c58c40cf801e2c4a055c00f15a5020612b80c10d9a0892020c06112f100c600b864d018d00a63268016804b003c070400580521da41b08741004a14c400287050062010404080ef014a053c00582868103003c11d821700e613dc1b183d314960934b6e404180820d8421f8243080d010627a821700e500c601280050e0a00a43b485bd06c2083ca0080810b1e16242ca859708ba117c23080ab063200c42de8361047e07fc0ca8040810314c42de836106ba12740788331080e0654021c307036d0016007823b041e00140f582c30e6e0e641cf80f704821982020c55d075e0152012c00f01aa08ec01487690b7a0d840218385079e4ce490580ab0d7e00941bc834707920102021c02906c200c4a97920b03ce0b0a018c00f047600a41b0808100861c9402a9615053100a600783610052033c087823b0062035407289ad0e4a0af4b0a827681cb003c072415f8cca06b2072c23b005201aa018c00f0476043c067802906c203941f580310e4a0a749a182bc80630394050815d001e021c018413ba46e0872087c0cf021e04ec15c920b058904ee00780290cc208ea087c00f041e0014014823b0cc20b0c39b824101ed03f610b813a81e7003c16a40cf819e0396014800f04760a4c070c2dd05a9033e1b080ef028d00be35f82bc805300a43a680f307f21da401780fd01ca57d44db402f805e0d840a7402f8052033c01780fd01c100be067810f005218e407983ff07f21b9c107858908fe117c12f83650e421c9435f855d078e196c01782ef008a0a3c05440e1821e00a43a680f307fe0fe43b485bd06c20384252859b2a060ff41fd85cd06c2051c14e94f1022708740af410f8b7a0d842c780010949033e014874d01e60ffc1fc876906c203f439280e5136e1afc06740f3805203cc07ec17129cd03ce01480fd0e721cdc07940fdabea00a439286e70ed20d84b7f840d01fa1afc2f0815d0016) (ReplayFast.packedGroup 6 0x31414a80670412005c1a181851f31031602084fb018a0d841b88025007e1a3c26783bf07921bbc44f86da818b031406a85dd015d01162a287250332007c02280ac818b03142ee82790bc1031614a814e80ff51bc49a4041808201fc020840f044502a60af80d4811702840dd407f801603bc035c2c5008f1c24002404181de02a403585b50bbe012c02086bf122a1e4c174800102a20cda020c0a901de01ac2da804b090618cc2ef85c904120104ae69355022a05442a5841b0002015c045829f0d024e3c157872503510106011806b01de012c03f84370b9202a402087250e460314051804729ba146c2258295003d031631987f52456101a054c06b015203bc02085b500fe127c0be845d0d7e0f241f1905e815301ac19e807f84161de2026c725003d0106020830100d60c1410583c902fa0cf4873915902421b5c099915a808303bc03f85b50152013424f859708ba0674020842281531afc077804b09060fdc000807f060a16d4a7e836b06e2082422083b70232054415a82f505be1934173407f81de012c03f8441076e046c040830f0f260bd2040c289043605e406a407f81de010403f80a5061200046bf817280ff03bc06a807f0002128422391c280ff03bc0208057268609a2037c2e309be0f32035c223086600141b087090515016e1568164808307a44ca864d03ca470c02084a080b30c3c201404d8b02163c24f404b809a1282020c001059d00de15581648063107408c84c6805f048c180836c804f016c0cb80a880270c0c020401180020a7a005c00b00020ff41fd829e80170004009800b02b60aa4008400b804e002c009813b042d009e0238030802700040098027006e062a013c0130002012c02b401380020aa4009804b000200460a78633002214c420040138002002c009802f004e01640ec402780d60be4a738026805f01bc01782eb02de07640da80f8805f08bc0ec802f063501be1668367269d004e037804b00260004a87814e80df004c00082a91a6d016601783228027004c01b80010062039c0a74031806e00041548030809b00040a740378c660602005c769001500c60a7818b00960312017c70f0859005e0658059024900464be804b0771002e079803f0002002c207801112fa100402585b3052d004631980090d2a0eb2005c5dd005a002c02381df12fa16cc31b9296801700fc01682dd0016002434a94810561002e15b863312fa0044009804b04aa51ec43880f6800318ec02680170002002c4be802d881e03cc16e800c803701ec07b400d899e0cd2005c001099e005c005800d023a0f8409793d9007e006c16e833480370ce41af8333063d000600b8037245600dc00d8017005e01343928721000213d407b807b00de092a000c037002e00b4017801b02ce176c31d804d0b92002c006800104520fcc0ac81ed240a00c201bc017005a00bc00d81670bb618ec02685c900160034905800104524f642038133006e1c84747960702b24d3c37281ed23d607fa01bc04d0016482c017863b080e04cc9ec83bf06e200c604391288047020412b86d70d9e084a00dc017005a176c31d804d0016482c00d829502ae02944be8407004600c430480e280630efc37f834c8047005c016801b02a218ec026800b241602944be802323760a3c14a871f0d7e196a011c63b009a002c905801700360294203897d005a055c14a820b0bb600bc11485570e4e1bfc0188321083619540be83c9067a021c892401b802e002c00d80370e4a48aa00dc017005a176c005920b0c760134114801b082e25f420380ef137e008c20d89ab122a0a72011c3210dfe4a5a00dc017005a176c105800b241618ec2e4800d000208a4063801b0046039c03f80a70cfe03242cd817d24060c6406880f504de0abc19d813c81eb1564000825303ad034600b802d041617240178001033e1572063c017005a176c105863b009a000411480c705ea25f407780a701a20c6438e80e386e200c2063c017005a082c00080e3014e0b1c06340e38aae03462e4812a817b086c039402f802e02f4005920b086e00bc1838305023a04cc4388270805f02f431d804d080e4a6405e863b009a00bc203800b0e4a031c39286ff086e17240ec822906e20c8406894e7004a0a4a068c4f5032a0eac32a8080806300c406884a2805f02f431d804d080e002c0ec848b2532177427d8725062600ba068c45f069902f6005920b009a4e8c00b800b241618ec026897d060e06ec0db85dd01a1005e0058223001b0014066400b80160334111800b2de24f62005c00b002e00340b2823d038203d405e80d50ed200fc07182d9022e0d2c17e8833020d038e1ab83530672044c071411785b20442089c1bf076e1cba07ac017038208f406a83f3001a059407a8357122e0ce42b184d281eb08f406a82db01ee0d2c08840e386ae0d4c1d081bf067102f6207820b0059002e05e8017001502f611e80e880bf08f40748017042d00ae39383ef0ab9005e00b81c1061e08f406a82db07f6017c31d804d0362005c015863b001a0e34000822907f60c141f88375002a266438f80bd061a0c8412f868300a902f61c682290e420c74374832104be117c2cd84a301d6074a00bc02b001a02f400b804d0c7606c40268437000208a408e8871071a06dc0b0833b05ca066406180f5239207fa00bc23d017a)))) (q (q (ReplayFast.packedGroup 6 0x54c005861b035e0aec1168039006e07fc0b4813904ba003c00b80070286061c0fb4039806600ec018801d04fe186c0ae8153035e3d5c00780b5015100ce01d800b00a200cc01c842b04b900e601d8051026100ce0d780310d9a007413f803b0016014402d861b07ea4d0c0198ee11dde00e4007800704d900ce30d83c100661f643c580470106014c7ac405b8cba3be47d78fb31ec608e40b84051801600c400e827f0d9a0aec32e805101aa0a6c10a806304c619641e3403b80b6000c02e8230803b000c00e803a80bb0544039403b8576063200ec05b00621b3415d815d2042016c0ae8681003a0aec80f961500b6057401881af0576017480a803b1ed9017615d805b02ba054c7cb4051a4da0caa01dc03b00ea043a018c2bb035606bc01880031efe0144772815d1edd014601881af00063dfc0058f7d08560a146d280511eb605547b740318006068c018861b05761974005826b02d605041288239001d00c630d8031016e003c14181108063000c08281530345005e3a9803080071b5c00180170d02017400e825080bb005c02dc65d05760a7a00bc6d10011000e00b805b0da21b5c30c842700063e0415c907d099e02c432e83e70612023c05280d51832035a02dc1af0dae1864213817b0007005c237803b07da477c001404b876e101200ec01d0c66006a023c949001d006617b800c800b0b74002833d076207e2002c0052c4a0062021c6330cfe008417f401981ee006404b800480330b7400c8077007d00663b4800585ba0444002834101a90016171800509ee0062002c047042e08740cb800500850126392828a808f0b7404a4005800a1042022c005112101060028444807b001420a4035800a033200ec005003900c600283ba805f00141dc402d800a00f2014c005138d009e0029674804b0014a884023800a542a010c00529c1006e00286a2802f13bc00640158b2e00c2009c30f0101004600285fc801b0eb4002c041004a001400b800d04ad001600282230d7e16d400889bf001a117424f8001002e245414c4011802e00340208025002600440f740138046010401285b500361abc07580f101a6005c006806d002613d4876866501aa1afc0a481010f4a04b445480150db625e40be96e3017646ec010868500f60322009c0230b6a006c00b800d0026000416381f1073a108c994819c8027006c07580f1002e00340208049004e283c261840506520f9418c8012804f006c0248017001a110435e86570531004e2e580131272484a011c0050445008600b800d0041006e00b800d0045005e079800d002e010400cc2dd0345005e02082dd0032003423484f709c613d400b81c5005e04cc22094fb00ba035200bc5b50036003400a804109ea138c00b82dd0032009c06a802908820c04a7d805c80530ddc4198372804f010427a813280370064020801b01aa009c1ab8079068a0422013c0410036035416d8019002e00340d1804101aa009c16d800d09c613d408382b306160772013c34b10ad006e00c8133008213d4006801b03050066020802500820064099804101aa0b6c0028389005203f410f85b508860df40b387250e4603cc04281fb03b2157407f8026805300141c4804101aa0b6c014837d03f61c8c4cc80ae8053010406a82db003300341e24017808200a400c801709ee00340168793134a00040b9402da9fa193400686bb0f2600b48d581f1031500b62da82e28053005c00c804109ea11a427b84e3001a00bc2da84430602081408182c1013a07d4048837b070602e200cc019009a003400082bb0941006601b805b002e06bc8fb8041004a13d427184f7001a11a418080db020600bc09285c90e4648ba00bc00d008200940d14005801a0d840028029000a00341b0804b01d616f406e8047050218bc11340058ed20d8400680550d7e00341b0804b01d616f4002804108ba127402f80ee801b00340168222801b0104006803501aa06b424981f300c212440758005071a01ac1ff807d002e1c240688723050208cc06587cd0b22006402280e31e51005e0168005054a003401a80d500d60ffc3328041035a018424080f100ce39bc00b80ad018a047c038820080d700140168041001a00d406a849303e6018407880eb081a024c03580668127035400b8a0f0126027c01381a5054d018601a804101ea087c06a806101f903d601a80d50082047407e4035805a003407a803f01a6133c0208035042e08740cb81b700da0b8c2d185d7110e1e94012814881eb0034002849301d608f424880ef8e120a02074c3d102c9038e1a7839481a305140b240cb869e0582064c17502c9031e7878164818b3c5c0b240b9855e0592054c34f0d8102760e681648123071c0b2407b869e0cea038c34f077901ae002870907060dec1134067800a002c0338665078e155c384872680cf0104006806101fa124c0f980f101d6002cadf80b9078d018602080610239005e17980ae801b00340208017004a0dac0a782410c5e02a200bc00b023a005a01ac041004a0252006c00d0016005e0358222801b17740068017023a0104038807b04ca13ec00584cf08d20f2435f8067006a418a033c0f3004a1da401f86dd113a395c0704017802e13ec1e486a8801b010406a82db0019005e08e8041002e087c06282950099005e02080250bba13ec0748091013a) (ReplayFast.packedGroup 5 0x189411a401f80120a4200ec00d0112005600b84130b06006c09b801d02c6011400a401d8012006c00b84130b1e0edc01f801d0412028c04d863f076a1c8c020401d8036005c20984650b1e0edc0768029082e1c8c107832c8037004c05540178026046c055400f8992132c00785cb0042005c315828a802b004c1aa80ed01ce00cc0cd83a903fe00541e140178ab218a403f401380120034079801701aa0b64003801301da039c01f81e10b961da4144801b09ce008c73687250e46083c8658347015e07640ab82e501f607fc03482748037172c1db830f00b2010401e862d0706146c2dd8707041e0b4415080c30055005e0048359002e001c0528418802f0034003801301ce078427380bd005a591c00b94010035005e026829e8027004c0a78017003d004e0048013006a00fa009c00d000e078400e8089001200fc009810a803b002401f8769000e078410d801d076e016200ec1e10436001c00e802301aa02841464023801a03cc27382d902ed00760f0821b000e18bc00e8151014200861eb8934803b003427381e10436082400380a7022a046400d80d50242016a00dc23f00c900660048358802725c4009400f8a961ada004c00d00a2006c26780191dee1d0434a8009001e00043198409005d003e028801b0032003427384ef083e160c26784d5079a0074007803b23ee352c33d81468033003434a8009001a006c27384ef099e1d0400c81510046010c21e804b0c520082011c00d003613541e64019801a006400d84ef09ce13543a08023000211241e64023805e18a414f4019801a006c277874109aa055c00c8023053e18a401380370799006e006869500121d04012920100ba003400d81bd0b0e001c02885ad00a6177c07083d90e560f341e48df10e79014e00680f300a602ac02885ad0d2a084407b83b101c24c943e392511f45006e00680f3000e1d0400d86810c1a009402880530156017c10880f7069202cc07481d880bf014c340867d00be0cf4048405f81e6014c03d827c80bb18c431a801e80b705440aa8d33021a432a029c00d0d2a0024079874100a200141058033004a470c1e481fc80a30b8c3a085cf0445013e18793d2808f0f540064045801a13ac039403b87ea11240a58412807323740064037801a139c27784cf0c12118c1d98413004207940a6403387b202fa018c04500e5007600684e709aa012c1e6400f87ea0bfa003c00501e5000e00e861b006209fc003800f0d9a06bc001820d0342002c13082370fa247fc027827326860fd4215819302ba063a007c0b7001d001e01886cd007600cc0a9815d1f3e00cc01d8031003a09fc06a8099011a)) (q (ReplayFast.packedGroup 4 0x1c10180030002004c00581b929be035401180e48007000c0038203006100360158003001a00c4004800d00560004005801329be14f2009c0010016005400980d5001e0942009c007011500360158355000e007c29e8015002e006c01086ef06e600040058155001a03541c58028801b0024000800b002a238c43f931f0026003c33284e122c6003487586af0d1e102c02484cc805b001c017402b800e00ac017802d06a900be101804e805b0e9c01c837280570fd4000402580320094171804710f60784070817d07923862012c0190012000400594df05c6033c00480010016001c1fa801700360054377802501aa0e04014c25903b10026004803e804f0f2c079400d86a20032012c12901e5008e25680f2804310bc006401dacde03ca00dc7810019005e9b5800c802b0fa400640138b420032008c34b01e5003e16c80f2800b0e94079400389ce0032000c0f3000a002400e801b0406082c00a803f001e008c06a8003000208f4a6f800d05c6033c06f936a8007003c00e800300aa053c0c581572c2a0cda001c00d002a003c273801d0182068c366800300ae03b40ab8011066e245442d400f8012005400b803f002617e40074013801a007400d801509ce005c00984a90e4a0994101817f04ce08c406c879b0faa021c17c823d031a) (q (ReplayFast.packedGroup 1 0x4417180e10006159c01340078e120e02000c4cf000201ba001c0f7004a006400180ab000e080c0cb80c7023600b40378030800700ac0068009032e) (ReplayFast.packedGroup 0 0xc82e30012002c06a80070006038400081d9000a0072005c003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32090 : (runProg 6 (evenMask 217) (s32090,get4 s32090 0) p32090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h56 h64 h74 h78 h87 h88 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R (R Z7263 u30 30) u74 74),(R u1 Z3 1)⟩,⟨Z776,(R Z4798 u127 127),Z776,Z776⟩,⟨Z1778,Z5371,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6304 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z162,Z3761,(R Z7434 u92 92),Z162⟩,⟨Z1003,(R (R Z4968 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1973,(R (R Z5553 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6518,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z304,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7695 u92 92),Z304⟩,⟨Z1315,(R (R Z5089 u22 22) u78 78),Z1315,Z1315⟩,⟨Z2082,Z5781,Z2082,Z2082⟩,⟨(R u124 Z2976 124),(R Z6761 u74 74),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z477,Z4513,Z477,Z477⟩,⟨Z1546,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1546,Z1546⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R Z6978 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7304 u16 16),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4858 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z5407 u127 127),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z6342,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z3828,(R Z7506 u88 88),Z184⟩,⟨Z1042,Z5005,Z1042,Z1042⟩,⟨Z1992,(R Z5607 u127 127),Z1992,Z1992⟩,⟨Z2780,(R Z6570 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4200 u23 23) u87 87),(R Z7743 u92 92),(R Z347 u87 87)⟩,⟨(R Z1358 u74 74),(R Z5119 u78 78),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5856 u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6801,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z565,(R Z4588 u127 127),Z565,Z565⟩,⟨Z1576,Z5239,Z1576,Z1576⟩,⟨(R u45 Z2331 45),Z6156,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,(R (R Z7109 u30 30) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R (R Z7344 u16 16) u30 30),(R u1 Z45 1)⟩,⟨Z922,(R Z4911 u78 78),Z922,Z922⟩,⟨Z1875,(R (R Z5442 u22 22) u127 127),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z6390,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R Z7639 u88 88),(R u65 Z221 65)⟩,⟨Z1131,Z5036,Z1131,Z1131⟩,⟨Z2035,Z5709,Z2035,Z2035⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6618,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z372,Z4305,(R Z7777 u30 30),Z372⟩,⟨(R u27 Z1418 27),(R Z5152 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2221 43),(R Z5994 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3158,(R Z6849 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z625 45),(R Z4736 u22 22),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1630,Z5283,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6218 u74 74),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3456,(R (R Z7180 u16 16) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R Z7375 u16 16),(R u65 Z125 65)⟩,⟨(R Z986 u91 91),(R Z4936 u127 127),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1925 109),(R (R (R Z5520 u23 23) u87 87) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2635 56),Z6442,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z271 u22 22),Z4008,(R Z7660 u88 88),(R Z271 u22 22)⟩,⟨Z1254,(R Z5067 u78 78),Z1254,Z1254⟩,⟨Z2058,Z5755,Z2058,Z2058⟩,⟨(R u49 Z2898 49),Z6713,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4388 u23 23) u87 87),Z7820,(R Z402 u88 88)⟩,⟨Z1497,(R Z5178 u78 78),Z1497,Z1497⟩,⟨(R u43 Z2244 43),(R Z6056 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3234 u64 64),Z6895,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5329 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6260 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,(R (R Z7234 u74 74) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R Z7281 u74 74),(R u1 Z9 1)⟩,⟨Z811,(R (R Z4813 u23 23) u87 87),Z811,Z811⟩,⟨Z1782,Z5377,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z6314 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z167,Z3765,(R Z7447 u92 92),Z167⟩,⟨Z1007,(R (R Z4972 u23 23) u87 87),Z1007,Z1007⟩,⟨Z1980,(R (R Z5561 u23 23) u87 87),Z1980,Z1980⟩,⟨(R u113 Z2725 113),(R (R Z6536 u30 30) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4156 u78 78),Z7723,(R Z321 u23 23)⟩,⟨Z1322,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1322,Z1322⟩,⟨Z2090,Z5791,Z2090,Z2090⟩,⟨(R u124 Z2985 124),(R (R Z6770 u16 16) u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1552,(R (R Z5222 u23 23) u87 87),Z1552,Z1552⟩,⟨(R u109 Z2319 109),Z6126,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,(R Z7002 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7314 u16 16),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4866,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z6362 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,Z3832,(R Z7526 u92 92),Z188⟩,⟨(R Z1068 u23 23),Z5013,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1996,(R Z5616 u127 127),Z1996,Z1996⟩,⟨(R Z2784 u120 120),(R Z6578 u30 30),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4224,(R Z7754 u92 92),(R Z351 u87 87)⟩,⟨(R u27 Z1364 27),(R Z5125 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2177,(R Z5962 u74 74),Z2177,Z2177⟩,⟨Z3105,(R Z6821 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z588 u16 16),Z4632,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1584 27),Z5259,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2335 45),(R Z6174 u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3412,(R Z7141 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R (R Z7357 u16 16) u92 92),(R u65 Z67 65)⟩,⟨Z927,(R Z4915 u78 78),Z927,Z927⟩,⟨(R Z1884 u108 108),(R Z5482 u22 22),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u49 Z2591 49),(R Z6410 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3879,(R (R Z7644 u88 88) u92 92),(R u65 Z231 65)⟩,⟨Z1141,(R Z5046 u127 127),Z1141,Z1141⟩,⟨Z2046,Z5715,Z2046,Z2046⟩,⟨(R u56 Z2844 56),Z6646,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4316 u22 22) u23 23) u87 87),(R Z7783 u30 30),(R Z379 u16 16)⟩,⟨Z1425,(R Z5160 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2225 43),Z6006,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6853 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4751 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5292,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3463,(R Z7191 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7389 u16 16),(R u65 Z130 65)⟩,⟨Z991,Z4944,Z991,Z991⟩,⟨Z1943,(R (R Z5536 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u124 Z2663 124),(R (R Z6460 u30 30) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z277,(R Z4048 u127 127),(R Z7667 u88 88),Z277⟩,⟨Z1279,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1279,Z1279⟩,⟨Z2062,Z5761,Z2062,Z2062⟩,⟨(R u113 Z2934 113),Z6723,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,(R (R Z4401 u23 23) u87 87),Z7843,Z406⟩,⟨Z1504,(R (R Z5186 u78 78) u127 127),Z1504,Z1504⟩,⟨(R u43 Z2251 43),(R Z6066 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6914 u74 74),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4774,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(R (R Z5333 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R Z6268 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3521,(R (R Z7239 u30 30) u74 74),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z7287 u74 74),(R u65 Z19 65)⟩,⟨Z821,(R (R Z4818 u23 23) u87 87),Z821,Z821⟩,⟨(R u43 Z1793 43),Z5391,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2519 113),Z6322,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z175,Z3774,(R Z7456 u30 30),Z175⟩,⟨Z1019,(R (R (R Z4978 u23 23) u87 87) u127 127),Z1019,Z1019⟩,⟨Z1984,(R (R Z5570 u23 23) u87 87),Z1984,Z1984⟩,⟨(R u56 Z2736 56),(R Z6542 u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4166 u78 78),Z7728,(R Z326 u23 23)⟩,⟨Z1338,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1338,Z1338⟩,⟨(R Z2099 u120 120),Z5809,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2989,(R Z6781 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4557,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1563,(R (R Z5227 u23 23) u87 87),Z1563,Z1563⟩,⟨(R u109 Z2323 109),(R Z6136 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,Z7010,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R Z7323 u16 16) u30 30),(R u1 Z37 1)⟩,⟨Z883,(R Z4875 u127 127),Z883,Z883⟩,⟨Z1859,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6372,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z192,Z3847,Z7543,Z192⟩,⟨(R Z1091 u87 87),Z5019,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2020,(R Z5631 u127 127),Z2020,Z2020⟩,⟨(R u56 Z2789 56),(R Z6588 u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z356,Z4248,(R Z7759 u92 92),Z356⟩,⟨(R u27 Z1378 27),(R Z5140 u78 78),(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R (R Z2204 u74 74) u108 108),Z5970,(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,⟨(R u45 Z3119 45),(R Z6829 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z596,Z4675,Z596,Z596⟩,⟨Z1601,Z5268,Z1601,Z1601⟩,⟨(R u45 Z2339 45),(R (R Z6186 u74 74) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3433,Z7160,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7362 u16 16) u30 30),(R u1 Z89 1)⟩,⟨Z933,Z4921,Z933,Z933⟩,⟨(R Z1889 u108 108),(R (R Z5510 u23 23) u87 87),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2604 113),Z6422,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3883,(R (R Z7649 u88 88) u92 92),Z244⟩,⟨(R Z1145 u88 88),(R (R Z5058 u22 22) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2050,Z5727,Z2050,Z2050⟩,⟨(R u56 Z2852 56),Z6674,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z384,(R (R Z4368 u22 22) u127 127),(R Z7788 u30 30),Z384⟩,⟨Z1477,(R Z5166 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z6014,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3188 128),Z6870,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4757 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 Z1655 128),Z5301,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R Z2456 u64 64),(R Z6242 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3488,(R Z7200 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z148,Z3733,(R Z7402 u30 30),Z148⟩,⟨Z995,(R Z4951 u127 127),Z995,Z995⟩,⟨Z1959,(R (R Z5542 u23 23) u87 87),Z1959,Z1959⟩,⟨(R Z2677 u120 120),(R Z6478 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z292,Z4084,(R Z7675 u88 88),Z292⟩,⟨(R Z1302 u91 91),(R Z5079 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u56 Z2066 56),(R Z5767 u127 127),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2952,(R Z6736 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4416 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1509,Z5197,Z1509,Z1509⟩,⟨(R u45 Z2303 45),Z6080,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z6922 u16 16) u92 92),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩,⟨⟨Z753,(R Z4783 u127 127),Z753,Z753⟩,⟨Z1756,(R (R (R Z5339 u23 23) u87 87) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2502 49),(R Z6281 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3545,(R (R Z7250 u74 74) u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R Z7297 u16 16) u92 92),(R u65 Z23 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4825 u23 23) u87 87) u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1819 107),Z5398,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),Z6332,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z179,Z3817,Z7463,Z179⟩,⟨(R (R Z1037 u88 88) u92 92),Z4986,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1988,(R (R (R Z5576 u23 23) u87 87) u127 127),Z1988,Z1988⟩,⟨Z2769,(R Z6552 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z333,(R Z4184 u78 78),(R (R Z7737 u30 30) u92 92),Z333⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5822 u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2999,(R Z6794 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1571 u78 78),(R (R Z5233 u23 23) u87 87),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2327 109),Z6148,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3382,(R (R Z7056 u16 16) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R Z7338 u16 16) u88 88),(R u1 Z41 1)⟩,⟨Z907,(R (R Z4906 u22 22) u78 78),Z907,Z907⟩,⟨Z1866,(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6380,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R Z7601 u30 30),(R u1 Z200 1)⟩,⟨Z1127,Z5027,Z1127,Z1127⟩,⟨Z2028,Z5645,Z2028,Z2028⟩,⟨(R (R Z2834 u120 120) u127 127),Z6608,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z363,Z4284,(R Z7764 u92 92),Z363⟩,⟨(R u27 Z1386 27),(R Z5148 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u43 Z2213 43),(R Z5982 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3141 109),(R Z6840 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4704,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5272,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2360 109),(R Z6202 u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3451,(R (R (R Z7176 u16 16) u74 74) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R (R Z7367 u16 16) u30 30),(R u65 Z115 65)⟩,⟨Z972,Z4927,Z972,Z972⟩,⟨(R u45 Z1904 45),(R (R Z5514 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2617 113),Z6430,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z3976,(R (R Z7654 u30 30) u88 88),Z258⟩,⟨(R u56 Z1219 56),(R Z5063 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2054,(R Z5742 u127 127),Z2054,Z2054⟩,⟨(R (R u56 Z2861 56) u64 64),Z6690,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z392,(R (R Z4381 u23 23) u87 87),Z7805,Z392⟩,⟨Z1492,(R Z5172 u78 78),Z1492,Z1492⟩,⟨(R u107 Z2239 107),(R Z6038 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3200 128),Z6887,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4761 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1678,(R Z5312 u127 127),Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6254 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3495,(R (R Z7227 u74 74) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R (R Z7425 u30 30) u88 88),Z158⟩,⟨Z999,(R Z4960 u22 22),Z999,Z999⟩,⟨Z1966,(R (R Z5546 u23 23) u87 87),Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z6502,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4104,(R (R Z7688 u30 30) u92 92),(R Z298 u78 78)⟩,⟨Z1307,(R Z5083 u78 78),Z1307,Z1307⟩,⟨Z2076,(R Z5773 u127 127),Z2076,Z2076⟩,⟨(R Z2970 u60 60),Z6745,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z470,Z4452,Z470,Z470⟩,⟨Z1515,Z5202,Z1515,Z1515⟩,⟨(R u45 Z2310 45),(R Z6106 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3322,(R Z6950 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z772,Z4791,Z772,Z772⟩,⟨Z1771,(R Z5351 u127 127),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6294,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3553,(R (R Z7254 u74 74) u92 92),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R Z7275 u74 74),(R u1 Z4 1)⟩,⟨Z808,(R (R (R Z4799 u22 22) u23 23) u87 87),Z808,Z808⟩,⟨Z1779,(R Z5372 u127 127),Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z6306,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z164,Z3762,(R Z7435 u30 30),Z164⟩,⟨Z1004,(R (R Z4969 u23 23) u87 87),Z1004,Z1004⟩,⟨Z1975,(R (R Z5557 u23 23) u87 87),Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z6522,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z305,(R (R (R Z4135 u23 23) u78 78) u87 87),Z7708,Z305⟩,⟨Z1316,(R (R Z5094 u22 22) u78 78),Z1316,Z1316⟩,⟨Z2084,(R Z5782 u127 127),Z2084,Z2084⟩,⟨Z2979,(R Z6762 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z478,Z4515,Z478,Z478⟩,⟨Z1547,(R Z5209 u22 22),Z1547,Z1547⟩,⟨(R u109 Z2315 109),Z6116,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R Z6982 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7305 u16 16),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5410,Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3829,(R Z7507 u88 88),Z185⟩,⟨(R (R Z1063 u22 22) u23 23),Z5006,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1993,Z5609,Z1993,Z1993⟩,⟨(R Z2781 u120 120),(R Z6572 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z348,Z4204,(R Z7744 u92 92),Z348⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5120 u78 78),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2155,(R Z5862 u127 127),Z2155,Z2155⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6812,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z579,Z4600,Z579,Z579⟩,⟨(R u27 Z1578 27),Z5245,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2332 45),Z6158,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3395,(R Z7112 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z62 65)⟩,⟨Z923,(R Z4912 u78 78),Z923,Z923⟩,⟨Z1876,(R Z5458 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z6394,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R Z7640 u88 88),(R u65 Z225 65)⟩,⟨Z1138,Z5040,Z1138,Z1138⟩,⟨Z2041,Z5710,Z2041,Z2041⟩,⟨(R (R Z2839 u87 87) u127 127),Z6634,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z375 u16 16),Z4307,(R Z7778 u30 30),(R Z375 u16 16)⟩,⟨(R u27 Z1419 27),(R (R Z5156 u78 78) u127 127),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2222 43),(R Z5996 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3179 u64 64),(R Z6850 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4737 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5284 u127 127),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6220 u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3458,(R (R Z7185 u16 16) u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R Z7380 u16 16),(R u65 Z126 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z4938 u23 23) u87 87),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),(R (R Z5532 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2640 56),(R Z6450 u88 88),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z272 u22 22),Z4012,(R Z7661 u88 88),(R Z272 u22 22)⟩,⟨(R u27 Z1255 27),(R Z5068 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u56 Z2059 56),Z5756,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u49 Z2902 49),(R Z6715 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4392 u23 23) u87 87),Z7833,(R Z403 u88 88)⟩,⟨Z1498,(R Z5181 u78 78),Z1498,Z1498⟩,⟨(R u43 Z2246 43),Z6058,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3235 u64 64),Z6898,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4770 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5330 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6262 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,(R (R Z7235 u74 74) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R Z7283 u74 74),(R u1 Z12 1)⟩,⟨Z812,(R (R Z4815 u23 23) u87 87),Z812,Z812⟩,⟨Z1784,(R Z5381 u127 127),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6316 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3767,(R Z7448 u92 92),Z172⟩,⟨Z1008,(R (R Z4973 u23 23) u87 87),Z1008,Z1008⟩,⟨Z1981,(R (R Z5564 u23 23) u87 87),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z6537 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4158 u78 78),Z7724,(R Z323 u23 23)⟩,⟨Z1323,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1323,Z1323⟩,⟨Z2093,(R Z5795 u127 127),Z2093,Z2093⟩,⟨(R u124 Z2986 124),(R Z6773 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4552 u127 127),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1554,(R (R Z5224 u23 23) u87 87),Z1554,Z1554⟩,⟨(R u109 Z2320 109),(R Z6130 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R Z7003 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7316 u16 16),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4867 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z6366 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3842,(R Z7528 u92 92),Z189⟩,⟨Z1076,Z5014,Z1076,Z1076⟩,⟨Z2006,Z5623,Z2006,Z2006⟩,⟨Z2785,(R Z6582 u30 30),Z2785,Z2785⟩⟩,⟨⟨(R Z352 u87 87),Z4232,(R Z7755 u92 92),(R Z352 u87 87)⟩,⟨(R u27 Z1365 27),(R (R Z5126 u78 78) u127 127),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2178,(R Z5964 u74 74),Z2178,Z2178⟩,⟨(R u45 Z3108 45),(R Z6822 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z589,Z4644,Z589,Z589⟩,⟨(R u27 Z1585 27),Z5261,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2336 45),(R Z6178 u74 74),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3415,(R Z7143 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R (R Z7358 u16 16) u92 92),(R u65 Z68 65)⟩,⟨Z930,(R Z4916 u78 78),Z930,Z930⟩,⟨(R Z1885 u108 108),(R (R Z5487 u22 22) u127 127),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2600,(R Z6414 u30 30),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7646 u88 88) u92 92),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),Z5049,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2047,(R Z5716 u127 127),Z2047,Z2047⟩,⟨(R u56 Z2846 56),Z6658,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z380,(R Z4333 u22 22),(R Z7784 u30 30),Z380⟩,⟨Z1430,(R Z5163 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z6008,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6857,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4752 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5296,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3464,(R (R Z7192 u74 74) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3718,(R Z7392 u16 16),Z139⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨Z1950,(R (R Z5537 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u124 Z2668 124),(R Z6464 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z283,(R Z4052 u78 78),(R Z7668 u88 88),Z283⟩,⟨Z1286,(R Z5075 u78 78),Z1286,Z1286⟩,⟨(R u56 Z2063 56),Z5762,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2937 113),Z6725,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4403 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1505,(R (R Z5192 u78 78) u127 127),Z1505,Z1505⟩,⟨(R u45 Z2299 45),(R Z6068 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z6915 u74 74),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z750,Z4775,Z750,Z750⟩,⟨Z1748,(R (R Z5334 u23 23) u87 87),Z1748,Z1748⟩,⟨(R u49 Z2496 49),(R Z6274 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3522,(R Z7244 u74 74),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3587,(R Z7288 u74 74),(R u65 Z20 65)⟩,⟨Z822,(R (R Z4820 u23 23) u87 87),Z822,Z822⟩,⟨Z1807,Z5392,Z1807,Z1807⟩,⟨(R u113 Z2521 113),Z6326,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,Z3789,(R Z7457 u30 30),Z176⟩,⟨Z1025,Z4981,Z1025,Z1025⟩,⟨Z1985,(R (R (R Z5571 u23 23) u87 87) u127 127),Z1985,Z1985⟩,⟨(R u56 Z2745 56),(R Z6545 u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z328,(R Z4168 u78 78),(R (R Z7734 u30 30) u92 92),Z328⟩,⟨Z1340,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1340,Z1340⟩,⟨(R Z2100 u120 120),(R Z5810 u127 127),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2990,(R Z6784 u30 30),Z2990,Z2990⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4558,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1568 u78 78),(R (R Z5228 u23 23) u87 87),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2324 109),Z6138,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R (R (R Z7333 u16 16) u88 88) u92 92),(R u1 Z38 1)⟩,⟨(R Z904 u22 22),(R Z4882 u127 127),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1860,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z6374,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z193,Z3849,(R Z7578 u92 92),Z193⟩,⟨Z1093,(R Z5020 u127 127),Z1093,Z1093⟩,⟨Z2021,Z5632,Z2021,Z2021⟩,⟨(R u56 Z2792 56),(R Z6590 u30 30),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z357,(R Z4252 u127 127),(R Z7760 u92 92),Z357⟩,⟨(R u27 Z1383 27),(R Z5143 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R Z2205 u74 74) u108 108),Z5972,(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,⟨(R u45 Z3121 45),Z6833,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4676,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1619 u87 87) u91 91),Z5269,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u109 Z2356 109),(R Z6190 u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,Z7164,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R (R Z7364 u16 16) u30 30),(R u1 Z91 1)⟩,⟨Z934,(R (R Z4923 u23 23) u87 87),Z934,Z934⟩,⟨Z1890,(R (R Z5511 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2605 113),Z6424,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3884,(R (R Z7650 u88 88) u92 92),Z247⟩,⟨Z1146,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1146,Z1146⟩,⟨Z2051,Z5730,Z2051,Z2051⟩,⟨(R u56 Z2853 56),Z6676,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z386,(R (R Z4370 u23 23) u87 87),(R Z7791 u30 30),Z386⟩,⟨(R Z1489 u30 30),(R Z5167 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2236 107),Z6016,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3195 128),Z6871,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4758 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1661 128),(R Z5302 u127 127),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R Z2457 u16 16),(R (R Z6246 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3489,(R Z7216 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z149,Z3735,Z7406,Z149⟩,⟨Z996,(R (R (R Z4952 u22 22) u23 23) u87 87),Z996,Z996⟩,⟨Z1962,(R (R Z5543 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2681,(R Z6482 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),Z4088,(R Z7678 u88 88),(R Z294 u78 78)⟩,⟨(R Z1304 u91 91),(R Z5080 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2067,Z5768,Z2067,Z2067⟩,⟨Z2963,(R Z6739 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4418 u23 23) u87 87) u127 127),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1510,Z5198,Z1510,Z1510⟩,⟨(R u45 Z2306 45),Z6088,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,(R (R Z6923 u16 16) u30 30),Z3317,Z3317⟩⟩,⟨⟨Z755,(R (R Z4785 u23 23) u87 87),Z755,Z755⟩,⟨Z1768,Z5341,Z1768,Z1768⟩,⟨(R u49 Z2503 49),(R Z6282 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3546,(R (R Z7251 u74 74) u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z7298 u16 16) u30 30),(R u65 Z24 65)⟩,⟨(R Z826 u78 78),Z4827,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1827 107),Z5401,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z6334,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3823,Z7477,Z180⟩,⟨(R Z1038 u88 88),(R Z4990 u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1989,(R (R Z5579 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2770,(R Z6554 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z335,(R (R Z4188 u78 78) u127 127),(R (R Z7738 u30 30) u92 92),Z335⟩,⟨(R Z1355 u92 92),(R Z5116 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5837 u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z6796 u92 92),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4570,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,(R (R (R Z5234 u23 23) u87 87) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6150,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R (R Z7058 u16 16) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7339 u16 16) u88 88),(R u1 Z42 1)⟩,⟨(R Z908 u22 22),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1867,(R Z5432 u22 22),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6382,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R (R Z7633 u88 88) u92 92),(R u1 Z206 1)⟩,⟨Z1128,(R Z5028 u127 127),Z1128,Z1128⟩,⟨Z2029,(R Z5646 u127 127),Z2029,Z2029⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6610,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z365,Z4290,(R Z7772 u30 30),Z365⟩,⟨(R u27 Z1414 27),(R Z5149 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2214 43),Z5986,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3150 109),(R Z6842 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R Z4708 u127 127),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u127 127),Z5275,(R (R (R Z1623 u87 87) u91 91) u127 127),(R (R (R Z1623 u87 87) u91 91) u127 127)⟩,⟨(R u109 Z2361 109),(R Z6206 u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,(R (R Z7177 u16 16) u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R (R Z7368 u16 16) u30 30),(R u65 Z116 65)⟩,⟨(R (R Z983 u87 87) u91 91),Z4929,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1913,(R (R Z5515 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2626,Z6432,Z2626,Z2626⟩⟩,⟨⟨Z262,(R Z3980 u78 78),(R (R Z7655 u30 30) u88 88),Z262⟩,⟨(R u56 Z1220 56),(R Z5064 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),(R Z5752 u127 127),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6692,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z394,(R (R Z4382 u23 23) u87 87),Z7809,Z394⟩,⟨Z1493,(R Z5173 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2240 107),(R Z6040 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3202,(R Z6889 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4763 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5313 u22 22) u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2477 128),(R (R Z6256 u16 16) u92 92),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3496,(R (R (R Z7228 u74 74) u88 88) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R Z7429 u88 88),Z159⟩,⟨Z1000,(R Z4961 u22 22),Z1000,Z1000⟩,⟨Z1967,(R (R Z5549 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6506,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4116,(R Z7690 u92 92),(R Z299 u78 78)⟩,⟨Z1309,(R Z5086 u78 78),Z1309,Z1309⟩,⟨Z2077,Z5774,Z2077,Z2077⟩,⟨(R Z2972 u60 60),(R Z6753 u74 74),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z471,(R Z4465 u127 127),Z471,Z471⟩,⟨Z1516,Z5203,Z1516,Z1516⟩,⟨(R u45 Z2311 45),(R Z6108 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3324,(R (R Z6973 u30 30) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z773,Z4792,Z773,Z773⟩,⟨Z1774,Z5363,Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6296,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3555,(R (R Z7255 u74 74) u92 92),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7276 u74 74),(R u1 Z5 1)⟩,⟨Z809,(R Z4804 u22 22),Z809,Z809⟩,⟨Z1780,Z5374,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6310 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3763,Z7442,Z165⟩,⟨Z1005,(R (R Z4970 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1976,(R (R (R Z5558 u23 23) u87 87) u127 127),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6526,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z307,(R (R (R Z4136 u23 23) u78 78) u87 87),Z7716,Z307⟩,⟨Z1317,(R (R (R Z5101 u22 22) u78 78) u127 127),Z1317,Z1317⟩,⟨Z2086,(R Z5788 u127 127),Z2086,Z2086⟩,⟨(R u124 Z2983 124),(R (R Z6767 u16 16) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z483,Z4516,Z483,Z483⟩,⟨Z1549,(R Z5213 u22 22),Z1549,Z1549⟩,⟨(R u109 Z2316 109),Z6118,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R (R Z7310 u16 16) u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4860,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1841,(R Z5411 u127 127),Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R Z6354 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3830,(R Z7508 u88 88),Z186⟩,⟨(R (R Z1064 u22 22) u23 23),Z5007,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1994,Z5610,Z1994,Z1994⟩,⟨(R Z2782 u120 120),(R Z6574 u30 30),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4216,(R Z7745 u92 92),(R Z349 u87 87)⟩,⟨(R u27 Z1361 27),(R Z5121 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2175,(R Z5868 u127 127),Z2175,Z2175⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z6819 u88 88) u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4616,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1579 27),(R Z5246 u127 127),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2333 45),Z6160,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3399,(R Z7138 u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R (R Z7354 u16 16) u92 92),(R u65 Z64 65)⟩,⟨Z924,(R Z4913 u78 78),Z924,Z924⟩,⟨Z1879,(R (R Z5463 u22 22) u127 127),Z1879,Z1879⟩,⟨(R u49 Z2587 49),(R Z6402 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R Z7641 u88 88),(R u65 Z226 65)⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨Z2043,Z5711,Z2043,Z2043⟩,⟨(R u56 Z2841 56),Z6638,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4308,(R Z7779 u30 30),(R Z377 u16 16)⟩,⟨(R u27 Z1421 27),(R Z5158 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2223 43),Z6000,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6851 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4741,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5290,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6222 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3460,(R (R Z7186 u16 16) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R Z7384 u16 16),(R u65 Z127 65)⟩,⟨Z989,Z4939,Z989,Z989⟩,⟨(R u109 Z1931 109),(R (R Z5533 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2647 56),(R (R Z6454 u88 88) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z273 u22 22),Z4032,(R Z7662 u88 88),(R Z273 u22 22)⟩,⟨(R u27 Z1258 27),(R Z5071 u78 78),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2060,Z5759,Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R Z6719 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4396 u23 23) u87 87),Z7834,(R Z404 u88 88)⟩,⟨Z1499,(R (R Z5182 u78 78) u127 127),Z1499,Z1499⟩,⟨(R u43 Z2247 43),(R Z6062 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3236 u64 64),(R Z6906 u74 74),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4771,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5331 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6264 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3517,(R (R Z7236 u74 74) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R Z7284 u74 74),(R u1 Z16 1)⟩,⟨Z813,(R (R Z4816 u23 23) u87 87),Z813,Z813⟩,⟨(R u43 Z1789 43),Z5388,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z6318,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z173,Z3769,(R Z7451 u92 92),Z173⟩,⟨Z1009,(R (R Z4974 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1982,(R (R (R Z5565 u23 23) u87 87) u127 127),Z1982,Z1982⟩,⟨Z2731,(R Z6538 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z324 u23 23),(R Z4160 u78 78),Z7725,(R Z324 u23 23)⟩,⟨Z1327,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1327,Z1327⟩,⟨(R Z2096 u120 120),Z5796,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2987 124),(R Z6776 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4554,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1556,(R (R Z5225 u23 23) u87 87),Z1556,Z1556⟩,⟨(R u109 Z2321 109),(R Z6132 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z7005 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7317 u16 16),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4868,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6368 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3843,(R Z7534 u30 30),Z190⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨Z2017,(R Z5624 u127 127),Z2017,Z2017⟩,⟨(R Z2786 u120 120),(R Z6584 u30 30),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z353,Z4236,(R Z7756 u92 92),Z353⟩,⟨(R u27 Z1367 27),(R Z5138 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2202 u108 108),(R Z5966 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u45 Z3115 45),(R Z6823 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4648 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1588,Z5266,Z1588,Z1588⟩,⟨(R u45 Z2337 45),(R Z6182 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3417,Z7146,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R (R Z7359 u16 16) u92 92),(R u65 Z71 65)⟩,⟨Z931,(R Z4919 u78 78),Z931,Z931⟩,⟨(R Z1887 u108 108),(R Z5494 u22 22),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2602 113),(R Z6416 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R (R Z7647 u88 88) u92 92),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R Z5050 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2048,Z5723,Z2048,Z2048⟩,⟨(R u56 Z2847 56),Z6660,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z381,(R Z4352 u22 22),(R Z7785 u30 30),Z381⟩,⟨(R Z1439 u60 60),(R (R Z5164 u78 78) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2233 107),Z6010,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3185 128),Z6863,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5297 u127 127),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3465,(R (R Z7193 u30 30) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7399 u88 88),Z141⟩,⟨Z993,Z4947,Z993,Z993⟩,⟨Z1955,(R (R Z5540 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u124 Z2669 124),(R Z6470 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z285,Z4056,(R Z7673 u88 88),Z285⟩,⟨Z1287,(R Z5077 u78 78),Z1287,Z1287⟩,⟨Z2064,Z5763,Z2064,Z2064⟩,⟨Z2942,(R Z6732 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z429,(R (R Z4404 u23 23) u87 87),Z429,Z429⟩,⟨Z1506,(R (R Z5194 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u45 Z2300 45),Z6072,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3306 128),(R Z6917 u16 16),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z751,Z4776,Z751,Z751⟩,⟨Z1754,(R (R Z5335 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u49 Z2499 49),(R Z6278 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3524,(R Z7246 u74 74),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7293 u16 16),(R u65 Z21 65)⟩,⟨Z823,(R (R Z4821 u23 23) u87 87),Z823,Z823⟩,⟨(R u107 Z1815 107),Z5395,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z6328,Z2522,Z2522⟩⟩,⟨⟨Z177,Z3813,(R Z7459 u30 30),Z177⟩,⟨Z1031,Z4982,Z1031,Z1031⟩,⟨Z1986,(R (R Z5572 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u56 Z2748 56),(R Z6546 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z330,(R Z4170 u78 78),(R (R Z7735 u30 30) u92 92),Z330⟩,⟨Z1342,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨(R Z2101 u120 120),(R Z5816 u127 127),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2991,Z6787,Z2991,Z2991⟩⟩,⟨⟨(R u107 Z542 107),Z4560,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1569 u78 78),(R (R Z5229 u23 23) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2325 109),Z6140,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,(R (R Z7044 u30 30) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R (R Z7334 u16 16) u30 30) u88 88),(R u1 Z39 1)⟩,⟨(R Z905 u22 22),(R Z4904 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1862,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6376,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3854,Z7586,Z194⟩,⟨(R Z1094 u87 87),Z5023,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2022,Z5636,Z2022,Z2022⟩,⟨(R u56 Z2795 56),(R Z6592 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z359,(R (R Z4260 u23 23) u87 87),(R Z7761 u92 92),Z359⟩,⟨(R u27 Z1384 27),(R Z5146 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2210 43),Z5978,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3137 109),Z6837,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4688,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u127 127),Z5270,(R (R (R Z1620 u87 87) u91 91) u127 127),(R (R (R Z1620 u87 87) u91 91) u127 127)⟩,⟨(R u109 Z2357 109),(R (R Z6194 u74 74) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3437,(R (R Z7173 u16 16) u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R (R Z7365 u16 16) u30 30),(R u1 Z92 1)⟩,⟨Z936,Z4924,Z936,Z936⟩,⟨(R u45 Z1892 45),(R (R Z5512 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z249,Z3885,(R (R Z7652 u30 30) u88 88),Z249⟩,⟨(R Z1147 u88 88),(R Z5060 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2052 56),(R Z5731 u127 127),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2856 56),Z6678,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z388,(R (R Z4372 u23 23) u87 87),(R Z7792 u30 30),Z388⟩,⟨(R Z1490 u30 30),(R Z5170 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2237 107),Z6022,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3197 128),Z6872,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4759 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u128 Z1667 128),Z5305,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6248 u16 16) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3491,(R (R Z7217 u74 74) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z151,Z3739,(R Z7423 u88 88),Z151⟩,⟨Z997,(R Z4953 u22 22),Z997,Z997⟩,⟨Z1964,(R (R Z5544 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R Z6494 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4092,(R Z7679 u88 88),(R Z295 u78 78)⟩,⟨Z1305,(R Z5081 u78 78),Z1305,Z1305⟩,⟨(R u56 Z2068 56),Z5769,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2965,Z6740,Z2965,Z2965⟩⟩,⟨⟨Z460,(R (R (R Z4419 u23 23) u87 87) u127 127),Z460,Z460⟩,⟨Z1513,Z5200,Z1513,Z1513⟩,⟨(R u45 Z2308 45),Z6094,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,(R Z6926 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z758,Z4788,Z758,Z758⟩,⟨Z1769,Z5347,Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R Z6284 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R (R Z7252 u74 74) u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7299 u16 16),(R u65 Z25 65)⟩,⟨(R Z827 u78 78),(R Z4837 u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1828 107),(R Z5402 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z6338,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z181,Z3826,(R (R Z7502 u88 88) u92 92),Z181⟩,⟨(R (R Z1040 u88 88) u92 92),Z5002,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1990,(R (R (R Z5580 u23 23) u87 87) u127 127),Z1990,Z1990⟩,⟨Z2778,(R Z6558 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z341,Z4192,(R (R Z7739 u30 30) u92 92),Z341⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5117 u78 78),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5845,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6797 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1573 27),Z5236,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨Z2329,Z6152,Z2329,Z2329⟩,⟨Z3388,(R Z7062 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R (R Z7340 u16 16) u88 88),(R u1 Z43 1)⟩,⟨Z920,(R Z4908 u78 78),Z920,Z920⟩,⟨Z1869,(R Z5435 u22 22),Z1869,Z1869⟩,⟨Z2574,Z6386,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z207 1),Z3873,(R (R Z7634 u30 30) u88 88),(R u1 Z207 1)⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨Z2032,(R Z5652 u127 127),Z2032,Z2032⟩,⟨(R (R Z2836 u87 87) u120 120),Z6614,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z366,Z4292,(R Z7773 u30 30),Z366⟩,⟨(R u27 Z1415 27),(R Z5150 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2216 43),(R Z5990 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3151 109),(R Z6843 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z618,(R Z4730 u127 127),Z618,Z618⟩,⟨(R (R (R Z1624 u87 87) u91 91) u127 127),(R Z5276 u127 127),(R (R (R Z1624 u87 87) u91 91) u127 127),(R (R (R Z1624 u87 87) u91 91) u127 127)⟩,⟨(R u109 Z2363 109),(R Z6214 u74 74),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3454,(R (R (R Z7178 u16 16) u74 74) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R Z7370 u16 16),(R u65 Z117 65)⟩,⟨(R (R Z984 u87 87) u91 91),Z4932,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1918 109),(R (R Z5516 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨(R Z268 u22 22),Z3984,(R (R Z7656 u30 30) u88 88),(R Z268 u22 22)⟩,⟨(R u56 Z1221 56),(R Z5065 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,Z5753,Z2056,Z2056⟩,⟨(R (R u56 Z2865 56) u64 64),Z6694,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z397,(R (R Z4383 u23 23) u87 87),Z7810,Z397⟩,⟨Z1494,(R Z5176 u78 78),Z1494,Z1494⟩,⟨(R (R u107 Z2241 107) u108 108),Z6044,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z3209,(R Z6892 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R Z696 u30 30),(R Z4766 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5321 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u128 Z2481 128),(R (R Z6257 u16 16) u30 30),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3498,(R (R (R Z7229 u30 30) u74 74) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R Z7430 u88 88),Z160⟩,⟨Z1001,(R (R Z4965 u22 22) u127 127),Z1001,Z1001⟩,⟨Z1969,(R (R (R Z5550 u23 23) u87 87) u127 127),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6510,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,(R Z4120 u127 127),(R Z7692 u92 92),Z300⟩,⟨Z1310,(R (R Z5087 u78 78) u127 127),Z1310,Z1310⟩,⟨Z2079,Z5777,Z2079,Z2079⟩,⟨(R u124 Z2973 124),(R (R Z6754 u74 74) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z472,(R Z4467 u127 127),Z472,Z472⟩,⟨Z1517,Z5206,Z1517,Z1517⟩,⟨(R u45 Z2312 45),Z6110,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,(R Z6975 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z774,Z4794,Z774,Z774⟩,⟨Z1775,Z5366,Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6298,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3557,(R (R Z7259 u30 30) u74 74),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z7280 u74 74),(R u1 Z8 1)⟩,⟨Z810,(R (R Z4812 u22 22) u127 127),Z810,Z810⟩,⟨Z1781,Z5376,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z6312 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z166,Z3764,(R (R Z7444 u30 30) u92 92),Z166⟩,⟨Z1006,(R (R Z4971 u23 23) u87 87),Z1006,Z1006⟩,⟨Z1979,(R (R Z5560 u23 23) u87 87),Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,(R Z4152 u78 78),Z7721,Z309⟩,⟨Z1321,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1321,Z1321⟩,⟨Z2088,Z5789,Z2088,Z2088⟩,⟨(R u124 Z2984 124),(R (R Z6769 u16 16) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z484,Z4536,Z484,Z484⟩,⟨Z1550,(R (R Z5221 u22 22) u127 127),Z1550,Z1550⟩,⟨(R u109 Z2317 109),(R Z6124 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R Z6999 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R (R Z7311 u16 16) u30 30),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4863,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R (R (R Z5418 u22 22) u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z6358,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3831,Z7520,Z187⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5011 u127 127),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1995,Z5612,Z1995,Z1995⟩,⟨(R Z2783 u120 120),(R Z6576 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z350 u87 87),Z4220,(R Z7752 u92 92),(R Z350 u87 87)⟩,⟨(R u27 Z1362 27),(R Z5122 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2176,Z5960,Z2176,Z2176⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z6820 u30 30) u88 88),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4620 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,Z5258,Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R (R Z6170 u16 16) u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3403,(R Z7139 u30 30),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R (R Z7356 u16 16) u92 92),(R u65 Z65 65)⟩,⟨Z926,(R Z4914 u78 78),Z926,Z926⟩,⟨Z1882,(R (R Z5480 u22 22) u127 127),Z1882,Z1882⟩,⟨(R u49 Z2588 49),Z6406,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R (R (R Z7643 u30 30) u88 88) u92 92),(R u65 Z227 65)⟩,⟨Z1140,Z5045,Z1140,Z1140⟩,⟨Z2044,Z5712,Z2044,Z2044⟩,⟨(R u56 Z2843 56),Z6642,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4312 u127 127),(R Z7782 u30 30),(R Z378 u16 16)⟩,⟨Z1424,(R Z5159 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2224 43),Z6002,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6852 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4749,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5291 u127 127),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6226 u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3462,(R (R Z7190 u74 74) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7388 u16 16),(R u65 Z128 65)⟩,⟨Z990,Z4942,Z990,Z990⟩,⟨Z1939,(R (R Z5535 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u124 Z2662 124),(R (R Z6458 u30 30) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z276,Z4044,(R Z7664 u88 88),Z276⟩,⟨(R u27 Z1267 27),(R (R Z5072 u78 78) u127 127),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u56 Z2061 56),(R Z5760 u127 127),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2928 113),(R Z6722 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4400 u23 23) u87 87),Z7837,(R Z405 u88 88)⟩,⟨Z1503,(R Z5185 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R Z6064 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3237,(R (R Z6907 u74 74) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),Z4773,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R (R Z5332 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u49 Z2493 49),(R Z6266 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3519,(R (R Z7238 u74 74) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R Z7285 u74 74),(R u1 Z18 1)⟩,⟨Z820,(R (R Z4817 u23 23) u87 87),Z820,Z820⟩,⟨(R u43 Z1792 43),(R Z5389 u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),Z6320,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z174,Z3773,(R Z7455 u30 30),Z174⟩,⟨Z1018,(R (R Z4977 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1983,(R (R Z5566 u23 23) u87 87),Z1983,Z1983⟩,⟨Z2734,(R Z6540 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z325 u23 23),(R Z4162 u78 78),Z7727,(R Z325 u23 23)⟩,⟨(R Z1328 u30 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2098 u120 120),Z5797,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2988 124),Z6779,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u43 Z521 43),Z4556,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1558,(R (R Z5226 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u109 Z2322 109),(R Z6134 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,(R Z7006 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7322 u16 16) u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4871,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6370,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z3845,(R Z7535 u30 30),Z191⟩,⟨(R Z1090 u87 87),Z5016,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2018,Z5630,Z2018,Z2018⟩,⟨Z2787,(R Z6586 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z354,Z4246,(R Z7757 u92 92),Z354⟩,⟨(R u27 Z1371 27),(R Z5139 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2203 u74 74) u108 108),(R Z5968 u16 16),(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,⟨(R u45 Z3117 45),(R Z6824 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4673,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1591 27),(R Z5267 u127 127),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2338 45),(R Z6184 u74 74),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3432,Z7155,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3674,(R (R Z7360 u16 16) u92 92),Z88⟩,⟨Z932,(R (R Z4920 u78 78) u127 127),Z932,Z932⟩,⟨(R Z1888 u108 108),(R (R Z5498 u22 22) u127 127),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2603 113),Z6418,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R (R Z7648 u88 88) u92 92),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),(R Z5057 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2049,(R Z5724 u127 127),Z2049,Z2049⟩,⟨(R u56 Z2850 56),Z6662,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z383,(R (R Z4366 u22 22) u127 127),(R Z7787 u30 30),Z383⟩,⟨Z1466,(R Z5165 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z6012,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3186 128),Z6869,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4755 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1654,Z5298,Z1654,Z1654⟩,⟨Z2435,(R Z6240 u16 16),Z2435,Z2435⟩,⟨Z3467,(R Z7196 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3722,(R Z7401 u92 92),Z146⟩,⟨Z994,Z4950,Z994,Z994⟩,⟨Z1956,(R (R (R Z5541 u23 23) u87 87) u127 127),Z1956,Z1956⟩,⟨(R u124 Z2674 124),(R Z6474 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z289,(R (R Z4068 u23 23) u87 87),(R Z7674 u88 88),Z289⟩,⟨(R Z1301 u91 91),(R Z5078 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u56 Z2065 56),Z5766,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2946,Z6734,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4414 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1507,Z5195,Z1507,Z1507⟩,⟨(R u45 Z2301 45),Z6076,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z6920 u16 16) u88 88),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z752,Z4782,Z752,Z752⟩,⟨Z1755,(R (R Z5338 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2500 49),(R Z6280 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3525,(R (R (R Z7248 u30 30) u74 74) u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7296 u16 16),(R u65 Z22 65)⟩,⟨(R Z824 u78 78),(R (R Z4824 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1818 107),(R Z5396 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),Z6330,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3816,Z7462,Z178⟩,⟨(R (R Z1036 u88 88) u92 92),Z4985,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1987,(R (R Z5575 u23 23) u87 87),Z1987,Z1987⟩,⟨(R Z2759 u22 22),(R Z6550 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z331,(R Z4172 u78 78),(R (R Z7736 u30 30) u92 92),Z331⟩,⟨Z1351,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5818,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,Z6788,Z2997,Z2997⟩⟩,⟨⟨(R u107 Z545 107),Z4562,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1570 u78 78),(R (R Z5230 u23 23) u87 87),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2326 109),Z6144,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3380,(R Z7053 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R (R Z7337 u16 16) u88 88),(R u1 Z40 1)⟩,⟨(R Z906 u22 22),(R Z4905 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1863,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R Z7595 u92 92),(R u1 Z195 1)⟩,⟨Z1126,Z5024,Z1126,Z1126⟩,⟨Z2023,Z5638,Z2023,Z2023⟩,⟨Z2804,(R Z6594 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z360,Z4280,(R Z7763 u92 92),Z360⟩,⟨(R u27 Z1385 27),(R (R Z5147 u78 78) u127 127),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2212 43),Z5980,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3139 109),(R (R Z6839 u30 30) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R Z4692 u127 127),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R (R Z1621 u91 91) u127 127),Z5271,(R (R Z1621 u91 91) u127 127),(R (R Z1621 u91 91) u127 127)⟩,⟨(R u109 Z2358 109),(R (R Z6198 u30 30) u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3439,(R (R Z7174 u16 16) u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R (R Z7366 u16 16) u30 30),(R u1 Z100 1)⟩,⟨(R Z959 u23 23),Z4926,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1898 45),(R (R Z5513 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z3886,(R (R Z7653 u30 30) u88 88),Z256⟩,⟨Z1218,(R Z5062 u78 78),Z1218,Z1218⟩,⟨Z2053,Z5736,Z2053,Z2053⟩,⟨(R u56 Z2859 56),Z6682,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z390,(R (R Z4380 u23 23) u87 87),Z7797,Z390⟩,⟨(R Z1491 u30 30),(R (R Z5171 u78 78) u127 127),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2238 107),(R Z6034 u74 74),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3199 128),(R Z6885 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4760 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5306 u127 127),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6250 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3493,(R Z7225 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z152,Z3741,(R (R Z7424 u88 88) u92 92),Z152⟩,⟨Z998,(R Z4958 u22 22),Z998,Z998⟩,⟨Z1965,(R (R Z5545 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z6498 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4100,(R Z7682 u88 88),(R Z297 u78 78)⟩,⟨(R Z1306 u91 91),(R Z5082 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u56 Z2069 56),Z5772,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2968 u60 60),Z6742,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z466,(R (R (R Z4420 u23 23) u87 87) u127 127),Z466,Z466⟩,⟨Z1514,Z5201,Z1514,Z1514⟩,⟨(R u45 Z2309 45),(R Z6102 u74 74),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3321,(R Z6928 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z764,Z4789,Z764,Z764⟩,⟨Z1770,Z5350,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z6286 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3550,(R (R Z7253 u74 74) u92 92),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7300 u16 16),(R u65 Z26 65)⟩,⟨(R Z829 u78 78),Z4849,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1830 107),Z5406,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),Z6340,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z3827,(R (R Z7503 u30 30) u88 88),Z182⟩,⟨(R (R Z1041 u88 88) u92 92),Z5004,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1991,(R (R (R Z5586 u23 23) u87 87) u127 127),Z1991,Z1991⟩,⟨Z2779,(R Z6562 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z344,(R (R Z4198 u23 23) u87 87),(R Z7742 u92 92),Z344⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5118 u78 78),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5846 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6800,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4584,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1575,Z5237,Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z6154,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3392,(R Z7065 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R Z7343 u16 16) u92 92),(R u1 Z44 1)⟩,⟨Z921,(R Z4910 u78 78),Z921,Z921⟩,⟨Z1873,(R Z5438 u22 22),Z1873,Z1873⟩,⟨Z2575,Z6388,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R Z7638 u88 88),(R u1 Z213 1)⟩,⟨Z1130,(R Z5035 u127 127),Z1130,Z1130⟩,⟨Z2034,Z5708,Z2034,Z2034⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6616,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z369,Z4296,(R Z7776 u30 30),Z369⟩,⟨(R u27 Z1416 27),(R Z5151 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2217 43),(R Z5992 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3153 u127 127),(R Z6846 u92 92),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4732 u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1625,Z5279,Z1625,Z1625⟩,⟨(R Z2381 u78 78),(R Z6216 u74 74),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3455,(R (R (R Z7179 u16 16) u30 30) u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R Z7374 u16 16),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),Z4935,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z5519 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2634 56),Z6438,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z3996 u23 23) u87 87),(R (R Z7657 u30 30) u88 88),(R Z270 u22 22)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5066 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u56 Z2057 56),Z5754,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6702,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4384 u23 23) u87 87),Z7813,(R Z400 u88 88)⟩,⟨Z1496,(R (R Z5177 u78 78) u127 127),Z1496,Z1496⟩,⟨(R u43 Z2243 43),Z6050,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3232 u64 64),Z6893,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4767 u78 78) u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5327 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2483 u108 108),(R (R Z6258 u16 16) u30 30),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3500,(R (R Z7233 u74 74) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3760,(R Z7432 u88 88),Z161⟩,⟨Z1002,(R (R Z4966 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1970,(R (R Z5551 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z302,(R Z4124 u78 78),(R Z7693 u92 92),Z302⟩,⟨Z1311,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1311,Z1311⟩,⟨Z2080,(R Z5778 u127 127),Z2080,Z2080⟩,⟨(R u124 Z2975 124),(R Z6758 u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z475,(R Z4468 u127 127),Z475,Z475⟩,⟨Z1518,(R Z5207 u127 127),Z1518,Z1518⟩,⟨(R u109 Z2313 109),Z6112,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R Z6976 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z775,Z4797,Z775,Z775⟩,⟨Z1777,Z5368,Z1777,Z1777⟩,⟨(R u113 Z2510 113),Z6300,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3559,(R (R Z7261 u30 30) u74 74),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32090 ok32090)
