import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s30107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 1053944578863022218) (lf 5637521448) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013001) (lf 1117024657037197388) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192107185) (lf 1062977066146562152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83572078723204) (lf 8322048040) (lf 83572078723204) (lf 83572078723204)) (node (lf 16308986035) (lf 900822191598796858) (lf 16308986035) (lf 16308986035)) (node (lf 942163) (lf 6789194527430081380360) (lf 942163) (lf 942163)) (node (lf 13872496543863466033208) (lf 140749300006960) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220629) (lf 105561438314560) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 927851479636181038) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 1153055654421626892) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1153052360450097232) (lf 3244301) (lf 3244301))) (node (node (lf 12886220952) (lf 1080947480969199640) (lf 12886220952) (lf 12886220952)) (node (lf 106115691389105) (lf 8855337977568157040698) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117024664621449416) (lf 91270203015206) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178813))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 102260219002920) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 828737103797354504) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419117745) (lf 6789194542823244169252) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476787339) (lf 100060054863918) (lf 11476787339) (lf 11476787339)) (node (lf 134152767963284) (lf 109962706124872) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023641) (lf 8781478916191355863048) (lf 2023641) (lf 2023641)) (node (lf 136904835801273) (lf 1153051258790969392) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 204823) (lf 113262784675918) (lf 204823) (lf 204823)) (node (lf 94905178124558541550600218) (lf 136347495694382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 6494001589552452780046) (lf 6778560549) (lf 6778560549)) (lf 3473689)) (node (node (lf 1368103) (lf 837753100017549336) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1116994970223116346) (lf 581699) (lf 581699)) (node (lf 110016824881924623630630988) (lf 1062942981286101034) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585063) (lf 131948912148520) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920480632667160590) (lf 765699906710355976) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 10939760686) (lf 5301985295) (lf 5301985295)) (node (lf 105015642841239) (lf 136350985551968) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901657) (lf 9002947931467330224136) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 1153055657374416952) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330573028832560988168) (lf 8322285635) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592315) (lf 9150449851752004452406) (lf 4362592315) (lf 4362592315)) (node (lf 7449927719) (lf 8781587005880947834894) (lf 7449927719) (lf 7449927719)) (lf 3211559)) (node (node (lf 57727112241189) (lf 1080947480969445400) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 105559559405632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856700463) (lf 936846589766008882) (lf 62129856700463) (lf 62129856700463)) (lf 3473749))) (node (node (node (lf 11208351879) (lf 107212585041944) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607917) (lf 11543412782) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 738665109706276872) (lf 53331750395977) (lf 53331750395977)) (node (lf 991351) (lf 1153022671085568042) (lf 991351) (lf 991351))) (node (node (lf 5435940873) (lf 900822184887795747) (lf 5435940873) (lf 5435940873)) (node (lf 66524279136281) (lf 900822184887795758) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 855771899526365196) (lf 843877) (lf 843877)) (node (lf 141303889133760) (lf 140753863868476) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 7969822190145161576584) (lf 837764098891923480) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691405495) (lf 1080963973644025910) (lf 106115691405495) (lf 106115691405495)) (node (lf 62129453998121) (lf 792723705108496420) (lf 62129453998121) (lf 62129453998121)) (lf 3162419)) (node (node (lf 57728185999369) (lf 102266124582952) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 1117002666804412488) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856946257) (lf 134151156957244) (lf 62129856946257) (lf 62129856946257)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 8321876008) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 1117005965339394126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 141303419363537) (lf 1071986464424575084) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 109961364447364) (lf 102266124582947) (lf 109961364447364) (lf 109961364447364)) (node (lf 16443187379) (lf 102266124894266) (lf 16443187379) (lf 16443187379)) (node (lf 12544308436063486623764) (lf 8560081958509419560968) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905775554745) (lf 8560172052492199690288) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981044251920580612) (lf 109956800512067) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399027) (lf 109959484866606) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990819) (lf 801728704132038670) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 1153052362060709992) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 7084369463003828371480) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 102260219150394) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742763) (lf 1044926383753330726) (lf 7315742763) (lf 7315742763)) (lf 3309885))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994343) (lf 102262903357480) (lf 34637904994343) (lf 34637904994343)) (node (lf 12248998395249496195084) (lf 720652915320127496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9445818464107209818288) (lf 828752495416639524) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5167489029) (lf 107214866432046) (lf 5167489029) (lf 5167489029)) (node (lf 34638441930791) (lf 113261241024588) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 1044909887320457224) (lf 2023575) (lf 2023575)) (node (lf 9187586568371679461560) (lf 1062947375842558002) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 450583) (lf 13087014996) (lf 450583) (lf 450583)) (node (lf 12752216242) (lf 136347764326446) (lf 12752216242) (lf 12752216242)) (node (lf 15638241445) (lf 7674638246268285353998) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 88859811084653856798556166) (lf 7379562404179991855128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1116994970491748410) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314358860) (lf 828759099197292592) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3424585))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943850287122137102) (lf 8322187304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114363102445710) (lf 87970057519112) (lf 114363102445710) (lf 114363102445710)) (node (lf 68727597867093) (lf 8560118003799113007142) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723143) (lf 927848737836482614) (lf 5301723143) (lf 5301723143)) (node (lf 105015642742935) (lf 136350985584760) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006106264) (lf 1153049057083326472) (lf 136354006106264) (lf 136354006106264)) (node (lf 1711436586065756220) (lf 140750642249788) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 101715631349911) (lf 136352529088632) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362592303) (lf 8855337975369133785142) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 747685509006147604) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 31338833174537) (lf 83569326850072) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912811079) (lf 1080969471202164800) (lf 6912811079) (lf 6912811079)) (node (lf 7449927727) (lf 101165807665208) (lf 7449927727) (lf 7449927727)) (lf 3490135))) (node (node (node (lf 1122313) (lf 11544059944) (lf 1122313) (lf 1122313)) (node (lf 131954281685164) (lf 11543740462) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510223437) (lf 9002749773083725561864) (lf 6510223437) (lf 6510223437)) (node (lf 974951) (lf 1153025969620500522) (lf 974951) (lf 974951))) (node (node (lf 5436219405) (lf 107214866972730) (lf 5436219405) (lf 5436219405)) (node (lf 66524279021593) (lf 1080966172666970158) (lf 66524279021593) (lf 66524279021593)) (node (lf 876647) (lf 1098966279404814348) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 1153035866567475262) (lf 3219847) (lf 3219847))) (node (node (lf 483355) (lf 94568201322520) (lf 483355) (lf 483355)) (node (lf 12886466746) (lf 1080963974449463350) (lf 12886466746) (lf 12886466746)) (node (lf 108807456308923179341512744) (lf 855774099891798052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326259)) (node (node (lf 10994520702000933650442) (lf 113261241024552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527527676485861384) (lf 109959485063240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856716849) (lf 1062953976402378814) (lf 62129856716849) (lf 62129856716849)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 100061195714600) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 136347495694420) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057856721) (lf 140753461575790) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2885787659) (lf 11544059980) (lf 2885787659) (lf 2885787659)) (node (lf 12416491669) (lf 900825490133680192) (lf 12416491669) (lf 12416491669)) (node (lf 729111) (lf 6789203534629336137736) (lf 729111) (lf 729111)) (node (lf 141303956283625) (lf 8707800048277673082928) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268876947) (lf 113262784528460) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487963) (lf 8322121774) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852597349) (lf 882793497424855054) (lf 7852597349) (lf 7852597349)) (lf 3178773)) (node (node (lf 1466531) (lf 8855256894083166552088) (lf 1466531) (lf 1466531)) (node (lf 141300197695649) (lf 927843783457488954) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726059) (lf 140748629737510) (lf 15906726059) (lf 15906726059)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 61027123601455) (lf 105559559241768) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 720654014831771656) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 1062939679261163556) (lf 7986913395) (lf 7986913395))) (node (node (lf 94567463469188) (lf 13086851118) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407757334) (lf 136350985551948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 7674701293364533772296) (lf 5973385289) (lf 5973385289)) (node (lf 8389615731) (lf 855785088431390776) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 131948912312355) (lf 12282159251) (lf 12282159251)) (node (lf 173727132655674) (lf 7600896327959819272246) (lf 173727132655674) (lf 173727132655674)) (node (lf 16443547845) (lf 7010591488410552565774) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 100066766635142) (lf 8855301930079440338968) (lf 100066766635142) (lf 100066766635142)) (node (lf 46734412128261) (lf 105558754033728) (lf 46734412128261) (lf 46734412128261)) (node (lf 1080994218402152620) (lf 936845490254381104) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375437))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 4362477615) (lf 1117024657037197352) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 1044923083607834632) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272316500) (lf 140748628918310) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 113259295359110) (lf 100062001127478) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 100060658843694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 720654015100207116) (lf 614427) (lf 614427)) (node (lf 210014909153342) (lf 140751447654460) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 101715631349897) (lf 837753097467265048) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228341815) (lf 100061195894838) (lf 4228341815) (lf 4228341815)) (node (lf 16577781927) (lf 936836693356052500) (lf 16577781927) (lf 16577781927)) (lf 3260715)) (node (node (lf 26940786647049) (lf 1080947480969609240) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 1080969472007602240) (lf 13490512007) (lf 13490512007)) (node (lf 1080995317913796814) (lf 1044936279357980728) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3440987))) (node (node (node (lf 1677795333) (lf 105564055535656) (lf 1677795333) (lf 1677795333)) (node (lf 11289668611578869858322) (lf 100067101474870) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583965257) (lf 747672308961034248) (lf 7583965257) (lf 7583965257)) (node (lf 16712130743) (lf 7231952435987167510576) (lf 16712130743) (lf 16712130743))) (node (node (lf 1225023082331226124) (lf 927847081589604387) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 11511308769138242289688) (lf 105558217064494) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1892581) (lf 7674638245168773726220) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1153051260133146692) (lf 3285391) (lf 3285391))) (node (node (lf 1220749) (lf 819738698689396760) (lf 1220749) (lf 1220749)) (node (lf 35738356260921) (lf 864793388674187322) (lf 35738356260921) (lf 35738356260921)) (node (lf 136905372803301) (lf 1062939682751217700) (lf 136905372803301) (lf 136905372803301)) (lf 3522871)) (node (node (lf 90068884532267569981440010) (lf 136350985551912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147913) (lf 1080977167783411788) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454063665) (lf 936856485370658884) (lf 62129454063665) (lf 62129454063665)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907620) (lf 100063880069160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99740291179273090748661770) (lf 1117024657037197408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057660081) (lf 747687702123823140) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2885902347) (lf 13087637600) (lf 2885902347) (lf 2885902347)) (node (lf 101167016476820) (lf 105564659777600) (lf 101167016476820) (lf 101167016476820)) (node (lf 581655) (lf 7231952413996934955016) (lf 581655) (lf 581655)) (node (lf 136905641107641) (lf 8707908134668730171440) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253525) (lf 131954482479180) (lf 1253525) (lf 1253525)) (node (lf 34638576115755) (lf 6443139118) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315693637) (lf 1071944681774759950) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 1315106069256880132) (lf 7379535382582227583000) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1153027620231119008) (lf 1080966172667183162) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930667) (lf 93469226270762) (lf 68727060930667) (lf 68727060930667)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 109956800512040) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758551622) (lf 6789068426640514777096) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577896691) (lf 1153049058962374692) (lf 16577896691) (lf 16577896691))) (node (node (lf 122887) (lf 13087014958) (lf 122887) (lf 122887)) (node (lf 135802505339063) (lf 131952938975316) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 1153029265873731592) (lf 8120967257) (lf 8120967257)) (node (lf 1007723) (lf 1153035866164822072) (lf 1007723) (lf 1007723))) (node (node (lf 31337759285257) (lf 136350381572192) (lf 31337759285257) (lf 31337759285257)) (node (lf 173731159212093) (lf 837769594571014198) (lf 173731159212093) (lf 173731159212093)) (node (lf 7449944167) (lf 7231979438893234110478) (lf 7449944167) (lf 7449944167)) (lf 3260709)) (node (node (lf 1035927981061849222) (lf 900803494800850968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 105561438388288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 1098975076840013872) (lf 1957999) (lf 1957999)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 837753097467224088) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 105564659515438) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465229) (lf 140748226887688) (lf 5436465229) (lf 5436465229)) (node (lf 16712114405) (lf 7674638261661448142890) (lf 16712114405) (lf 16712114405))) (node (node (lf 1006739465) (lf 100063880069155) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558553) (lf 1080963973643681838) (lf 35737953558553) (lf 35737953558553)) (node (lf 193520556769360) (lf 792721504743063564) (lf 193520556769360) (lf 193520556769360)) (node (lf 141303956250817) (lf 1071986461069115452) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6789122479188201341064) (lf 1116976278524985368) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309039) (lf 100063880249398) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642343) (lf 7674638249566820237332) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)) (node (node (lf 57727112224777) (lf 1080947481775046680) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 109957605851208) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957436235982) (lf 107762877497404) (lf 131957436235982) (lf 131957436235982)) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 6442778659) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550856883) (lf 1080963977670688822) (lf 12550856883) (lf 12550856883)) (node (lf 16107839694) (lf 9002758780282980319240) (lf 16107839694) (lf 16107839694)) (node (lf 66528306077753) (lf 1153022671488221232) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422740499) (lf 107215269396544) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184567) (lf 1080969471201902638) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 1153025967607234572) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 1153049061915164752) (lf 3416479) (lf 3416479))) (node (node (lf 157234323734542) (lf 83567984361496) (lf 157234323734542) (lf 157234323734542)) (node (lf 11806208975238779568176) (lf 864793391358541882) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1117024664621465828) (lf 765703206855852070) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277113)) (node (node (lf 129205167022219) (lf 105557411610664) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668906181) (lf 8322187340) (lf 128107668906181) (lf 128107668906181)) (node (lf 13577312604388730732592) (lf 1062963872007028816) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3260777))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 97318390292645) (lf 6442827816) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 131949717749836) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419363561) (lf 1071984265401319528) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 900803497552822404) (lf 11543101475) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273685835922) (lf 102266124730426) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 792708305234821128) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543862660726840) (lf 8707718983484380266544) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 46730922074131) (lf 107215269625920) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184537) (lf 109956800512046) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925315) (lf 738678309348737038) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1153055658985029712) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 1116976278525034520) (lf 303139) (lf 303139)) (node (lf 106115691389089) (lf 9150485882748046737466) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925227) (lf 855775199403425830) (lf 1925227) (lf 1925227)) (lf 3195197))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 34637904994347) (lf 102261024309288) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162573) (lf 936823494854443016) (lf 59928820162573) (lf 59928820162573)) (node (lf 9445818464107210014928) (lf 7674638258362913259556) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 93468018966667) (lf 107214597963822) (lf 93468018966667) (lf 93468018966667)) (node (lf 1499191) (lf 109962706190408) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 9002839845076273135624) (lf 1777815) (lf 1777815)) (node (lf 9445854497302812360920) (lf 1153052358302613552) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3691192343) (lf 1080977173353726030) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 8322285614) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906709733) (lf 7010510423617259749390) (lf 15906709733) (lf 15906709733)) (lf 3490073)) (node (node (lf 30239724216359) (lf 8855274908481676066840) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 102262903668794) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 1098971778305130538) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 136347495530536) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 792721504474628104) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867123) (lf 8781442903887011250214) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 13087244334) (lf 3154239499) (lf 3154239499)) (node (lf 135802505322675) (lf 11543740512) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885001) (lf 1153035862943596552) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019261) (lf 1062953972912341052) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330573028832560971784) (lf 13087244384) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592315) (lf 864791192335286326) (lf 4362592315) (lf 4362592315)) (node (lf 6912794663) (lf 1153049057485979662) (lf 6912794663) (lf 6912794663)) (lf 3227943)) (node (node (lf 31339370061863) (lf 1116976278525280280) (lf 31339370061863) (lf 31339370061863)) (node (lf 125357547602052) (lf 1080969471202066496) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960527) (lf 1044932980823097394) (lf 7449960527) (lf 7449960527)) (lf 3490133))) (node (node (node (lf 13355835527) (lf 1080953530968047640) (lf 13355835527) (lf 13355835527)) (node (lf 12886352044) (lf 11543511086) (lf 12886352044) (lf 12886352044)) (node (lf 62127843418185) (lf 7674584199774221926408) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 1062942977796046890) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219407) (lf 900822184887869498) (lf 5436219407) (lf 5436219407)) (node (lf 35737953443865) (lf 102259682132014) (lf 35737953443865) (lf 35737953443865)) (node (lf 876645) (lf 936836692819181580) (lf 876645) (lf 876645)) (node (lf 141303889133760) (lf 7674728344649111994430) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 7969822190145161560200) (lf 864785696656195608) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105565935583414) (lf 1116992771199860790) (lf 105565935583414) (lf 105565935583414)) (node (lf 66527500509225) (lf 801730904363253796) (lf 66527500509225) (lf 66527500509225)) (lf 3227955)) (node (node (lf 89464347790445215167578120) (lf 105564659515432) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135164195684672269221896) (lf 109959484964936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856946225) (lf 17181179964) (lf 62129856946225) (lf 62129856946225)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 837769590141796392) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 113258019946574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419363505) (lf 1099008062188847212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1138699) (lf 102266124656698) (lf 1138699) (lf 1138699)) (node (lf 12013838485) (lf 1080966176693944378) (lf 12013838485) (lf 12013838485)) (node (lf 729171) (lf 8707655911099364409352) (lf 729171) (lf 729171)) (node (lf 141303956300009) (lf 8707746005082144538672) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10182981044251920580612) (lf 109964249792584) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399019) (lf 5637767214) (lf 34638710399019) (lf 34638710399019)) (node (lf 8929278100447367282850) (lf 828750301896310798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 1153055660595642472) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 819738700165857304) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 102261024456762) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449960491) (lf 1062940782262845478) (lf 7449960491) (lf 7449960491)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 26941189316623) (lf 900825483422728232) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386380) (lf 6789032397843495747592) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464106941382832) (lf 8560118002699601379364) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1207006482449645572) (lf 107215269134382) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339772698647) (lf 11543412812) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254427353238) (lf 1062924286098374664) (lf 135254427353238) (lf 135254427353238)) (node (lf 9445854497302006923448) (lf 140749434224690) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10268893331) (lf 131954482479188) (lf 10268893331) (lf 10268893331)) (node (lf 12752216234) (lf 7084387493895012302902) (lf 12752216234) (lf 12752216234)) (node (lf 16443613413) (lf 8707655914397899292686) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 88859811120682653817520134) (lf 864774696439644184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 900825483691229248) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057873069) (lf 96767761154096) (lf 132507057873069) (lf 132507057873069)) (lf 3457353))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 131948912312360) (lf 1450033) (lf 1450033)) (node (lf 130855844044942) (lf 855771899257929736) (lf 130855844044942) (lf 130855844044942)) (node (lf 66528306045013) (lf 1153022670817132582) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301985295) (lf 107214598209590) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 837769590141796398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1153051256106614792) (lf 680011) (lf 680011)) (node (lf 1711436586065690684) (lf 1044949469739221052) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 101715094462601) (lf 94568200863768) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 9150485880549023481910) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 792721505279934484) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 57728185999399) (lf 1080947480969510936) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 1116998268757999680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 855785095008075832) (lf 7449731119) (lf 7449731119)) (lf 3539287))) (node (node (node (lf 1677795335) (lf 100059182333987) (lf 1677795335) (lf 1677795335)) (node (lf 16107700401) (lf 837769597792239670) (lf 16107700401) (lf 16107700401)) (node (lf 7583965261) (lf 1153011673687425032) (lf 7583965261) (lf 7583965261)) (node (lf 974903) (lf 1153049059365027882) (lf 974903) (lf 974903))) (node (node (lf 5436219401) (lf 900827140743299136) (lf 5436219401) (lf 5436219401)) (node (lf 11511056563710617518104) (lf 1116994970222805038) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 942183) (lf 140748226920460) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 1153051259730493502) (lf 3227907) (lf 3227907))) (node (node (lf 10805747853) (lf 1080958478770372632) (lf 10805747853) (lf 10805747853)) (node (lf 12886466742) (lf 7379562422871689527354) (lf 12886466742) (lf 12886466742)) (node (lf 108807751456828358694338600) (lf 882795697656070180) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359031)) (node (node (lf 10994736881380318601250) (lf 11543412776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114912455614661) (lf 1080973870054113352) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722695761) (lf 1071961175657136190) (lf 62129722695761) (lf 62129722695761)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 100062001020968) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 8322285652) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856689) (lf 140753864228980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5033271307) (lf 11543511075) (lf 5033271307) (lf 5033271307)) (node (lf 16443187365) (lf 105564659613760) (lf 16443187365) (lf 16443187365)) (node (lf 680007) (lf 7674647250169005228040) (lf 680007) (lf 680007)) (node (lf 141303956283577) (lf 8781587024572645507120) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268876947) (lf 13086916684) (lf 10268876947) (lf 10268876947)) (node (lf 67624059232307) (lf 113256140750894) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258181) (lf 936836692953399310) (lf 7047258181) (lf 7047258181)) (lf 3195157)) (node (node (lf 1315073083908046852) (lf 9150404799263056248856) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 141300197630113) (lf 927843784262795322) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040943787) (lf 792727003643379754) (lf 16040943787) (lf 16040943787)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 1080969471201902632) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 6789041405042750504968) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679219) (lf 140748494700580) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 113262784528430) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 11543740492) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901717) (lf 8560145008904202862600) (lf 8120901717) (lf 8120901717)) (node (lf 8389615723) (lf 1062950674377441336) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 131952334995552) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465914) (lf 837769591886659638) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16443547813) (lf 1153022669206519822) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 126456052375714) (lf 9150449835259330035736) (lf 126456052375714) (lf 126456052375714)) (node (lf 55531042021381) (lf 105559559340096) (lf 55531042021381) (lf 55531042021381)) (node (lf 1080994218402152620) (lf 1044931881311469616) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3391821))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 136347764326440) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 1062937482117349384) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936101522781798484) (lf 1153035864956862502) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13825597578) (lf 107214598307894) (lf 13825597578) (lf 13825597578)) (node (lf 9076653869361651826838) (lf 927841584031383598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 1152999579327774732) (lf 1007643) (lf 1007643)) (node (lf 210014909087806) (lf 1062977062656868412) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 119307817394313) (lf 864774695634141208) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341807) (lf 100062001201206) (lf 4228341807) (lf 4228341807)) (node (lf 15503777959) (lf 1044923084413141012) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 57727649128485) (lf 1116976278525444120) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 1116998269026631744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436268774) (lf 1062950677867495480) (lf 131957436268774) (lf 131957436268774)) (lf 3473755))) (node (node (node (lf 2751668233) (lf 109955994943523) (lf 2751668233) (lf 2751668233)) (node (lf 11289920815357227327522) (lf 927841590339813430) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7584096337) (lf 7674593206973476683784) (lf 7584096337) (lf 7584096337)) (node (lf 16577880247) (lf 7674674293757002055728) (lf 16577880247) (lf 16577880247))) (node (node (lf 1225023082331226120) (lf 927848738507571264) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953526455) (lf 927847081589604398) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 1153018271025725452) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 1153055658179723332) (lf 3293443) (lf 3293443))) (node (node (lf 10738630796) (lf 837753097467314200) (lf 10738630796) (lf 10738630796)) (node (lf 35738356260913) (lf 864793389479493690) (lf 35738356260913) (lf 35738356260913)) (node (lf 132506789388489) (lf 1071946882005975076) (lf 132506789388489) (lf 132506789388489)) (lf 3178809)) (node (node (lf 102815948431499) (lf 11543740456) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013061) (lf 6443139148) (lf 119311039013061) (lf 119311039013061)) (node (lf 111225344864161882050265136) (lf 1098986071956291652) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907596) (lf 864793387331960872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928551710789) (lf 131949717749856) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419314385) (lf 8560036937906308562980) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5033517067) (lf 136350985551907) (lf 5033517067) (lf 5033517067)) (node (lf 134152768077988) (lf 1080969475228827712) (lf 134152768077988) (lf 134152768077988)) (node (lf 974871) (lf 7674674271766769500168) (lf 974871) (lf 974871)) (node (lf 141303956185305) (lf 8781695110963702595632) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268876933) (lf 136352529055820) (lf 10268876933) (lf 10268876933)) (node (lf 34638576050203) (lf 131948912214062) (lf 34638576050203) (lf 34638576050203)) (node (lf 7315693605) (lf 1098966279539032078) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 11611185285) (lf 837753098675372056) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231053472) (lf 1116994970223018042) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 68727060930661) (lf 855777398426681386) (lf 68727060930661) (lf 68727060930661)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743823) (lf 109957605818408) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322785372643846045710) (lf 7674512142180183867400) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16443662515) (lf 1153055656032239652) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 131954482479150) (lf 3154239495) (lf 3154239495)) (node (lf 101717107859607) (lf 136350985551956) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288921) (lf 8560226073697495678984) (lf 6510288921) (lf 6510288921)) (node (lf 1007675) (lf 1153049060304551992) (lf 1007675) (lf 1007675))) (node (node (lf 10330428896601853558792) (lf 136352529055840) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 864791189114060854) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 8781505941087655018510) (lf 7047274567) (lf 7047274567)) (lf 3309861)) (node (node (lf 26940786663461) (lf 900803496679899160) (lf 26940786663461) (lf 26940786663461)) (node (lf 125357748953282) (lf 927847082797678656) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584211051) (lf 140749300826160) (lf 7584211051) (lf 7584211051)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 837753098071392280) (lf 10134560903) (lf 10134560903)) (node (lf 7583703081) (lf 109962706092078) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 6125057697579801018376) (lf 5436465225) (lf 5436465225)) (node (lf 136355885498596) (lf 1153018273038991402) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3288457229) (lf 100063880175670) (lf 3288457229) (lf 3288457229)) (node (lf 66524816023607) (lf 1116992771199516718) (lf 66524816023607) (lf 66524816023607)) (node (lf 23623114840) (lf 801728703997820940) (lf 23623114840) (lf 23623114840)) (node (lf 17249009904) (lf 1099008059235991612) (lf 17249009904) (lf 17249009904))) (node (node (lf 7969714099905612644488) (lf 83571205537816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309039) (lf 927841585239539766) (lf 4228309039) (lf 4228309039)) (node (lf 66527500754985) (lf 1062930883168141332) (lf 66527500754985) (lf 66527500754985)) (lf 3178801)) (node (node (lf 31339370061833) (lf 1116976278794076184) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 1080973869248512072) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877774) (lf 114359947362364) (lf 131407344877774) (lf 131407344877774)) (lf 3408225))) (node (node (node (lf 79791760605869319544422404) (lf 6442999848) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282388627) (lf 1116992774689718326) (lf 12282388627) (lf 12282388627)) (node (lf 131955422773448) (lf 1153012773199069192) (lf 131955422773448) (lf 131955422773448)) (node (lf 66528305946681) (lf 855780690384879664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 1080971125838446656) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 1116998268757737518) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 1153049057351761932) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8781713142954398154832) (lf 3547567) (lf 3547567))) (node (node (lf 157234323701774) (lf 927825091356901400) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 900822185156345914) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080992019110461640) (lf 792724804620124198) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359035)) (node (node (lf 837764100167843978) (lf 109955994992680) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502109321) (lf 131948912312396) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107241) (lf 1071971071261786192) (lf 132507192107241) (lf 132507192107241)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3260781) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 131948911902760) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 136347764326476) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192074449) (lf 1099005863165591656) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 109960357789828) (lf 100067101294627) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416606373) (lf 927843789363068986) (lf 12416606373) (lf 12416606373)) (node (lf 12544308436063486623812) (lf 7231916385199915925512) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496542763149099064) (lf 1153025970023153712) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 46730922074117) (lf 109956263641123) (lf 46730922074117) (lf 46730922074117)) (node (lf 1116998273120780440) (lf 109957605818414) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925283) (lf 765699907113009166) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 8781713156148537688168) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 83571205586968) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 900822188377571386) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 882796797167697958) (lf 7449976939) (lf 7449976939)) (lf 3244349))) (node (node (node (lf 1409359877) (lf 3195253) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349391) (lf 1080966172666970152) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 114359947386960) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445818464107210014896) (lf 8560081973902582349860) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1155085) (lf 102258474074147) (lf 1155085) (lf 1155085)) (node (lf 34638441930803) (lf 109962706288712) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 1153022668803866632) (lf 2023623) (lf 2023623)) (node (lf 9445854497302812360888) (lf 1153055656837546032) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 188435) (lf 1117005970372755534) (lf 188435) (lf 188435)) (node (lf 105015911276715) (lf 1117024657037197358) (lf 105015911276715) (lf 105015911276715)) (node (lf 16443580645) (lf 6789194530728616263694) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 88858040197222780681601030) (lf 9150422813661565763608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 9150666026733141884986) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144652) (lf 140748898172970) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375433))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 91276186993368266130636814) (lf 113256140750888) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405666967695) (lf 801728703729385480) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159701) (lf 1153018272770555942) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723147) (lf 878307492667850806) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 1117024660526923888) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 8707908112678497615880) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 140750239547452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84122774184073) (lf 1117024662070427760) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 900819986669961270) (lf 4362592311) (lf 4362592311)) (node (lf 16040927463) (lf 1153051256509267982) (lf 16040927463) (lf 16040927463)) (lf 3309863)) (node (node (lf 26940786663433) (lf 83571205832728) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 1116998268757901376) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 1062947379332612146) (lf 7449960495) (lf 7449960495)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 1116999920173121560) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685164) (lf 131952938975278) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436448841) (lf 8560027915313891016712) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 140748897353770) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288440841) (lf 102261024309283) (lf 3288440841) (lf 3288440841)) (node (lf 66524816023593) (lf 102260219002926) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 1044923083876270092) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 8560172060188781084734) (lf 3162371) (lf 3162371))) (node (node (lf 221203) (lf 900814493675225112) (lf 221203) (lf 221203)) (node (lf 105565935583414) (lf 100063880413238) (lf 105565935583414) (lf 105565935583414)) (node (lf 108807751488355205487820872) (lf 828752502127525924) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277107)) (node (node (lf 1400875) (lf 109962706092072) (lf 1400875) (lf 1400875)) (node (lf 99135754491495030974873608) (lf 1080973869248675912) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 62129856913489) (lf 936853186835775550) (lf 62129856913489) (lf 62129856913489)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 864791188308672552) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 1117005965608026190) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507191877809) (lf 140753327358060) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1006739467) (lf 105564659515427) (lf 1006739467) (lf 1006739467)) (node (lf 16443138213) (lf 1116994973712973882) (lf 16443138213) (lf 16443138213)) (node (lf 729159) (lf 9002803816279254106120) (lf 729159) (lf 729159)) (node (lf 141303956299961) (lf 1153029268558086192) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1243039678052057092) (lf 1117002671837872200) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399003) (lf 6443073582) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876069) (lf 87970460172302) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 1153052362329145452) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 819738700702728216) (lf 1368227) (lf 1368227)) (node (lf 106115288670369) (lf 1116994970222952506) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181262891) (lf 1071947981517602854) (lf 7181262891) (lf 7181262891)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 105558217064488) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124496039062568972) (lf 7674476113383164837896) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9445818463007429755056) (lf 1153022670682914852) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11610988683) (lf 109955994992675) (lf 11610988683) (lf 11610988683)) (node (lf 34638307680295) (lf 11543511116) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 140746615652360) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 8707718984583891894322) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10268893319) (lf 136352529055828) (lf 10268893319) (lf 10268893319)) (node (lf 12550815914) (lf 7379535399074901999670) (lf 12550815914) (lf 12550815914)) (node (lf 15906676933) (lf 9002803819577788989454) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 88859811120685952352403462) (lf 864774696976515096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734143692805) (lf 900825485033406528) (lf 46734143692805) (lf 46734143692805)) (node (lf 132507057823917) (lf 855780696961564720) (lf 132507057823917) (lf 132507057823917)) (lf 3244363))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622121) (lf 136347495694376) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416623758) (lf 882793497022201864) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727329300565) (lf 1044926379994873894) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9597698182) (lf 100062001020963) (lf 9597698182) (lf 9597698182)) (node (lf 9076653869361651925158) (lf 864791188308672558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 1153052355618258952) (lf 679963) (lf 679963)) (node (lf 1711436585663037500) (lf 1062963868517138492) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 101715094446217) (lf 83565971046424) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 900819989354315830) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 87970862825492) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 57727112241161) (lf 1116976278525345816) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 105561438552128) (lf 13893181639) (lf 13893181639)) (node (lf 110620845065368920025317422) (lf 882806692772347960) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359067))) (node (node (node (lf 2751537159) (lf 100060054863912) (lf 2751537159) (lf 2751537159)) (node (lf 131954281685164) (lf 864791195556511798) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192777) (lf 6494001586253917896712) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130803) (lf 1153055656434892842) (lf 16712130803) (lf 16712130803))) (node (node (lf 1225005487863463944) (lf 105558217064483) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 11511308769138242404392) (lf 102262903357486) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942187) (lf 1153011673955860492) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 1153055657777070142) (lf 3252619) (lf 3252619))) (node (node (lf 1319061) (lf 1116987275789402136) (lf 1319061) (lf 1319061)) (node (lf 12819316918) (lf 864793388137316410) (lf 12819316918) (lf 12819316918)) (node (lf 136905372803303) (lf 936838893184614436) (lf 136905372803303) (lf 136905372803303)) (lf 3424567)) (node (node (lf 10994736874783047434250) (lf 11543511080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595147973) (lf 1117002667073142856) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722695729) (lf 1098982773421408318) (lf 62129722695729) (lf 62129722695729)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 1080963973643681832) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 131949717749844) (lf 7181279307) (lf 7181279307)) (node (lf 141303419347153) (lf 6494001601647080685604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2885804043) (lf 11544060000) (lf 2885804043) (lf 2885804043)) (node (lf 16443187349) (lf 927847087897952320) (lf 16443187349) (lf 16443187349)) (node (lf 974931) (lf 828737102253850632) (lf 974931) (lf 974931)) (node (lf 136905641238745) (lf 9002947953457562779696) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220755) (lf 10939531340) (lf 1220755) (lf 1220755)) (node (lf 33539064422427) (lf 1117005965339246638) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258149) (lf 1044923084010487822) (lf 7047258149) (lf 7047258149)) (lf 3227925)) (node (node (lf 1315106069458231330) (lf 819738703387082776) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 869299194036617376) (lf 8855364999165921312826) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130857723322538) (lf 801734202898137130) (lf 130857723322538) (lf 130857723322538)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743847) (lf 1116998268757737512) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556295) (lf 7674485120582419595272) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 1153035864822644772) (lf 8255332403) (lf 8255332403))) (node (node (lf 122891) (lf 6442827811) (lf 122891) (lf 122891)) (node (lf 101717107957927) (lf 113261241172046) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 1153025967338799112) (lf 5973385241) (lf 5973385241)) (node (lf 8389615675) (lf 140749836877880) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 131948912312387) (lf 1253401) (lf 1253401)) (node (lf 1423205656265465914) (lf 837769592691966006) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15369543845) (lf 1062927584633257998) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 126455045701766) (lf 864774699660869656) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681079912863791333380) (lf 1080969471202000960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957302050988) (lf 1062946279820984368) (lf 131957302050988) (lf 131957302050988)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 7583703087) (lf 100067101294638) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 1071944681372106760) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724936103172250566740) (lf 1153049059096592422) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13825597574) (lf 1080963977066709046) (lf 13825597574) (lf 13825597574)) (node (lf 1515577) (lf 100061195714606) (lf 1515577) (lf 1515577)) (node (lf 1558312546783019034) (lf 738678309214519308) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 210014640652350) (lf 1071984262045827132) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119309428072601) (lf 83569326489624) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341807) (lf 1080963973643862070) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266164902) (lf 1098966279941685268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326251)) (node (node (lf 31338833158153) (lf 83571205996568) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 927851479636213832) (lf 1646665) (lf 1646665)) (node (lf 1080995317913796814) (lf 140749837697080) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3539291))) (node (node (node (lf 4899151881) (lf 113262784528424) (lf 4899151881) (lf 4899151881)) (node (lf 11289920813158002606098) (lf 100067101540406) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595529) (lf 8560036922513145774088) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577781943) (lf 8560118009296671146032) (lf 16577781943) (lf 16577781943))) (node (node (lf 1225023082331209736) (lf 107215269298240) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12416639129) (lf 105558753935406) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 1062926485121630220) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 8707908152260916215888) (lf 3318163) (lf 3318163))) (node (node (lf 157231907782670) (lf 864774695634190360) (lf 157231907782670) (lf 157231907782670)) (node (lf 35738356228145) (lf 8855301948771138011194) (lf 35738356228145) (lf 35738356228145)) (node (lf 136904835899593) (lf 1098968479770247204) (lf 136904835899593) (lf 136904835899593)) (lf 3211577)) (node (node (lf 129205167038635) (lf 100059182383144) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 131948912214092) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577312605488510795824) (lf 140750643003460) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3211625)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 900822184887795752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 136347764326496) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 8707610890496253411364) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9597722763) (lf 136350985551939) (lf 9597722763) (lf 9597722763)) (node (lf 134152768077972) (lf 1116998272247857216) (lf 134152768077972) (lf 134152768077972)) (node (lf 12618104419557378146326) (lf 8560117987306438590472) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303956185273) (lf 1153049059767681072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220741) (lf 13087244364) (lf 1220741) (lf 1220741)) (node (lf 67624193450027) (lf 136347495596078) (lf 67624193450027) (lf 67624193450027)) (node (lf 7852564549) (lf 140748226936846) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 15369347237) (lf 7600896311467144855576) (lf 15369347237) (lf 15369347237)) (node (lf 1153027619828400288) (lf 102262903570490) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 68727060930637) (lf 936842191719497770) (lf 68727060930637) (lf 68727060930637)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585067) (lf 109959484866600) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322920481182758551566) (lf 738678308946083848) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880243) (lf 6494019617145101828134) (lf 16577880243) (lf 16577880243))) (node (node (lf 385039) (lf 136347495284771) (lf 385039) (lf 385039)) (node (lf 135802102669479) (lf 11543740500) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 8707800026287440527368) (lf 8120901705) (lf 8120901705)) (node (lf 8255332411) (lf 1153051259327840312) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330573011789929414664) (lf 8322285603) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244535) (lf 864791190456238134) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274535) (lf 1153025967741452302) (lf 7047274535) (lf 7047274535)) (lf 3326245)) (node (node (lf 31338833174565) (lf 83568521478168) (lf 31338833174565) (lf 31338833174565)) (node (lf 109964384813188) (lf 9150512907644345892928) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211023) (lf 97867272781874) (lf 7584211023) (lf 7584211023)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 107212584878104) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 11543347246) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 6493992579054663139336) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 8707664936990316838954) (lf 2023543) (lf 2023543))) (node (node (lf 5435940877) (lf 107214598537270) (lf 5435940877) (lf 5435940877)) (node (lf 31339772715033) (lf 100063880069166) (lf 31339772715033) (lf 31339772715033)) (node (lf 23623114832) (lf 828750301762093068) (lf 23623114832) (lf 23623114832)) (node (lf 17249009856) (lf 140753326932028) (lf 17249009856) (lf 17249009856))) (node (node (lf 7969822190145161576596) (lf 94568200912920) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516151) (lf 100062001266742) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 1153055654958497812) (lf 66528037642313) (lf 66528037642313)) (lf 3211569)) (node (node (lf 57728186064937) (lf 11543101480) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259970569) (lf 927851480844189768) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 127554087092284) (lf 1974385) (lf 1974385)) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 136352529055784) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308953267) (lf 100067101868086) (lf 16308953267) (lf 16308953267)) (node (lf 16107839688) (lf 6789167505832317108232) (lf 16107839688) (lf 16107839688)) (node (lf 13872496543863466164312) (lf 936845484885508144) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 1116999922857476160) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 105561438289966) (lf 12953526425) (lf 12953526425)) (node (lf 1990887) (lf 1153051256375050252) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 9003074071839315427408) (lf 3293449) (lf 3293449))) (node (node (lf 1288063580033433614) (lf 83568521232408) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1441187619047702576) (lf 900822185693216826) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117020816129425608) (lf 801732003874881574) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391803)) (node (node (lf 1053944578930204834) (lf 5100650536) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 136347495694412) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363565) (lf 1098992669026058320) (lf 141303419363565) (lf 141303419363565)) (lf 3342697))))) (node (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 136347495284776) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 1080977167783559246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192074417) (lf 140753058922600) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 109961364447366) (lf 100067101401142) (lf 109961364447366) (lf 109961364447366)) (node (lf 12416606357) (lf 102266124795962) (lf 12416606357) (lf 12416606357)) (node (lf 12544182333624451366932) (lf 7674638242969750470664) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905775554793) (lf 7674728336952530599984) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243006692703223812) (lf 109956800512035) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 1117002666804314158) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 792721504877281294) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 1153051262549065832) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 6863008534118911098904) (lf 352291) (lf 352291)) (node (lf 106115691323553) (lf 927843783054819386) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742795) (lf 936839992696242214) (lf 7315742795) (lf 7315742795)) (lf 3277117))) (node (node (node (lf 2483101701) (lf 3228021) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060971) (lf 1116994970222805032) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124497688531386436) (lf 936845485086998576) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8892402629997261095088) (lf 1153018272636338212) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5167489035) (lf 102259078152238) (lf 5167489035) (lf 5167489035)) (node (lf 31339772796967) (lf 109962706518088) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 936823494652952584) (lf 1630359) (lf 1630359)) (node (lf 9445854497302812229816) (lf 1153022671622438962) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 188423) (lf 113262784905294) (lf 188423) (lf 188423)) (node (lf 104466155454634) (lf 131949717749806) (lf 104466155454634) (lf 104466155454634)) (node (lf 15638241477) (lf 7231916388498450808846) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 88859811120685952419553314) (lf 837753101896597528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 1080966173472718906) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590604) (lf 801737501433020464) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408201))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 6443139112) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855844044998) (lf 828750301493657608) (lf 130855844044998) (lf 130855844044998)) (node (lf 68727329415253) (lf 828753594928267302) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154239495) (lf 107214598144054) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418983) (lf 131952939073648) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711884953) (lf 9003056017858387312648) (lf 16711884953) (lf 16711884953)) (node (lf 1711436586065756268) (lf 1062957271447273532) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88520954929289) (lf 131954482577520) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592311) (lf 900819987475267638) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 1153055654555844622) (lf 16577798375) (lf 16577798375)) (lf 3326247)) (node (node (lf 57727649128487) (lf 927825092565123096) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 105561438453824) (lf 5302198343) (lf 5302198343)) (node (lf 7449927759) (lf 140749435043890) (lf 7449927759) (lf 7449927759)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 107212585271320) (lf 13356032135) (lf 13356032135)) (node (lf 16107577516) (lf 136350985551918) (lf 16107577516) (lf 16107577516)) (node (lf 62128917192781) (lf 8707601867903835865096) (lf 62128917192781) (lf 62128917192781)) (node (lf 974963) (lf 8707718980185845383210) (lf 974963) (lf 974963))) (node (node (lf 5435924489) (lf 107214866743354) (lf 5435924489) (lf 5435924489)) (node (lf 66524816023577) (lf 102261024309294) (lf 66524816023577) (lf 66524816023577)) (node (lf 827427) (lf 1062937482385784844) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 8560226103384309628990) (lf 3187075) (lf 3187075))) (node (node (lf 221195) (lf 94568201224216) (lf 221195) (lf 221195)) (node (lf 105565935583414) (lf 9150666024534118629430) (lf 105565935583414) (lf 105565935583414)) (node (lf 108807751488355205487820840) (lf 90170691387428) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309875)) (node (node (lf 32438747488267) (lf 11543347240) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135754527527676485877768) (lf 1117002666804510792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856913457) (lf 1044939577892864062) (lf 62129856913457) (lf 62129856913457)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 100060658843688) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 131948912312404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 141303419347177) (lf 1099009161700474990) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1812045835) (lf 105564659540032) (lf 1812045835) (lf 1812045835)) (node (lf 16443138197) (lf 102266125123642) (lf 16443138197) (lf 16443138197)) (node (lf 974937) (lf 1153018270757289992) (lf 974937) (lf 974937)) (node (lf 136905775456441) (lf 8560226095687728234544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243039678253408260) (lf 109964250021960) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 33539064487979) (lf 136347495530542) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 855771899660582926) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 1153055660864077932) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 819738701508034584) (lf 1400995) (lf 1400995)) (node (lf 141300197695665) (lf 102262903504954) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 1098969579281874982) (lf 16040960235) (lf 16040960235)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 34637904994319) (lf 105558753935400) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124497688531337228) (lf 1152998479547695112) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1990771) (lf 1044925280483246116) (lf 1990771) (lf 1990771))) (node (node (lf 11610988677) (lf 109964249595950) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855638) (lf 131952938975308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 7231979435594699227144) (lf 6510288981) (lf 6510288981)) (node (lf 1024123) (lf 1153025970157371442) (lf 1024123) (lf 1024123))) (node (node (lf 12282175639) (lf 13087244372) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 837769591349788726) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676901) (lf 1153018271159943182) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 127005875298439) (lf 864774697781821464) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 927847081589702720) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957302051044) (lf 882802294725836848) (lf 131957302051044) (lf 131957302051044)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 3288719401) (lf 8322285608) (lf 3288719401) (lf 3288719401)) (node (lf 130855776862350) (lf 936836692550746120) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724936103172250681444) (lf 1062940778772791334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 113259295359110) (lf 100066497658934) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925142) (lf 900819985864507438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 1153055654153191432) (lf 1007691) (lf 1007691)) (node (lf 210014909153390) (lf 1071971067906097212) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 119307280490633) (lf 819738698689347608) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341815) (lf 927841584031563830) (lf 4228341815) (lf 4228341815)) (node (lf 16040911015) (lf 855771900063236116) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 31339370061861) (lf 83571205898264) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 9150666030031676768320) (lf 15503794375) (lf 15503794375)) (node (lf 132507192090831) (lf 936849888300892216) (lf 132507192090831) (lf 132507192090831)) (lf 3391835))) (node (node (node (lf 22541666164743) (lf 107214597963816) (lf 22541666164743) (lf 22541666164743)) (node (lf 1466419) (lf 900819992575541302) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 6789149491433807593480) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 7674647272159237783600) (lf 16712130791) (lf 16712130791))) (node (node (lf 1225023080049508360) (lf 107215269232704) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11511308765289750265880) (lf 900825483422728238) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 106994141370981130044981282) (lf 1153012773467504652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675))) (node (node (lf 1319053) (lf 94568201551896) (lf 1319053) (lf 1319053)) (node (lf 1581121) (lf 7600923351756606799930) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 1044925284241702948) (lf 136904835915977) (lf 136904835915977)) (lf 3506487)) (node (node (lf 10994736881380117200906) (lf 131952938975272) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614601) (lf 113256140750924) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722499121) (lf 140750240350270) (lf 62129722499121) (lf 62129722499121)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 1116992771199516712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167996939) (lf 136347764326484) (lf 5167996939) (lf 5167996939)) (node (lf 141303419347121) (lf 6789149506826970382372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5033287691) (lf 11543511107) (lf 5033287691) (lf 5033287691)) (node (lf 16443023509) (lf 105564659679296) (lf 16443023509) (lf 16443023509)) (node (lf 974919) (lf 7010591485112017682440) (lf 974919) (lf 974919)) (node (lf 136905641238713) (lf 1153035865627951152) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268876933) (lf 13087014988) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232299) (lf 113258019799086) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852630117) (lf 1062937482520002574) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 10773348921001831055364) (lf 7084387477402337886232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1153027620231119024) (lf 102261024522298) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941613) (lf 828755800662409258) (lf 1941613) (lf 1941613)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 105561438289960) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 1152999579059339272) (lf 61028197523471) (lf 61028197523471)) (node (lf 111830139851395719213236274) (lf 8707908128071660404772) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3154239499) (lf 6442999854) (lf 3154239499) (lf 3154239499)) (node (lf 105015777091751) (lf 11543511124) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 7674728314962298044424) (lf 6510288969) (lf 6510288969)) (node (lf 1007731) (lf 1153025970560024632) (lf 1007731) (lf 1007731))) (node (node (lf 31337759301653) (lf 131954482479200) (lf 31337759301653) (lf 31337759301653)) (node (lf 173731159187514) (lf 9150422830154240180278) (lf 173731159187514) (lf 173731159187514)) (node (lf 1892455) (lf 140747018305550) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 1035927981061849222) (lf 900803493995544600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 1116998268757835840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957302001836) (lf 1071953479075741744) (lf 131957302001836) (lf 131957302001836)) (lf 3408207))) (node (node (node (lf 4765048839) (lf 94568939978776) (lf 4765048839) (lf 4765048839)) (node (lf 4362477609) (lf 102266124582958) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434573) (lf 1098966279136378888) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114419) (lf 1153052357631524902) (lf 16712114419) (lf 16712114419))) (node (node (lf 113259295359110) (lf 1080971125167358006) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953558569) (lf 100062001020974) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556769360) (lf 747685508469276684) (lf 193520556769360) (lf 193520556769360)) (node (lf 1720442135784570942) (lf 140753058463804) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 119309428007049) (lf 1080947480969150488) (lf 119309428007049) (lf 119309428007049)) (node (lf 516155) (lf 1116992771199696950) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 140748226986004) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 57728185999397) (lf 9150666008041444212760) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 109956800544840) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436268750) (lf 104464342564924) (lf 131957436268750) (lf 131957436268750)) (lf 3318163))) (node (node (node (lf 4899282953) (lf 5637472291) (lf 4899282953) (lf 4899282953)) (node (lf 11289920815357025861650) (lf 100067101638710) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14027440328) (lf 8707610875103090622472) (lf 14027440328) (lf 14027440328)) (node (lf 2039929) (lf 9002839867066505691184) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 105564055797824) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 105559559241774) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 140746884087820) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8781695128555888640080) (lf 3350935) (lf 3350935))) (node (node (lf 157234323734550) (lf 900803493190025240) (lf 157234323734550) (lf 157234323734550)) (node (lf 35738222010417) (lf 9150449853951027707962) (lf 35738222010417) (lf 35738222010417)) (node (lf 136905372803273) (lf 140748495519780) (lf 136905372803273) (lf 136905372803273)) (lf 3227961)) (node (node (lf 129204227498123) (lf 102258474074152) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 136347495596108) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577312605488242360368) (lf 1044949473497514064) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3228009)))) (node (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 102259682132008) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162629) (lf 1117024657305698416) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789224625) (lf 1153012775078117412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476770955) (lf 100059182383139) (lf 11476770955) (lf 11476770955)) (node (lf 134152365310100) (lf 105564660006976) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777863) (lf 8707691939896383438856) (lf 1777863) (lf 1777863)) (node (lf 141303956054201) (lf 8781713125362212110384) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 113262784577614) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 131948912312366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 1153011674090078222) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 1026915284114751620) (lf 837753099212242968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 1080966172667281466) (lf 565315) (lf 565315)) (node (lf 68726792429645) (lf 1044928582776586282) (lf 68726792429645) (lf 68726792429645)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 6443073576) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920481182758518798) (lf 747685508200841224) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 135256306770098) (lf 7674638259462424887334) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 647183) (lf 136352529055790) (lf 647183) (lf 647183)) (node (lf 105015642841255) (lf 131952938975328) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 8781587002582412951560) (lf 5973286937) (lf 5973286937)) (node (lf 8255266875) (lf 1153052358839484472) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330573028832560988180) (lf 10939760736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244527) (lf 8855301946572114755638) (lf 35738356244527) (lf 35738356244527)) (node (lf 7449927751) (lf 1153029266276384782) (lf 7449927751) (lf 7449927751)) (lf 3162407)) (node (node (lf 22542605918217) (lf 83569326784536) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 927847084676726848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 855781796473192498) (lf 7584210991) (lf 7584210991)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 927848735823216664) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333678120) (lf 113261241024558) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7583965263) (lf 6789140484234552836104) (lf 7583965263) (lf 7583965263)) (node (lf 8121147507) (lf 1153019372550635562) (lf 8121147507) (lf 8121147507))) (node (node (lf 3288457225) (lf 864793393975787578) (lf 3288457225) (lf 3288457225)) (node (lf 66524279136297) (lf 864793387331960878) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520556769360) (lf 87970325954572) (lf 193520556769360) (lf 193520556769360)) (node (lf 17248944320) (lf 140753461166140) (lf 17248944320) (lf 17248944320))) (node (node (lf 7969822186296669536392) (lf 819749700382408728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516143) (lf 1080963973643927606) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 747687708834709540) (lf 66528037642281) (lf 66528037642281)) (lf 3244337)) (node (node (lf 57727649128457) (lf 100067101294632) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 8855365006862502707272) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946281) (lf 129753110380604) (lf 62129856946281) (lf 62129856946281)) (lf 3473761))) (node (node (node (lf 110511187370117) (lf 8321826851) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550824083) (lf 864793394579767354) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 7674611221371986198536) (lf 696403) (lf 696403)) (node (lf 13872496543863466164280) (lf 1062946276330930224) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 97866602414227) (lf 105561438289955) (lf 97866602414227) (lf 97866602414227)) (node (lf 16711688377) (lf 109956263641134) (lf 16711688377) (lf 16711688377)) (node (lf 1892547) (lf 1153052355886694412) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 1153051260938453072) (lf 3178765) (lf 3178765))) (node (node (lf 12953329817) (lf 83569326538776) (lf 12953329817) (lf 12953329817)) (node (lf 1441187619047669808) (lf 900822186498523194) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1117024664621465800) (lf 828753601639153702) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506491)) (node (node (lf 1053936882281627786) (lf 113254932529192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 8322285644) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192107217) (lf 140751448309840) (lf 132507192107217) (lf 132507192107217)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p30107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30d2404cc7f03f2321c0c58f47044e06d42a78cbe8def1bdc404475f8ebe097a7cbc8370e7d3e5665e8c870bba17b478d8cbb19863e4e2a28f918d2215e27c6c5fd19851d7e3af81a70e871bb43a147f189de1bdc3f84f898b1207aa7bec5dd0ba53dbe2c785d29edb31fc6438f4704460afc6584f639ec607ac6168589042a32f27b1c09103d116de3a0833590721d320fccf6d031607e47ba8c7f066a32c42db819f001606c415f8c931ec60c3c6534f639eda07e47ba8c7f066a32c40c585b7033e002c0da854f197e162c0d882bf192600fc616809105463e4c7b78c3b04c61d8c376874f03dd0cd60fc8f931f120cd22dbcf6f187614cc6608f6d03f23d6c294840b1efa3d8c64d8cbb0cf214342788f7518fe3e4c65b8033073e062c0d981b50096018461a80951f2216dc65882bf192603dc31980090ca23e343724f9185463dbc61d853319823db40fc8f5b0a52102c7be8f63193632ec33c850d1f260cd465882bf1f213dd60c58f8b033e13c42798f749f273db40c58187031231fc6498f8b033e13c427981b304f207f27c5c00b001a06d427d81fe9f133db40c583070b6e31fc0fe81fb09e63e222dbc30b194d0cd67b78f6d1eb632dc7c58cc11ec6326c0c585b7007e067c294852f197632f433c8335194d3e46649863304c619447c7c7611f1b20dc41143359876120c28e8c9b06e21b1432a88270dda1e1419a45b79ede30ec7b68f5b196e3e2c66084830b6e2aaa7c5cf6f18763db47b18c9b051a324c65380f706120a941b882710ec23e1e373878106613e162c881fe83f307e4653426381ee09c20fccf6d03f23e1463f826319823e1c7b68263198214cc0c58f89801a067a3b2c6f10ec93e1e0c581fb051a0ca27c2cf6d1ec6326c0fc8cb106e231cc1318cc10a6606140c5823506163dac616803f033d3dae048833103d21c667bc878083f331cc0c28f6f18763db47b18c9b0e3232f465381f918fe3e14010803f008e30b465b80910a3210947b580ab19261bfc07b82a7061e1b9c3b082709f0b098c66085331eda3e0e0c5819e83f3098c66087190a6631cc7b6818b033e32f40c5800d007e011c0ff8c2d196e164c21281f9197d3e063b088370ee51c666618f6d0e3120961468c9284c731cc7b78c3b1eda3d8c64d818b04c60aa46588825197614a47ad819f196e00fc2418aab0c262aa27bfcf790dfd20967b68f6319360aa46588ca7104a1b1465e8cc30e330e2438c48259eda3d8c64d86790a22072c29e88250ad63dbc61d83d51efa3db455e4f7d890632dc1e0c3a5008e14d41e048259eda3d8c64d86790a223dbc61d87f50dd2209432a8483196e3dee1d280471eef14d41e147f9864a176238cc61704d1098e6398f6d1ec6326c7ad8cb70a3a3ddc65d86791936072c29e82670bba159c3fc86f10ef20bb41b782628deb1bd438c45b78a5e3db466186170b6d3dde7b78c3b1eda3d6c65b8483031614a40cf803f1eee16dc555cc2d196e32f42128aaa9ef320dc3a54f77994e30b465b8613197a1b142128ab29edf3db40c580431ede32f4297819e9edf3dbc616816b189d3dbe7b78c7f00863db47ad8f6d031632dc212819f1eda3d8c64d818b09e213cc2948cbb13ce072c6398f75836a004c0ff4f6f81223dbc6534f6d9eda32dc29a819b1ee13dce2d380ab100e1c0e3eb87029ee30e941e14f6f8b12061c148828b052e326c6498cc1061e145c362863303de1d2c3a786e70dda1e0441187630666193c16d82729edb083c616820318fe02441088cbd0b12061c6538519084a00bc7b58c93061e07bc7abcf570e953dae017839f05160a3461d8cc1090602ac1dc8f698e023d9e415879a9eaf1b9c7ab4f6383163d6c65b8f63001a00840218c3b050a0a4c6498cc1194e062407b86330906043438886e70ec209dc183830f03f631fa7b2c09101553d8e7ad8cb70316067c1488285052613cc286852f1876324c6608ca7197a03dc24181890c661b1432988230dce1d8413b8307061e07f463f4f5b8316011c29a819e955309a4448c387189d07e652e88910472090c63f8c3503f202840fd41f98b2632fc0fc8a5d1eb6033403185cb088e2aa27b0c8031ebf20ac39b4f5d80c203327adccbf0896172c5544f598a3600c40cc4f578dfe02aa3f5c6ed0fd613ba7aac59303fd16d62da84f30b6d3d4e0c38053046e06a25f8c70701ab212c39340d381a6004c06a4bdf97e23d4c5ed845917bd3d4e235845f17a9253e17282db05ce253a4c4c2df05d226225f8c47108ca116c5f84f519e1219e475f4f4f8c76149432d4f4d994a19e46674f4b814216441004f4986fe20c4419878e8f57206c3d54f4798e6321c1108c7e8b03186c2bfc58109e215fa7a2c62104d50fe60e381bb18c90fb61fc83ed09553d0e2c985d488230c9414185010401102e208849f08153d061d28f3f8a620f0a79ec4c502bd3cee26281609e731f6c79bc83f0f793cd641f87da9e67126c368444d879a11322ecc5930401175e2ec84fb0bad3cc617d8f2f898e0582796c1690d7605e4795c6d102c71cbc3f1885282b3058c25181589e5316242d14f278a72162c2e64f2589820b843404f238bca17847694f21895e136a78fc46909b93c7609481769e3732fc65e85e3190d3c662398f149e2f11a478ac4bb09ad3c4e0c3823d061607aa788c183032d) (ReplayFast.packedGroup 6 0x1bee31d8cc08b6314bc2d846e78e2a13ae4158784862b14e42f3856683f320ac401410b89d633040858c9b062a07e40218c3b09d633040238cb70906329c010800d0216326c0cd82851926062407b810d0e221b9c3b08277061e3e6463f46f18e221ba641b87608d830dcc18583308b5305042c6c6fb0e4907e666184eb1982042c64d81f9062b18cc18a41f98216326c0fc8315850a324a0fccca703f230ec0858c9b031203dc18a86e70ec209dc13a830706120a8c65884e7870a0d9218ac4eb1982329c18a8cbd0d8a145c0fc8c3b1046194c2418cb7074a3dda18ac1f91876042c64d8ca709d633040c5852f033e082c1428c7f1012324c0c3830f0c6603dc13b8f63054b1d8c415874e83f3042c1488c9a8217329c2758cc103f2321c0c58377021630b42d4852f054a138c27284e70a22147465d8cb7008e3d6c1058c7f101202440f6874b0e9e1b9c37687110ec60c5461d828b19260c3c1398cc305460a9c307858d18e50c56616852f194e33040808f6b061632c46618c4f0d82183c2d742a58b5213ac66081f9190e330c1528047008632dc61d84830eb632ec30781f9190e13ac66082a5008630ec0238cb709061d6c65d8ca7073e00840088cc30b5214bc1bb818b062a070c639858d0a9615ec2bc83d50cee0edc3cd879d0dd21bb43788c930f0a20a415f83310ca232c4317830b0a16164463f475b83ba0c560cd89ea854b329c2758cc1198616a429781f9190e0ddc0c5875f041631fc4048187062a0a2c6498633061e3d8c3a5874f0dce1bb43ad876304e60a8c15282a7189e32c4639838b1556163465d81dd13f116362a581b70af20194033869b0d1612aa18ac10b185a16a43af820b18fe02440c388090a5e329c2758cc1198607e464383771ed60c2c18a8cb10b1a07b43a586e70e221d6c62786c10b5e2aae2ee860f04be077465d46c1985a30ec01585030d821be624183c3878632da360c38b021e04d40c0458d994e13ac6608aab0d82308c2c5858d09aa1f3c37c884d0da52aae2d4852f021630b40fc8c87194e0ddc2758cc115563e6c3af820b051631fc4048c3b030e024419c87810f0a1b9c376874b104e07b42768f950ca53e6e2d481f9190e329c1bb84eb198200840238043196e30ec1cf848306721e14376879b104e0edc32a83d50cee19e465d8cc30c1e15fa555c2d509d6324c555875f00860a72555c1890b5207e46438ca706ee082c63f88091f3516a62d48047074a2aac0ce83c29f4720143788787067116a60fc8c87194e0ddc2758cc1197a1b14555819d0a2e042c6168cb7073e00bc2128fa318760a2c64986331f620ed41ea8fb30de220142d485dd0bda3c6c65d85450af53ece65b839f021630b40178cbd084a13ac660851703f2321c65383770d8a2aac0ce8fa318760a2c64986331f620ed41ea878710520ccc32783090cee19e46588c4f1976330c2be838b0a9628b40e18c729f6313ac6608ca7197a1b1428b81f9190e1e6c3ce86ed0de2200c41485a90c9e17742f68f1b0cee32ec7d7c5450af13eb63ce8fa9901e20a27d1c425005e0e7c362851709060ce41dc8f670f092aae08584eb19823d6c3af8cb7008630ec2418aaa821707e46438ca706ee13ac660803f0ebe082410a8c7f101232f40c386c5021630ec1458c931f370c3c7b187190665042e01f875f09d633040ce810b1f2b120c412cf71196d042e0fc8c87194e0ddc01f875f042a13ac6608cbd0d8a067428b820918fe16240c38809104a07740e18cbb18e63e542d187ff10061b9c376874b0e2a209c0f686550006001c174810a9f2b152c2758cc1194e32f436285170b12061c0c585dd0af219dc32a88230dce1d2c0f680951f5630d2412c4eb1982329c65e86c50a2e16240fc8c870f2e17742f68f1b197615142bc86770caa209c376878506711e5e2d1825f1f4a20023afc1f9190e329c2758cc10316067c294852f197632f40ee86c513e51ba607b863303121e5c3ce86e70de21d8438b882904ea1944170810a89d7329c412853303f23e6c10582091f2a30b4275875f03f2321c14b8293051a30ec64d8c9300560ddc0c480f706621e043c187850dce1ba437687610eba1c54131825f05ba041a3afc30709d607e429988251f36082c7ca8209190e062c7d480a10bb2080465f84fb1f5631cc0c2854105260a3464d8c9306ee070c7d1875e9f5701840da4fa9985a07e464380db18693e9641c875c89d720940fc8c87031613ac1838fa918e63e940da801300c2176461a8233197d3ea60fc8c87031608b41158fa7997e30d405085d89f4b07e4643818b09f6153c1008cbf014208cc61a4fa385460a9c6398fa1836206cc00984fb040113ae4128f9b041230b40fc853304163e54643818b052e0a4c1468c3b1936324c0158377031203dc19887810f061e1437386e90dda1d843fa871504c609dc08382a3054e139427582dd05c231cc2b38f9f83663e762a58cba9f37209429981f9190e062c0cf829705260a340068c3b1936324c1bb81891f320cc43c086e71f161d8463982a704c53e660c5830703f5209629981f9190e062c63f8187101220940cf8293051a00fc64d8c93194e30b41bb830f1ed520964048c7f030e07e46438ca7104a3d8c3a582930dce326c3c083770661209663f830f1049202663f81f9190e3d1c112880900c2)) (q (ReplayFast.packedGroup 6 0x20ac41b87370f020b140cc8333185a00d41098cb7197a0e9429386c50df6142a3a6c3c318fe08a464d889118751386029823703061d340d484e109d206547e28f768e9b060c39f8741106e20e4399874d032a138c7bb4c3b8216318c0de818319620aa46538fc9106e1ccc3b0c19509ce064c28d8cc10ec232f2448c891078631fc7c88cbf1876330a7c8c2291936042c63181bd0306162c11c85411e7e069c41b87410e6620e43a681ed00060662448c89105460daa3c3c80f0f0d0fb61f68c2d02de313a7bbc095046e07b279fc2390a823dda61dc60b071209aa0d6c2a9035920a60c882bf036506de2c1810b18c6060c0f7830b036e32c21f6c583078631fc0858c63030600b404883ed197a163c6538cbf03321ccc41b874b03de07b47898307047232c463981b7857e3e920ccc2291936042c63181830332064c28a81bd197606dc63946f98e2e203c39c43ed821602941e1859704390f0e11481910216318c0c18207040a329c65e8c2d0a3600b40cc87371056200c7e68fb118761be41f682830032003c00e82a1040217642798583197e0f0c2d285df0cb6330c3488cba878710941e146f98216318c0c1851b005a066439c880f1052064427a85010a0e18bc31d82011982003436286f90ca50fb61028c2d0216318c0c18207197a146c016822903321cdc415870107da003400d808b01560a842128f3f196d0fb61518205185a329c1148c9b0216318c0c18207197a146c01681990e6620dc39f873510721dd40c882010bb213cc27d85030b0632fc1f686c51982330c7db8cb106e23f3c0eb8cbb0c3a3e427e7c22919360bb433b865a9f6f0a8c0858c630452326c0c182bf18e606f42a081a70356090c02580cd18690fb60858c630306146c01682291936329c0cc873710561e1440183390b4e3ed41b88425197632c465b82c105860fb41dd4fb18452326c0858c630306081c65e851b040a30b40168ca703321ccc41b873f1f9a1ce440788290e6e20ac401819101f60a3c66086c51f9e3f4c658841118e606f47d882a304fa3edc10085d90a0632fc00f8541009606aa7dbc2291936042c63181bd0306081c65e851b040a30b401681990e6e20ac4018733106e1cfc0c8801b03ee3edc29b84e90a7a142c2d38cbb084a149c65b4fb181f60644141862f0c9e19dc6618fb107121b8a208c191057e0a0c20884fd002606e27e9c6c50216318c0c1851b005a08a464d81990e6e20ac3c2837106713f460c181bd0482069a7e7c10b18c6146c0068045196e10942d3858304013f360858c630306146c01682291936066439b882b0f0a0c1c1928cb106e20cc27e5c0a103fd3f2639f874b03593f1e1cf842507713f167bc87329f87002c066479f8fae1e7a7e0c5af09e2174a7dfcf970e653ef60c181989f771cdc4158785066d3ee604f81fa835b08d418581eb03d213a400281ac9f6f06440858c630306080400c80a1050630d4151805303553ed62ef8fb49f63042c631851f1f6108a611482871876329c1448cc10216318c0c1851f0062066439b882b1006330c7db8fb18bba182c30b8fb09f6f08a4661838f04d53ece1e8801e9f6332fc65e86c51f69324e1cf8483076d08a6643810b18c608a40dd8c73056a06440e98f9e904b13142be4229990e08a47d982b5032206c4183810b18c6018461a8ca7104a1ccc39b883710561d2c3c28fb118fe089404a8c929f6708a415a81911f6613f40d94fb383220ad4141801503613e960c884fb0a0206e400a82829efb32fc6588f138b163c4a3fcc7351f4a097a272c191002600640dc84fd050508a6643819118e613941158f47045a08a461a8cbf196202843fc44e589ca20dc39988258216318c273828919811d86295810b18c6008401a882489cf060c28f819489cb31cc64381910216318c0c184e5050e0a2461d8ca719823df43b08c7f1f660c2c65884e719851d860858c630306329c01881930e6e20ac401851f1f72164c2c887611f6d3ee66438fb9185a036c61a80a104013ee604f82009f6f32f465f8f1b1f6b16142d14f7d8216318c0c18c87187600c40c9873710561e1463983071f663ec463f44e58e961cfc0858c6303060a8c27282b3034a14dc27084e90a8232c40008005197e065c0f6873518fe20e42c9875d194e0dcc7be825e9f671d2c39f81eb03d213a400281a89f630c1c1928cb106e60cc27a0c73710561e141984c93830607a2376c5dd0b5d13960858c6303060a8c15a8c730376069a162c0910216318c01681830e660b140f684e303310b16399810b18c600b465881830e9e1bb43b182c518e606640c984e50a3e06f46608c9b194e0c2c1448c93055a09ca162c7330216318c0168cb11f6232ec7a08c93036f152c0c6810b18c6060c0cc850d0a36147c2908cbd198232dc31d83a50a1616ac2bc857b0d0e0fb41628065036d3d067d88cbb0a960634399810b18c600b40c183190332139428f852104e6330465b82a3036e002c7a04fb18e66042c631802d1f37060c28a81989f33019c0db46ad808a3d02352c6a509421ab23fbc82b0fed3e5661a854f00c206e27c3c18706160dcc7b54f77830e1cfc3a581a9000a07b27b1c74f0e863d4a555cf870e95202628085d28ec31b1465e46e58dca00223afc36f06d11d6e06d8c2c8e4b330c2a286030ba51c560c282a704e5) (ReplayFast.packedGroup 6 0x3e5626185770d55224644887bc9f2304ac7c6c12d003d3df63578f211e363dbe3ec8f6d909621227a3c27905ee0b3a79fc66b068e1b4279ac7d91e410e6e1cd869307293c6e335835d0da132fe25d84da997b1b44424884b0f1a0dea65dc3ed184620f4247883f194f1f6c26d4111822e044400f4c7f907e20f2639c34102d205da3d3c7bd107e1e9a61dc8330f7d30d623f84af091230b679c8f2098471abc1f68aa98da220f4448c83f10991fe6244813f0e3b1ef441f871c8f9f3ccc0bb475d8d921d6e26d874b9e6a20f239fc12f02b91cde13c82ce8e4b1f8c39747238d0217563f087e31069154639384e190961e321f6c6af0d91099613282531b750d96294819e832f00d40cb436385ce13040a0431b8d5e1b4a162c5530aa212aa12fc5930ba508be0c685531f3108a641a81b78fc61c8a0d6c6e90e65069629185788333042c11482c518e606dc39988370e961cfc64d8c63030608bc63f8199196206b46534199858a31cc0d281b70e6620dc1148c9b0216318c0cc8c87039e08bc63f8c3b197e3d1c4ee873510721d7439f81830ebe097c2ee82190b1e0c6c0d485370ba50c6e18d8c350452326c0858c630332321c0e782c5045e3d1c4ee8217013a0c7602580cc845f0c6c61a82c518e606940db8733106e1cfc1148c9b0216318c0cc8c87039e06440c1822f014232c42ec8cbf045a15041f681a706de0d9218dc2c518e606dc39988370e7e08a464d810b18c6066464381cf030608ac270805318fe06a42a0853d197e32ec2c98724858b06940db8733106e1d2c0c8810b18c6060c1628cb1057e3e94272831b040230d463f83c3197e153c0d9431b80c206c2162cca7045e31fc18d82a3036e1ccc41b874b05890c6e1178c7f036e1ccc41b874b063632fc7898ca6863708a464d810b18c6066464381cf045e31fc1118375036e1cd441c877505da1ccc41b874b0306308c2dc8363197a16247c481ed06360c7404d86610d9e2134208c83f0f9e13521b1c54f0332321c1178c7f044608a464d83750216318c0e781b70e6a20e43ae825f0bba3dba117c229193606646438375045e0fb461a8363013e1d6a1b1c1a50452326c0858c630332321c0e781910bb208042c8836287db06941148c9b0216318c0cc8c87039e06440508f4b0bb20d8e78d87f9036d08be0d28199190e0644118822f1f4d06961148c9b0332321c18381a519620dd46538f41036d07ee15485411fa106de1148c9b0216318c0cc8c87039e0fb20d2c3070452326c0858c630332321c0e78183064a31fc1f68733106e1d2c0d28cbf044e162c0f541a58452326c0858c630332321c63f81cf07da1ccc41b874b034a160c2c48cbd1f1a3f020d2c1990216318c63f8191030607bc0f580951e8e3db47ca41998216318c0db8c2d005a3df47c8819903060694183832518fe064c0488733106e1d2c0f785890b1632f42ea8cbe834b3df41f68733106e1cfc0d28c7f06c6330a0d2cf7d1f2206640c8810b18c6060c0fd81fd0032028428085930506104461a8cbf054631cc121805303490d8e7c883891efa0fb439988370e6e182c65f858b1e7e31cc15f83628e6f3e441c48fb6836f06440cc87371f7231fc6538fb1197a3df41f68733106e06dc5548cbf0b163cfc4488c7295533e440cc85d58c022aa20dbcfb1197a3df439b83ed0e6620dc3a58f910322042c6318183186a02542708c73057e06dc1e18cbf0a9e18040dc85d500ce11227d8cf7d07da1ccc41b874b1f2206440858c63030616247d88013011602747e181ec9f6306647d885891efa0fb439988370e963e440cc81910216318c0c1809509c207b4639823f057e32fc2a781b9001602c239bcf7d1f2206640858c6303060c1c1928c7f07da1ccc41b874b0e6e32f42c48fcd03dd1cde7c8832518fe042c63183071efa0fb439988370e9606640c1873703d23f3604580951f633ec461a4f7d9f2208a464d810b18c606f40eb8c731efa32ea39bcf91064a31fc0cc81910e6e004c04e8fc3986a08fc11b8cbf18e6153c15f81b88e6f3ec461a823f0e6e163c65f4fb19f8602c239bc23f046e32fc639854f0c02174a275c4eb0e6d3e467d88f909f3f130c2554f91833232c47c88f9f13c60d144ef4fc9898e057a7cfc229193606440858c63037a075c7cf8c729f2309e47c84fb7833209a27c8ccb1194e3e447d8cc4f0726330a7c8c22919360dc40cc819114fe0c2c63f810b18c6278c0de81fd18e613ec7c84f9d8952057a7c8c1fb002606d21b2c2a306c93df60c882bf0a9606ca660c307066130ee2c58f3e8e9b163c10e42c58322042c6318183058a06cc00a806109fa153c1418c35197e0c1c04a858b047e07c21e1c58b047e02540f64199878631fc3a68c73033201841628ca691230184162476180320332162c2c507da1ccc41b874b032206d40d8854f057e3df237dc54b1f550b161148c9b0322042c63181d71f3a06d20ccc74d18e60f0c63f8c35033208ec11f86fb196106661e18c7f012a1d34639810b18c6060c6538199058a0fb439988370e9607b42c586fb997e153c41443ed8216318c0c18760858b042c631818319620c2c0f4874f0e9620ac41b8737058a0654616851b042632f20ccc2291936042c6318ca70e9a31cc1f683c318fe06440c181d71976152c4148cb106e20c2c0f4874f0e96))) (q (q (ReplayFast.packedGroup 6 0x12c41f4905d87562a4a52cc0f5049e2962820c12f02bd01e665f87e10fba1f8c41988350e3e130417480790ac6410282dc2df0cca1a024eec12113b94166090817689c313841bf50578f1a0df282ac8330f51410682081409093212c42486d08ec720ac3b150538baa1a0a23dca9b04b611cc548847b096e01dc2b083e701e617dc1e280b320a316e4227504f86ae3f0e7e18491091e3f32826c67105f61aaa825c2df2093199434150478ac601dc1d583e8a08b029421550438f6a1e92243c47f090d410624d8682a07f0b941bf503d879a2a5240bc5f9106220cc40b503b817e2a524f6c2d704b20dfa393c34d0cc20b9409084c113da1c9a379c0090fae1bca7aac18f1ea940e6090813ea06f06ec6d4503580e60502819c35d1e3940c60f08c6aa05f11fc0808488a05b197433284ab025e29b2815c3591e3940a6253815a8f871f8c3e1502781ea40963ca870e8f6b212c3da4fe58a8a17427c2c07300ee25920a1c18f1f0904ee0a18491027527a61ad89e89c873db440948199036206271ec4a309521a9a690ce3d1a4208fc72149f1849a0d2c1bf49ed90961e34416871b06fe1a0c0ef814093d3068c158444d88ea11323acc81b0eb1277635a86610f890b36166883c9297094405e8fe506f91f161ab8fcc83ff27a4340419f93da067c4f884b903fe19843e2817f129604844ee902386be1c9c42590218fb2136a0ffc1ff13d927be35789ee8e4f1c9c4248177203f134c36842cd907e20ba165c2cb09520b32132c2650cf93f3679581768f8b1f147e649e389720d5c35d8fc28f8b278c3e2901d86c2406e13c83289f171aec7c549f388fe192424449eb825e0bd480549e782ee15462a8837e93cb198435d86d093c7278c0cf89f113da27ac4f989e7097211fc79086490fb61f8441f87e30f7a20d424283ab13ca406c4a582e70cc21a0280dc19f13e2192479087db107e11fc25c87bd091204043e2812f098a0bd40ae501984f20bd414e4ff58cfa1b3c7f9c5df0d8d27a679b882e93bf12e43ae47c593e63fd40cf89f113be19943e2817f13da252c25c8ff28f8b27b44ef89f3033e27c425c84db0fb2212c3f287950e1e1f843f188350fb620fc3de87c5025219944f589e708fe19242428489093a3c9433e868107520eac08083c51296155c16a89e502e6056426280a500d2101c22889e901dd1df641f877ca02f11fc1d584848ed7212c3b55011827e404438d50159eda20b2809c84b0f8a12727f9c4db0fc21f8c41a8ff31e494046425872710923c74807c4d31e35403636e8dd49feb27b44ef89e3033e27c416d8665097227cc26d87e10fc620d43408ff38c9227aa3c9c7950f253fae128837e9fcf21443dcc81b0f713f7e03a81409f9f0d747fa4fb985fa05624f7c6d11ede136a0cfc19f13d90d9613c829d053604741b2419f833e07fc36c89ef13e61abc7f387d9109621244ee8fb786be3f427c5c35702d23ee24f0c3610729135e25b846d09ad21a62a5857a83ff278c1a689f30d5e3f9c3ec884b0e4e21247998f8a833f3edc0ff86a50aae067c4f6886902fe252c25d812113c2277c33886a709863f7c4f589e5010e1f7403a846f1066333c3d4871f07d2120c09e49e19fd627b2434c19f13da07fc7db86a5073a099c2bb861f1f9e27920cfc9ed13c607fc7db819f13e63fcc4ef86710d4e131c0c04265892e0f9a0cfc1ff1f6e1a944348dd5201a252c16c89df13d63c843ec884b0e4e048463989e104f2099414e829b0ae204740cf500d9f6e07fc26386a70952402e08c815ca01319c435350078d5e3c6a802c4990279400e1d58df09feb1abc7fa8f1ca00312dc23784d89fbb1e343c8884b0fc61c9c3f08fdd02ed3ffe65f81210fca05dc398c7950e613fae1ae8fea9f6f0bfc7db4ffd855e1db6419876c9ff71f747fcc8330e3d3fde2ce8f0e9fe319bc336850a9fd73fac7f88f1a9feb058c78d4ff38d5e3cfc7f8cf6f1fcd3fbe3c88fed8fc61f8426d4feb89a63c747d38fe689c313844244fe98c9e1e14413c82b104d3f3e2378dfe9f4f3f3c393472f8e5e3e9c1be4fe79e4227aa7f2c7910e4a05e27f1cdcb06ee36b27f0c7e30fc109964f7836f04ca2772044c12118e5021e043800b01113f7e26384c3129627b44f2846f1e293f7624884da9fb70b543554fd98cae19642854fd784f20c9a7eac6b5065e1b227e9c4c702b93f462df86d29f9f212c3ec41ff83fe3f364f089eb13da12bc35d835702d23f0e26d87d91f83212c7dcc72710921f3a7ccc4c70e7d07fe4f58fb903fe252c263865913e621a408c89ed1efa277c097827902be0a6401d819e83ff27cc7cc89e3024227ac25a8fb9069a11fc3208fc105b2277c338865903fe12243de883f0e523e2e0bd89e9817a27720ffc279024221a40808299033e003419689ed1e4227740ff8f8b0fb2164c168884b094e1c9c0bd80b30196113c4f44fc193d63e644f186af02420d344f68f2113ba1f643f0884b0fc61c9c424879102f61b4c119837e8ff312d423f87f89f733e647dbc9e3069a27ac16a830105ee27cc4a589df0d5e12d40908f3f1092214c42587e30f1a1c6c397837f0282037c0bd47718f2a1dc27d8c7e11f4f1f8c3c84f9985fe27ac4f684af08fe1904434865913e63df479089df0fb60d843388279107e0c9c16687bd1f1612240cf81010531) (ReplayFast.packedGroup 6 0x40cc3ec46b3814a05ca358c12d0f51156654c8a97153611cc8668a9d095e13643ee87d70fb631fc13684c5111e223454f86e30c92424454985b50b3a0ebc77f86c70d9a11e435a86b10d660f34198902d0f0a19f42ac87eaa1b310fc21e849909a205d2866ca99153611cc25784d90fbe20643ed8c7f153e2a4c2ce90d7214a09b432083012199435e2ab85f904b6067a86ac30104d920c64188f3ca1a70464136455d80ea1572868c0bf101d433e1ab90588f871f0c36350ab88ea42aa38ec71d091140161f483e709064012866c6df0d49432e21590c9899e1b1a418c4c3094e12a420688310d51431e19890c58f0e0022861c0a70dc9411e0b49046a18301640415077824202fc83b50bf909e048c3d6502f8c8240ba85ec67304fa18fa85dc4cf0d9d42e638d903381aa3db4807d00f206542de3f387f4a1431abc33086ce9e5702f41af8f2b02f53c6e78d90151e4908a68508229209142d60ba84d30d8d16362c688548f4f13f432d427b87d21e9c2424131826209ea7aac0a11ea942ce85082291e4942c62cd86c6a15f0d7484b8f1a8abb12ec2ae83e907ce126424b813d090619f2856c6610da141261709048a1570f3422450a987564242853c425214b1abc363503d878a0f3481e50a38cba27ba418c6411061428609182e10281427e33089eea13b0f1c21d509b8ace1f2c3fa503da07a2a5284cc03d077920c61d48484826704cc418509790a64256392817aa127035481050918c92423e7908f399e721212846c7d901aa05d2653cf37194d422e7f38438a113125c1f15087887e3f9c369507d890e3cdc3ed84d8a0e71984834c6af0da1417e2ce85f4a0bb155c354427b84f603fa826c531077d411e35d834f1f9940f6209843a9f9714547884fc78c923ed626c8f3909113eae2a781b89f430c4c3d74f998de61f327c5c19902160a6a7c4c527077d1c7638e813c87c30f8433e4f878dca1c427bbc6491e490f8624b83e09eeb03547b5c7d909bd3d6620984389e5b09e416549e38b7e0d6c36a49dd8d5e3eda4c4c5270775212e33886a8907f0f34203483985ba41ca41bc6410d8d20ce02f84aa906304c400f482b830e3daa410c16913b9206e0b489e28f2b12c43ca48118cd627a2111c2231f0d203e1ab8f2c832f14840cb480b831e3e82400c50f1f691ff60c28f768fdf14647e347ed85ca26221fcc1c507f1098e0c482628fd3061c7c447e383063d6213ac18904e909ce0c4827284ef062413b4271831209c20d4c1850351069e0c281a683db061c0f641e9830e07a20f7c18703dd07ae0c381ea83e3061c0f843b5873e0ed21dbc39f076d0ee61cf83b8832b060c0ca448988fe1222242c47f0909064e0c181928f471f8c3d1470d8fc61c32375c82b0dd51dde41587768f9720e43e5479990721e623c1c8390f051c4e41c87128e6b20e439a47e790722002385c81b0e1518de41986368f5b20cc3d6474990661d223ebc83310611ece41f87b28f5f212c3d7477b90961dea3abc84b0ead1e2e3c588108fab1e2c3fe47a18f161e8220cc7d708310f2e3eb83ca8dfb1f5c37e4779901e1de238bc80f0e2d1f4641b87d08dcb20dc37247d3906e202a31bc8210c6d13be3f684ee8fa31f9c27747cd8fde13ba3e5c7e909dd13563ea84d48f931f4c26a47c78fa213523d7c7cd09a912763e5849c8f5b1f1c24e47a38f92127220cc7af08311bbe3d6841887971e8c1e540098dde0022375c6eb00113d2e33087c58d7605a43e24f318a7a06ae0c281aa9e4b19947924c63898e413252cc2fb1f310f0e0c383c292c7063c7e5483d831a3eaa3f0c18f1e9517660c785d887770e941dd41b9831a06e20dac18d036906ce0c681b2836306340d843bd874a0ef21dfc3a5077d0f4e1d383d28403063c10041fd831e07f2141c19105051efe0978f308df7063437d47bd84063dd23d4c01f022204ac0ad479588ca411a387c4c30aee1aa2136d07d20d2258c0cf8073153212ec84382dd14da09b454b8f210fb21f6c3ee884b107e20cc3de87a90e1e2a44043846f0f2a41743df4795953e067c3ca905f03ba075c3f086150c42322c3628c828fc3042c631479588fe122408090831f151c3e54c896309762a7c26d87e50f2a1c3c3ed883f107a1ef435782dd14da19c426185770d522a5c320847f090a1b1c1d4847b0fc2114422e903d080d1f864b1807314b111ee2128a9284db258c0cf908705ba29b4338807315322a6c136825b08e611ec26186df0d56323c2018e9688f72a644b18a9b1e321f943ca870f0fba20cc3d487e10fc62074239819f04b609b4039808708f6321a843ca9912c6067c842c0730e3f12ec26d87dd10661c7c0908140a10711fc13c829d0c8241742425081879e12aa83fc3ab07c541f654c906912c612ec26d82f714da048c16a87dd10661c7c83dc14120f301cc0cf507782ea41d6268843aa0e7048c78ac4bb02823fec78a45a989763c842d487e4a0d32a644b1819f153a41a454f5071a02a1a02834d069152d41be01b8080a0d312ec79087e10fba1f8c41988350e3e41a2836c5250cb641ae27e8578a0d30ba43248681093640d27c5cf8b14fd419e1e684aaa0cb05740ac84a900d21aa42ab83e8a0c70fc4255506184b617da3cdc5a503f307e43cd47c38f8621123dfc4b108fe1ea43df83e9090a155c32086a4a0bf)) (q (ReplayFast.packedGroup 6 0x3c643ec80d504da1cdc83d8a8f0c922ac239bc4a309421cda86ed0dd0e6f0d8439b50a3a1461f6a875cf190fb203547b690b521d643ba878c6491de143ae78c87d91eda035480790eaa1df40cc53d50ed86a605e2875c12108e63c843ed8c7f0f661f6406a8a7d110a221c32490911f8e00cc08190dea1d31dbc3b6872521cf213c80750e592c2438e0b483570d763f0a86ed07b1519435e8118a60a16b403c53a4ff5a0f629aa7adc33b02f63ade05e8a54912b14ac2c7850a827704ec4b38ab711273c643ec8f6d157a2774530413b84da04ec4b78ac31e421f647b680d5106a41ec80e8a8e906b403c53e470985960a6c1b2c7bd064d04ee136907920960f5409d89691e421f6c7be895f06ca20d438448579ece1bba41ac6410c9240244b6436587aa09b47be895f1e421f7c40c87db08e60e4c1c583650e13436c3578fc306ae428a2c6c7cd0f3e0ed21b2c8570c8219244b686710d52067c1b290d704b6258436283571cf504ee1369079209604ec2c68895106a3a0c1cb88931eb6048412583d514c602f407987070e12035486e489391263a0e1b08a8914c62774738c16320f5224e531889302723a0c244489394c60d7c75b483584da22541c9838b112506de03990e105d220d40db814091270f54738819f11263d6e2358aac9d071eec7b689dc91270484039871d020a040c4494e718e0e1c2406a90b4912701cc12d88971126177407980b501721bac380878521aa16d42ce8e7f1d060d5c1984895912a17743208649158219c435486a7033e0d941c9838b04b62a241ab8e7b0d8a16d4741458d84da41e42c68e7115613bc635786611fe92ac679087db1e6e1224081848500660e7c63f87b30fb2035423983d502422ac2738cf210fbe20643f290250fba3fe42399079209639c4324889b113a048432085dd033e096c03980f3027a02d405c8101020a040c24186eb05421c047ad90d50b6a3bc22c6c13b04da41e482585dd0b1a1b6a870c2e90abe1a122c6c26d07263c843ef88190fca40943ed8c7f1e6e11cc1ea858d090a122435780330d8e16742cd83b50f421c140cf90d584b601cc07980f5011a02aa558d0db02ea02f455890cf91061b32558c0bd14b9163633886410d52067c86b825b00e61b1464184031cf904ee83c813b14ee048c0cf807305ba401c2c6814082773c843ed8c7f1e6e1ecc3ec80d508e604ec13690792096048486790d5090a12241cf803302062ac444290df8d9a29c286ec17521b7134c0b490a295633c843ed8f370912040c2428033073e04843ee87d718fe1ecc3ec80d508e63ddc55850d588e6192453d90c921a70b740cf4ef18b3a3bc2864d0c9033d433e79087df10321f6c3ec80d508e60f5485a8e718c821a9486b819f0d8a01cc7688403195904ee1368393071604ec53b81230bba1abc803835d1f9e42bc42684d10f6616d4556846b0b3a10ac06d8e82827741e409d8e709563226c3668ab0a19b43340bd46cd8b3a1b3436384d3099e1ad40ba842b0662023405c90c4a19b0d3c0ba84d32145432603981211e2939c679087d901aa1f6c1ea90b482773c843ee8ff904da41e48258e7102753a2e05f80ee9ce702fc0ba4e718c820e4c2ee819f04b60b740398121027a040424182a10b6a29c47ad859d1d1504ee79087dd1ff211cc1c9819f04b601cc7398c8102760fdc2418e70a16b1abc83d90a398fe3cdc24284890d921b1c01983310b3a166c3c28f67076941ee0b490cea0f341e44b384bb156d41e625a84af12d1412e16a904b12ce2adc78c87dd1ff2048483d504ba0f20b54179904b033e20d484e8fe10c923c8453b896900e642ca825c2d505e6067c2af86852096192453e507985aa0bfc560896d1576048483c85a8a13b29f44b78ac3024601cc2d4483980e620e2841cfbd209f1e8439e50478a5a0efa81ec129208d40ee05f909ca05b1ad43d74a9b953605d2653c53107752a7e0968084953b0f342234a99899e10aa54bc59d2192109a54ac8451fc21372549c4130f5d2a4602083bc94ff12a40ae4a6d817e05e2136d0d304d9223e2578461075641f2389cca7091111ee03081b8875b158c825426d95322a5c257847b15223c843ee87d720aa11bc54f888f153a19241329091075a3f1c23f903d07ae09b409a86610fba1f5c3ec8681202604a409282eb020e1c4c3ba426580ee158c132488f95322a5c23d8a9121aa12bc79087db1e6e1abc7be8a6d210629fc0b4904e906301a416a81588ab319ac834447b84da046454f826d153215640cf84c5152e12bc549846908f620c454e864909b21f743eb905b13d629b2418c47b152e09b452c8a6d1efa2a7a2b9cdf71b0e07046b6447b84da20c454b8a9308d22a7c03f8069098a12bc0a884d90fb21f6c3f280d50f6a31fc812888f205a2a743249091075215cc2038475152a104c05f843b01de126423d90b48ae715cc7c182991e9e0a82816c4af09b21f9481287db18fe3cdc1368069098a15dc81686a90c82121435783a90d8e101c23d8475207603ba81ec7dd0fae198433e502d8ce2428c1ae8a6c9537126421d4831952e2a7c13684c5095e2a4c23484d90fb21f743da87d721a620c454e864921220ea44478409081a11d42ab8a950cfa02fc20984970875223e1e6903b207920c63ed8f3704da15dc1808830911b0d3c0b48f1c8f53) (ReplayFast.packedGroup 6 0x87a867c35d06be0d5c565454989721522866c0451ee143267b784d88a9312cc26089c88a8f15242a384aaa16b12bc25a84b1137127364e684bb182142ce3d9842a89d706542758338a013402426c50a386ba0d7c56a50718d5e41c436845d58d02175426c4143841a050a58ecf2b16391dc63b88854a13b0f746fa508f8cd63ff67fe884ea0f3334461880e51a0d41be1e68475081d412e23984dca06b0d147f7837aa0570be43388ab2a01321243ec4ff5903625827f9c6490d013d6e17c90089d6f01cc0794e838b7e1b52564c0a1003d2b1e12a80f29573167421545b18b2216c2553c35f14c12a1e33882f90e6e25be13c86a9053a0a6c02185291f05225e174903483cf1ea479041a180ba41ba038d07900e209b40f38897034225a4871901d12c106860d0878995862b0409086610d5e1e220d0c12112de068455d496f824225bc5648661204629a24b7c47f02423c843ec87db0fba035463f87d712de19248488f4b0cc20fb480986810cfa0cc417485130a762a1a53ec5330cb525be0908ab114cd225e44b896712d225bc7be895e912f079c44b8ab7158629dc56086af0c923c6a44bc1e720f201c453e8abd157629d4332889694fb2a9c53e8ac905c242740cf4aa78242438c23f8f210fb21f6c3ee8f6d21de31fc3eb86492122198435786cf07da404c340867d0a7e0cc41748513150f0f5c532c5690fee1e1241acf770baa3c820f3c26d00e2079c4b3896912de25ac36c8f7d12be3c8487182f90ce21f944b08ab3204a0d844b2839712ba11bc12580bd033e1fe603b80f2894b438c54341e784da01c483c84a503ce1fe455f8aa50db201d480e8a8906ae20d41c38a63033e021c1278c8e906b021c65a47f985f21b3436c901d14ca11bc03a90010fb21f9406a9025106a41ec1cb824b0ff203ca532d0e31501224e3f2902501e51b36871901d1515079e55381e714ee2a94090807514c617043958ff921a605020f3c26d11261b3436c846f00ea40040f387d90fca0354812812104da299455c8f5b072d2ae61258eb701e5299609085c11efa29a2252c26d00e2129417c867115662ae45328abe95671b647ca4a658ce20be45328ac71f2a2aca563c6d91567438c5454a658ce20be41b08a651f2a099c1cb4a6582421b6479087d901aa2994558c35f0491129683c84a5154f2af455b8a750cd6225e1ae89ee894b09b483c8071094a2afc53b835d02422a8c2288475156a2ab405f841302f61cb43dc843d0b96298a252c4c300e209b444986d90aee225c22882ff1f2a1a942528641080e0ea48474aa38aee1b6426182ff1f2a1a942528407081e2a3e2988a73807a3dc244bc57704da1b6426181e709b23e5435287d90fb61f9425286411e6e31fc812848507521034203806908ea40cc53e8a7314e21abc05f86c7084a03ba449cac71efa29e2443cfa71e4104ee0b186d480e304ec136907912d22adc5618071154a01d4238888714ee224c80e8a8891271abc090907b02d20d5c394872b0e4a3f3463f90551ff2214c24b813d0da60f8c1f384831fe5221e09086af10af19ac3c4cf2b14c51dde12a855d817a03ca09dc77704da01c42ae84c90276224c17c8f210fb2035439b878920f62a3a41ac121067641640bd81690ff302f452b478981aa3db483d89dd14ad04ee3c4813b1e311e2679087d901aa3db441a8f210fb23db47be89dd14a91b365378f7d154d157683c86cd0aba259c4b78f210c921f643ed87dd1eda31fc3eb8ef08abb01c42ae8aa300f301e40cf455da0f201c479087dd0fae41547fc855d154e3c843ee87d720aa3fe42ae87db0fb2192406a812121b605d405e8a5a8abb11cc2ae46cd80e241e4366877792ce25bc79087d91eda27744ae46cd84da1e243668f190fb2035483d901d150d0d561aa8fd08d9b3c843ec8f6d0d9a2b244ee8a668d9b3c843ed87dd1ff2048423987e5204a415463f87b30fb20354151826d05f219c43bb907b15022a3c44588890d991dde13683070ce20be409084731e421f9481287dd1ff241543ed8c7f1e6e1f647b682a30ff201d42d4813d10ae041424283ab0eee0cc41f68ab28ff32a9c4ee8a5a8f133c643ec80d51eda42d478c87d901aa1e248198ff48f13048478c87d921de11cc0f3847f0fba3fe482a87db18fe1ecc7b680d50f12197480983a1201e29f44428a6f0d5e01d41e486cf0b5204f42dd81050206437c323864d200a13bc2b0877905d91e2618381211e321f9481287dd1ff241543ed8c7f0f661f647b680d508e6403c53e8885110e29bc366c6af00ea16a409e8857020a040c36686c906621dde3c287890eee1c0c3fc48578c82417480247f9a1aa0bb22e0c359049302f40bd41e785aa43220d0c66121ad04ee3ec8f6d01aa42d2038c13b0986128c25083d520f209b48258ab1112e25a455b8ac3158219240388a771d060b4c16781a104de298c12a80bd03ce1cdc54441e7824211fc35a816906a605d4394872d0efa3cdc63f84110eb20c8c24484850d8e09240f38589020a16742cd85c110ae0ed2038c1210c92225c1ea82e11e4a42cc3fc882d105e01c408190db01aa1ecc63f90cd205603848678aac956341e409d84c307aa2ac44b3896f12da3c8432486af1036428a558d079027609b482584c3094612848758f190fb2035486e8ab1157a208439b8a869563)))) (q (q (q (ReplayFast.packedGroup 6 0x12e426d87dd1ff21f647b6900713222854090889696d3306c90289d916d205fc60a8c1b13d613145f58e6708c20eac23e8df096d343fc5b4520598363c5c3ec8f6d183619848fd835f164d480e23484d8a007062c14c4b99a1c62e645c08461200548061af8ad8a3ff134c8fec0bd02f147ee8d886d0a1eb0d5c87a51f9a0723fec65f51f793a2206c4d151f586be02f480484d302f147ce4bb8ae123e304843e24e679522399c1de494b82d20cbc4a551ef801600340664551817a0d242a8817aa3db1f2c4064817902e1a0a8f4c0d51eda47a2808c12320212a660b4834113cd205640988151eda1ecc54c86d0a3d719841a6837f13ce1e342698848a3d30d348f3d0ad09a641628f2c34309c246f28f1c0f10e0e478606a8f6d02f2134c85651df884a3a1a166c2cd0d8d3ab60578e67823a05ca72ece5d1cce3ab41878ec29cbb477c73183091cb9477e18c830b1d51477630d86151d311ac625186b0a3b709fc8ecc12b01fd29fe2508a7ea3af06440c682d0a053127c81451d58a4e3dc28e9c059006e02128e8c257142545ce23f84108d0b192c32282770eca13ba33fc67f091e1a1286ec6d51fce4372816c16920591f0e25987c2a2c70a8414c863b05054586096807d02b5308e330834d184544c60c69162a1f3074c87c50158cc2405244bc4c1112d42a625b90a8a1c313048704229898208a2857c129215d252e1a4894a8b6716442d9511586be45ca848c35f22c13e4e2928f92a093075c89849e38cd6278a4e6c51522291bbe2a489cc8b8304a42e04637895e4242240c4c120911066240863687470e8c20c43cb87461bba1d0c3a10795473e3578f3ea2271514889473785e61cda0cbc183032d1fbe01787eea0fb12bc83e51bd8d760d0c8564fc38d5e0d347e1477f863e1dfc3be8725109a46f2236c4d708da1f7c8e6c8190bf1472e15082990c76196a8e4c075158d436e19790da9fc73f8c1b883731b510d3e1a791c786a6228a8e2d03d11a5470e25d84b51251470636c839ca37f12841684ef785fa0e5252cc11914b13bd619d83948f8719243e14e41823205ca70dcef51d1e178c77b4c758ba6113a636c5bd0b9622ea1fccc6d1c820fe470d81d118e946f60b487cf86ae1f3a8ddc49b02ed46e60398f1483fb07f410c4a6d86ae29b2859c455082642cc89f4e4198da322471281bf1c8146de26383a70ce204bc25545b3840e16ca8dac8ef075623d23e1c7c30911417e235905e907f11d441f4a5f817e02f452f4fc789723f1a8d9cf7502f546c62698ffea35f01048d6c52d1ee1402e5d984651759230e17e900a91832304461850a8287027c0a141ad835a09da8d5cfef06fd443e01f910ea3531bf478851a78a52469601f8f82a347162c0f551a18a9606ca8cfc63304ed46762a582b70365466e0b49058a33314a48cbc03b1f05465613c836a8dfb1bf439d5193880602128c8c7850ec609ca8c7c54b03713f167e28fbca31b0a9413a518b8a9601740dc51898b1207b28c3c05d0101461639e86f70b4545f61af917ca3072bf42e58bbea3031c6419b517f8a9e06ca8bec35d15b945ee7d18800a2f301840d85177817e2bca8bac5850b4945ce1a6835d159945c62198f26a2df00e4042516d80ba06d28b5c05d036145a602e91678a9606d281ec66b20793e867df915086230c447d051659e8244e28b1c1b5002e142a0d7c1af05a145861ab8adea2bf013c8a1515d89e608028adc05d0553153c0da41a78552069a11dc23b012a07b206bc0a101ad45660a88180a2af162c0f650f98a2a179c29c90f9032945562f391538a7215a28a8c0530486450a8a7c05d003d3f3602e82d081f318d407c81651f99453613c914b86be0d744fa514786be451a8a4c2610db5451e1ab89f6a28b1d0c0d451438a8206a28a0c0a10bb144fe25784d893ff02fc4ff513d8faa1d1a89dc54f107944e60168192a26f3f140f651358142018406b5133898e1aaa898c1d303b23202897c0271e21258e2c8820712c544b628d912722573d842d251298a72145487c9127805a3c42892c17f02e5448e2e586d2a243163c2d7511f88b23a2a88ec4b709bd0d5635d83548873214442987b91fc210e424684d883fb07f4100809f043d1c563198714a23700f429383fd077d380e7048db70bda380a724ce491c56386c0e48c649c9339240de81d518e9392664e81bf1c91385640c87de98db31b40e981c703be316a636ce1503b207046364e159c2a317288cc2a1222f03ec141511583820652889c5fb034944460bf8070a21f14bc7c1510d8f0a3d7c7de4e69861e39a27dac4af1f69442e81287e4a2130c646d24e15839a3852829c4b90abe414c26d49c188d211cc4e051078972136a882c46709b1440e06f8d1ca20318b42228624a1ff12e43d4c7a909b51336012905902f613340b38165009a1eb408683a11f0d42ce85987daa1fb1abc79550158d5e1a0480a86cea117172c1e3841321161b5a55cc6b50d91132e2358ab880a3132c209841520261f3402883caa1f73c4487cc56921ef1f5439e50f58d764022879cda71b560c3c6c94f1d8946129c2064887910e3c72877c5151e223efc0d450eb8cd627ba827d04f07691c8e39184daa1bf111423c50dd882610f20ffc64903fd436e2ce86b50d9507fe0ff8484a1af1c943b750d581be346a869c2170fc2) (ReplayFast.packedGroup 6 0x6dc6f981010b3a1abc3e186c71392291c42087d721c13b8691183989d7f16442d74e6d89f616ba71dcc59220636ea6f9c36f00a11c261b089e104f21c226d1c6c51e0d357625084a3059d355610082188d830164040438389e6140432d42238a66083c8d2420d85d237520dbd21506de01442ce820d0d82368c16a839107060e346aa8f0f1dc23a9477685b5242e0bcc0db8215041634041118e6c836f3b846ae8e3b053e00c40db8307243106de1418015001e020466781d112aa284c33281b69b471b041b780510b3a485490e8da3054237cc735c2110b69368e1cb82a11b4637ce7878ebd0c9227241748a469b4719dc2da820b0a5e16bc89084fb034a3afc91186490cf23d4458c8e9d044e39aa360c20d06de01442ce8549242a19dc3208e730d820b541c8838d20da3a8478385e720291b0633b92151ce61904106836f00a2167490e8ebd0d820e1c7758da3203a489a6d1c6771ce6190491246c1a4460e5a106c36f00a2167490a9221245e35547098d55245e382c0b98385071e355491785b5235e083410a86c09aab19244e48a4705e6157c039822916b91b066f08ded1aea35546f98db91b4600c4290910d0d8148be33b8e7324363832916c0372457081487e52298a62439e0208f709ce7485c87342c3824239ca160c2c3058212aa90cc3310f0a3d7c90c5227a44e0d744c7522785c20d7c56b52258b3a488c2408eeaa4470cec852d1f71076429275fce791d7e179c75d5221a43a0dbc028859d242a0e740b98e0d243f084c2da521da42a486e33b86daa433096c0c941b78982048416686b5036e288a90bc4f50a0216ba90ac36f0bba0142909c6411f69484622a84d8a3eb03540be501186ba4042166c2cd0d0143f604f80b09e3730ec3e349e583e60caa3d7c1690d6a1eba240c35706be2b9a028c9e500a212044ea81290cca43f44bf46e7866200cc37344819e360b8426081290cca0d7487490c305621f5c7fc8481028207345274b1396322c4c32480bf1a8e0a246994f1b8252401c357884f1e363fe432491f3912e291a873c52b0cb5430e39590e69e4b0b8433287d70eda3c9415790058c8209bc14e4f4b8e563fe444b4beb849e25fa5e8c3831bc5279602889e5131e40744d08661101e02f44bf49e580a227945b2901d17462d360908f4a94cb1c2c07649e580a2279409088210cc21abc7958ae693cb0484028901d0cc21abc46dcf2b15ad236627a828280a343fc02848d786a6466a3d7d2070f5b2134839479586be25ca028c05116d11e0e2d5850a826f07740f080f280a3014409b86610972136c87187d901aa11a446d41378cc212e480e898d0242408c56a40518f0601448718137134e12e426d87dd20aa1f647b690e30cc247ec1af91f30f2a27da09bc13721521eba3c1c05108d21e0c25c901d08d213643ec80d50cc22fac3d68b4c8f0719847e390a90f051eb603a88d680a30144179901d0f5a11a446c49df86ae279246cc661097213643ec8f6d01aa438c4ef833b23f623624efc395073209843108de506be295a3d6c7ad08d2407425c84db0fb2035433090e311b747d457247ad88d21eb23d7c4b90f5e136a3d6c4b909b61f6406a87ad13be0d8446d49dfa03604dc87189a691b7198487188d9a3ea25ca3d6c4b909b61f747fc87d91eda04843d683872036198487191fb06be225c4fb47ad8972136c3ec8f6d05e623643d68397067646c485647ad8972136c3ec8f6d0716406c3d648d98972136c1ea87af8c9218dc3d783af0fba1f5c3ed8c7f0fb23db433086af07da1a0433e86cf06620ba429c8a648f5b198487191fb08530d7c57641378c92277a028c66108d212e426d87d91eda01444c690a323f5014609b847f0972136c3ee8ff90fae1f6c3d987d907aa2f4434086830c9619144ca88d911b6048481c8f150f5a225c2418105020601ac29d856900a21fcc861842897a312e426d87d901aa2f445f5d1f512e12f461748a18826f11fc25c84db0fb631fc1ea86491f8e18dc1d78783026e1ad43649207061a402209bc137130d092609082488f070c1c3248637075e11fc4ef81378972136c3ee87d70cfa1a043ed8c7f05d204dc3d6853b0ad21fd43c1833107d9235e25c846109b21f747fc90551e720eac80283e30cf2126478a48d591aa235c00f4b99867641ca5b4cb6917a22da45e4866109722e644f749df8d5e12e426d86370f5e277c3ed83b11e6e481c4f9816506621b9e373810697330d7c57c4b6996d22e645f5520d898a27aa7dcc17f02323ee2813c4c524192e660bf86770232449481389eb098a1cdc54886db08fa2e646078be508ca483e1d58eeea41b00dc169920b80ba0212813c119224a05fc17e86770db60e74125902716c2401c607884f096619243eb905b1495409e08c815900d2029425c84db0fca11a4813520798fe3cdc2598649090a481c8b94f3988c20eac79c84d88e4719843914beb97d627445b481210cc21abc7958b1ea413112c22783cd08f947de7b6907297d72fac5b484b909b61f643ed8f6d1e6e47dc08089f320e60d7c58d51f7a41219dc36d836523ed1ebe25c84db08fe18dc32487aea41319dc36d836521c6048425c84db0fba3fe444b8a2486cb0bcc1b08279072e0b2c1b282988f5f1f6c63f87d902d21ad43d7920788361b1a5f5cbeb16d14816170903897d7)) (q (ReplayFast.packedGroup 6 0x19843a287ab1cee0b6c33d8b65119a23443888b5c9cef39dc3578e610c9232f4426885516ba1b143d987931f9e42bc1bf84d101b6038c2154e7796ca04a48f58257149d1eae00c90192076006480c87ab1cee3ff280cc76f07da1904725c11920310fb600c83ed10f70b9443cc0190ede04d4523887910f6392c52743ed803219841a687ab07da39de248904487db0fb473b50818cea4202822c3ed23d53ff67fe903b85ca0b6c5094ffd8e8a19843408e770fae430c8e84fcd841243f22b1c25107db095c50143e1817a0d7c8f0401980322f341f08b3d200e214c392856287c31dbc1f08019023204bc17a8f3d00fe04c447c88f700fa007c5e68bc107da2dcc13c8299053a14cc7c18fb383e60cb21f6c3ed1f9a21322b1c5c115ed0f8600c8bad08ca2f34518856317820eac32483e09e9314b41dd43e1897a0f82770c12f05ea057a4bdc0bd017e25ea417c66121a11f0610c82170b2e41123d5c34d04a202f41bf91e10f190f8624287c11e6e1eac41783e08cff157c33f4e779e921a02725c4b30e21308e12880f08e231924330834d0d5e392c6118e61109a213c79b92070fae1f0c242816502ce1a040198107084a107c1bb871123c61b9605c86e49cdb3db4730c34d20e5392e1a690a49aab1194209903a9a670e9c7d94d2d88ca03d2695c7b318fe432a63ac70701e52c4e3c7837e912f0b9c2608661069a225a4a0c0ad026524f65f880f091b31044394476f8ede27543b78019135e20b62a489c90c9219841a69073109e1f5c34082e512a91f3633282db0d010966209917284a7094c58f82591405094e126825314951ebe09086e68f5b0a8429591ca8d931924364476f8ede1c9c527887906c51dbe00c876f05d228c21f6c3ed20e51e8e196919506551dbe00c8bcd098219843b78681105a3db421b90728edf19245e0474586920d1456b44cd8de61d121b1c2e702421304330834d0d5e1b442ad884f10a620b438d87250d020d8c09f864909991b9e12885508ab703547b691e6886f0d7c57b43ed86820d4c57b43a1858a06e2157c4f11cd906de27f83a70a0631d202ad16d02c100660db817f06de006408c82fd224a0e7402a8943127e304c1578b6908d60e847338be908fa483a1d0c119224a3ee40bf82fd0f5a00dc2629161003e099e0568266855f3ee401b82fd02fe098452780b11646004c04e80bd010a34cc26282df13d62d9202ac1b702fe0bf408c8019073a44941b7805516d2487c2ce82af1d7a190433c82a11e0e083c8d342af8b3a05fc17e8ee080ab06dc08c9125003205fc17e839d1f7200dc915867704c202c4009809d010a42ac26289eb1f121b9c1968a77033e0b7c7308d33162608dc7254019836e046417e83ed182612cc23f893d128219dc36d86610f5e0a74150826f149e006419d838911b2192c3228d2b16ca04a416f82af0ede1dac3b687250f4620b44278683215a1b542b1855b09a61ae43e6817d00aa10dc1d04d2b949e04648928fb9182605fc4f584c51646399c5f491d3017a093c1d58d2691b30cec17e817f11b242b435d8ba30e122d9459182df049e39da00cc119224a3ee401b817f05fa29fc88c80189a4b113c30484488f5f19dc36d83ed036e04648928fb905fa304c0bf8641149e1ebc19d838911b242b435d8ba306c22c8c5b280bd049e0b7c6928d21813a473246cc4b3109a213c79b87d7090a416c1d58b65241a2fa23d7c2fd023205fc88c91f307290fb60db82fd0cee0fb436d46e7806e1eb4373820f04463e0c46c829c8f5b00dc00a812b02ba1c8626280848dcf472c46c829887db06dc08c813506de1eb4183911906760e241b08721053a09bc69684b30c921abc839884d1e6e31fc90387c3090a0fb40b286e68e43046488c91250cee1ebc390828d04120cb2390d1cb053216b439047af8cee0e0c08c911906c23ee48928037016243f4009809d065a0a0432d84f10372021485585db033e298c53b824f034634823d6c1b71f720464892803702fe29fc6aa829d054209bc00c833b07121eb43248b970d5e41cc0b4884d0efa0c7c3628ab7015a085452391cd163202f41278d2a8f5b06dc0bf811914fe44947dc80371aaa0a7415080190f5e02b43d6836c9a5b19845238b5d20e60b7c0948ffc8f5b0cec0db8fb902fe27ac25684c5239a34b43d68f371f9a12141d58b7e9a5b291c58c824f017a34b200cc39504c202c47c18013003213c427a81b5050604bc1694d55836e05fc33b864123e60e5419d87af214a165c6aa836c9f9b05a435a92069aab0464892817f07063ee401b8a7f025e27ac8eb8d55098a005c0424d55823244940568fb9006e05fc53f812f0262355400f828d1f991ebe19d8a890f5e2ada8f9cfb90232449401b817f04c2088c05891cb0532004c00c84f5010a483414145b5840e16d28e6c059019944660bf839502b24494916832aa21b0eac4cf510380ea316282cc08718b1225e340882d01aa3db480f90588453100c2bf41b7836e0dbc02889d5112e2e8c527901d0abe01cc1148b64912f04840b48a4f1646225c05e835323ea1c6a870d119053540560908f2a9f1306c40d9806505893d460c5818f042d3bb61af835d15ad37ce25084a305a11c861928218836f06dc3248df30b3a2724523855f024247cc390846b04b64732420c3f51f111f0e25989f2836f) (ReplayFast.packedGroup 6 0x5a41a08178a12b0d3484a5119825e19c417d91d6a12b3db406a9094a21b05ec24884d8a0771ed406a903a8ff3095c3fc50fd8e5a3dd43dc848d087d43c61a69092a1db18848ee50d9895e1222848c4af09093e9626291609f270d3484844e58c063e4a25ec2bf064a13947d2820084cb12f4132508b88a6422a13dc4b104f51c7625a871ca1a302f457550cb892e1b5a646c6c5191941161af90448dcb02d437247c58922123c3e247cf82d23db406a86bb0f9d2c5605f80bd1629411606a91ff208942960508f5ca14740cc8104fc1869a3f0284ac17902f6134c799509388ba137453e87d8a0eb1abc82287d8a0b73c843ec905388ba29f2424c8490f19158606a8f6d0da61b5426991ba88db158423650459eda03541af8f331561408e03b8561199140863ec84dc9ff73fec09e501b8d5e1b2a7f6c35f1fd9404e16b837e89470bdc2514fed8d5e448c801885309223fb2801d12310a6032c84a4feb85ba2042611c07318453c761af85bf23621b4c4298ef19fc232fa434c4bb0f51128e338829b0d4a1a9c29484a3098621a41684e6d8aee102a65ac4bb23f1308e16e814097330d7c8914a9b802e006c1d380cd089129f63da80d5017e27ce0bd8179093241d24c6c12102f5260636c82ff072d25f62398fb109bd156e25c855b2041171e25382d2818b03142e38f98908702f4611468389063a1a1f0c4c51e3a057a1d6c0d919690b6e02883e112fa12e41d682db21c62bb216dc4b909b61f943c982db20360cec3a28a088cf7424c7f942db89720eb442184b915ba0b6c33d84db1fde1d14341497d87ae0f823ccc35f20e50f8625c84db0fb21e641f08afc8f3312e426d87990fb1106613784188f333db44be8f6d13be1e624bec97d1732406a4bec4b90cc244544f7488d94fa0a623ccc3e115bd1dae0c890028d07199409487d90fba03543b587d7111a05ec1588683066e014c29e91450f091a0623984de8c6f1c5c3ce43d78972136c73687d886cb01a40af405186de05fc1b285dd00a20f5c4e2836f00a243fc4c58661097227bc871833b2036266a29dc99513de0d7c4b843d786ca05fc2ee81210cc212e4811812106de01445858b110972136c3ee87d70fb63cdc3ec86490cfa1a0417483d68853117405f87b501aa134c2678a9a86cb05fc25c842906ca26041d6c3e120410d9621484b902420d9433090ff20462b621b2c429097219dc29d84db0db61f643ed8f6d1e6e20841d68ae906ca04044f98b1a8a7710a409086610972408c593424784aa02f41af85bf048d10a60bf84b90cee10a429d863709b61b6c3ec87db0fba3db479b8c7f0fae1e64778864921fe26323ccc365020227cc4ee897c8c6f14ec214817f0cee18dc87f89948c6f0d8413c82f30db60c9c1658365072e11cc3de81010536484c4e7453b8a7618dc29d81210972198487f902315b91e5676886c51dfd18de25c84db0fba1f5c3ed8c7f0fb23db477884b909b61f647b68649214641ca29dd01d085305fc21489c10c6d10a621484b909b61f643ee87d70fb631fc7b680d521e214ea214cf190fb2035483d84290ab518de25c84df0fb23db47f590e30f2914ee1d6907b15c90f5e25c847f13e618dc80980330a2614ec1eb8569076a1e643fa503b817e436281ac2e920a504c608a81309fe705a47f9501982f602f4565500d88ba13643ec80d50f6a104c05f8a9a9fe702f48764feb8972198436a90f50b7e25ca7e6c5470af13cc617a811902b139866bb81bb1b2109c61388dd4962f146c0ca4a4987562722514c045209927a67ee837c84e309c46dd4805866e1e1c402493d8f161d1a448c019147d220630d8dba90ff44344cd481b8226476a3e1c129068a05ea3b4c1c522bd0dd61b883751b551ae67f18dd68d6f06440c783268d0b0f1c22983e28b9304a44f443b386be2bba1d6c66106be47ea1b1c11922490b3683988910f8507fe33086af03fe175420f82cc849b12cc7f94177897a0eb207cc4b30c92416a061c0c306de0d3433b86dd1279030e1b1824d05ca2924259888110fe0a8c1a6866106de19dc36e8a4f1e421f643ed881b01aa3db48f08f37145242b436a827909a61ae435b8dc7141205dc07c80c3018e172409287670ed21bcc34287f107661212126c24d069a0d8c1b7867706fe47ac3c8849102423f8426d89d505ea4032126c36f0cee1b74126827186ee378a126c67706de1b741b18dd505ea0934527887912b50936393824c81f309c407c8272939b27347df8f3090471f44411493d86d637ba472c03f1f9920b63c68fea8ebf02fc58b424d849a2612378c93d02f10d8e1b78677069a1b746f7836b054639844298fe1220e213479b8363026a046439f8d570ebe12b418382792032371c32486f109091d7e1a6875f1bdd0d8e73088531fc2441c47282791b8e06241b1882c91cb39844298fe1220e23941978de291cb23941b189a0a03300645f94ffd84a203ca378c0330de139de81e8b888de303dc13886f1020d1cfe17a873e94db05a4536487b8a423ef2397c72f02ed21e625c91e920411576128855c8bab12e42ea484386920d1456e4175824205d23d5c81910851dbe6dd8c5903a235da3a2c2e50e23095c1bf467b89720b6c81a43ed99e6323c06c8d2e8033006443d83ed0cf6006443c825723ca2e5c3248ba28cf71dbc00c81352032))) (q (q (ReplayFast.packedGroup 6 0x3df446491b710be32fc3ec90451165498e459926186b643aa7b0c5850a36168c7b0912e8f0716b43c1525f81b634da821c0db18511a1614986a288773104622830f18910f1e1e383ab08261a14821843aa4bb0cec84f525b89b649662479068a4af0bf43b552498b7a3d62589cb13028141661ea9058a1d30eac7464ac3a1be384255ec361094129a655e8a6915853cd68388f3480ab09e479682cf0cea0152158c12921d20ac2534cf210fb2411453448578d5e04a442b443d8b7a10f405f84988e130bcc384508b8d5e19ac1ad908a97e3492484c815882fb048405e8bf102f9127623f849c912b19c4255466f825e0a3c168466d9b12075c6af462d8cde19b431688950c553fae0918fea9eeb320463781bb18bd1ace08086b297e32fc47ba525586c20e62929c4b1091149469208c708ed704643b5471d82021c72927cd5f03a63622926c1d11abd492e15b917ea49301141de52478976308e0918c22a1af048c7f590d7156117262e490d70b8144f623a8a9c907311a441c43a189560af41d04f538a7a15a489e8f52a48b1f4c2e64c938066324a921c05b029602028cfc0f7233d48de2418df4a2df14f48b75047807a411a900c29702e547f67098e070cf23752843c3d50105404e12b9012a0e30d342b0443d8e62215439687b9017e16f421e4ad995b2058c7db49f3909a1ca435d8f3318e51ede3db872913e5415e6bd8d61037e310a810c48f02813e961a687cf065e415a7c0c3c708b610fa741c5cb210d2d9e128837c896712cc324866120e12d863308e828e2719243894b5f8d8a10ba5aac1251f012d26263830102bd2cfe1ea83ab08ca338c5488df095b302f40bcc35f02f128562a3857a9323408426e46b18aa22fc44214551869247f21b2ca150d622cfc12b855102322d845a48b550fb21f9423480d50f264094900874506fe2d9c16a84c715b202f40bd8ffd023e0d922a8c6b1167e095c4c882e30aa12c4e7fc8b128aa31ac459f81210aa22b625a4cf2116bd1ac65b086b1132212ec26d87d9208a2b6253cc4c320cd235622a92368d632d845af8b550d622d241d5847d08d205fc7338df08d630464262817f1f4a05cc53c80ad015e235409582fd02b9058635881609f9b14a47e647fd8322063416540058a82162c11c800489d33e5c7bc8f5309d21ff2253c49f094e151c1f8857aa2df06a489e8566a0c30b6c00c4fd38256044c7e950278f7a0e527cfc55f20c112860bf84a09ed304bc169816102ba01748b74f2399b2036462146f98df247e2565cf6901550ab60968832846b0c6411a82ad15953b56171819e84d309a412e8dba9d9f15ec2bc86711f3d3b2e7678f231d96177c7664ecf9d9e3b542f58ed8894304bc17e89eb1f720d8c25090269e1704641b182230531368e6d18f0aa48307540e48e18a47f00d484183b484f711941d5827a9f030bbc7c08274829305540a484aaa47b053401c86c0a24f146c893523b845a173291cc5bd08be1abc82f88131eb31ed47b68f59092e1b3a54fc46709b9099e40d84c705fe05fc08c83631f72462c1ce8a7f006e016c54f801f1566099a3bfc6bb02d20d5c3bf4fd18d5e3f4291bc5cb082610e4891509f8972427a411cfef06f919464118650a46b0bdc08c812f098e0a640af82d10336482a037c06f1f313d1e3388f46a467019c0da4f9182fe0d8c8c58ead015a3e428c5c1191fa70c047e9501f8f1a3fbc7ee8f6d091e407a65ec12d00fa3cea173c66105ce32f27f1c6590a461a92549c45509b22a4c3ec458d873e163235cc6b91fc60dd46e44f639ec61ff2271c05d080615fc043916f1fa604bc8c541ad83d207ac001800709c613b40d68fbc9f5b14747d6423b8b1208ea918c41f07b60ed27d6c48319263eb432a522f8906324c7d68650a45b0ad40d9522ba44e375c18483191b31420609784c52101489e184830f1b3548962c481eea44708bc0dc8065095548867b08fbca3ff0ff48ff4fa19f423c4290fc0dd19b148766dd8d1d01b633aa90cc013001a020290ac5e322e9484e2f09174a41f055c202808687730ee408652078d420ffc2bf42758c6609d23a3c7470eaa00160d4800503d947fe293857c9fbf12fc7ef4d33898a34cc00f807d0811416603a90589187129c24f88c2a2130eac7338c4c953f057454f8158905b0d34822882c8c6f37bc8848dc6877318dc1dc51f981ee041a8fac1bf03a239128f9c3cf081947ae00d8011016147a612b825b15f1479e2f385ed1e194796212912c834b0abc0d2510b9e3e408688580f09f0f3e1c81051e3a3c63a742f28e96a3c717a42f38ef8a3c3054404051dd8e6a3c428edc0a10401474e24d8848a3a312e426f51c98f6a3db421e48978c92225a8ddc5910655469e26386a6a177074c893503b80a608ac0d450219ac235940ee8d6e9f0f3e1c0e981cf1ba13e1e6d981d71b510ac633582b082133e1c0844e8386963a0a7bac4712391124e2348f750b8110d62498435082110f621f843d092e42ea7f3c45d2076408224cc17b02f2126424d84d109a611047f386d6a1fb414c87e87d92219465615b81b094b7008c287842507ba0ed24aeca5b232a257252dc2db14b643fc52a5195a32a21e41365195969a295c434901d14a94586183836c911b223414e4a5ba41a298452d864914d1296e5308a630966296c79c8a5ca28b) (ReplayFast.packedGroup 6 0x526235847317b1018e1c38181070e0dac1b48279070e0da41b58063025e05b419680a111e63d748df815e80c70e1c1b5836905660ae40c08149065a018c05080cc9173119465b48af88ca1fe23b0c0150ec11d362e9825f0e991bf601381930dfa01ea2dbc58b047216da455c67106d516de8af85b703d91d7e05e875e9153094482280bd18e9228e45188bf117200740db88dd08ea22bc2818507074e006c27f84f7002e033422790010b721f647b690a11181228e45c801d036e237423a88af096e11441d3801b002e13643ec8a931156033481990e3089e228c454860d06c22602549c8b9036e007446e8475115e12dc22884d90fb200741d3801b002e41c4066905094db12e486490a093d33dbc85041b7836e23ee00d8017019922ee45d88fb04aa22aa45dc25d04a222ea4e0c50f0a72200485b856892fb183486f495d869a407a493c0331f592496015810c9247257453148b1806a22c2489c4c1240923ce05091cc91d3146491845b1841616c2461c51d1925170e0bf88c2836f06dc00e4215842a443a062c5c30189239e0918f2491bb2a6c00e48cb897640e2464cdbb1baa070c6c848c788d2442a462c7070e1603543ef910c8e5f0974397837d092225f2459c169065e27a2458c521209e065a433c46508e21692112c225012a462241ac7ff10063de47af918900063ef2384ce2b039a385a36bd0570e121b5c6af4709838a070c7ba46d7839e35fa2e8c51d245d12764e089d108d626fa245cdf9084a37c221fc51b225d10d670184350bc6179c70044359b6a177c6d943d387aa0f4a1cdce111bfe1784706434f9bd237ac2f08de4841313d483541eb844e162c18781ea83ff0d2c7e840cf86be400a058c49d1285014677c8eff0bbe3c0200ec4350a0e0d3c33b84f70cb6174402881ff0036005c067843f0162005c00d80cf0a0e0d3c33b84f70cb6174402884b9003a07fc1d28709073648443ee8ff9041224bc43388dd017e48142418d1084130d3c2e8801d0a0e19dc27b865b00a21c2432490ff119502c600e834f03fe19dc27b8011003604641b182fd0162472c104832b0676424c2454435886a1746245834e886b0d3c33b81ff0036005c16d80cf017e1b7468e401d803a07fc47488e71fda22a21cdc91d118e217441a8912869f10d42e8834f11f20074473839b0d5e07fc458833b06c222e446980cb025219ac84b86d69163174421a81ff0a06006c27f8017019e02fc45c85db06be34ea21ac5d103fe172c45c439b8ba2250a1a7c5d1069e07fc1cd8943069a1abc8db843510c10e6e4698129069a250c357839a905f07740eb8c5c8ba30d3c0ff85d108ba140c28384ff09ee22c441788c0916302fc22e86af21261374857882f069a1f643da88b11aaa22ac451902b115d22c622e882f116110e620984391eb21b3c3ec848f09b121be3f2902501dd174623c80170036033c0ff850309fe174405f845d18da3502432c4c3081920be06587b78b960d7c87e4179819605e23d7c7d91eda473a21ec7db197d0d3e0ff893b1fce172c45f401d869e007449d843d03fe05a43d788651ffe0d4c45f47af88ba24b489f87e506c63ee481280a500d23a2a337c47f095e2a4a24ec649125110fe05f8d1a887b127421e843f03fd16f612e837e893b007421e893b03fe24b479087d91eda1aec1a19123117d122e00c8916887f46f4429872514d910f600e88fd069f20bc0ff401da1c60072111c4af1e7102266eb92271b7d007600e8861011223e40ff80110036005c06780bf14da0d3c39888d310aa088c21e89372056020c2de890a887b02fc35d843e886b04841cdd00311710d460b482c2869f19ac090835702d21aec83d87290e62215436b843523861274494422386ae1b6487187af126d00761a8834f073604640bf8303060e007428382a30506449414c829d04461a441ce439b86a205fc1818307003a141c1a782a30506131c21e84a90d523c2c1b6839a887b0d440bf918a86a30d3c04481ff11f2117435d866b06a223d42579008869f02241a791b711890d3e18184c70022005c21e86d909160d3c097867120563d6c1678085051e057a1a7c4ff002e21bc0dc88d303fe006c00b80cf069e02fc22e8d311a46414c0e481c318e9122e21e866f11a60cec0ff86bb118e104c22e8169017e1edc806848b082119be36c8303098e004427f8017025e19c48158f5b010a06d4337815e887b07fc459893711a6117c464833b087922ce0ff88b31192471c84948c98606140c28384ff09ee04bc338913105a522ce19d909303fd21d60ed81c91c8910fe22f843e8b7b01d461b443f8e62215439687b90b7a0d5c865843e8113438c0448861236e4712044c1ff01120d0c35a812102d2400c7ff88b890bf427470347af8d7616f43694089811203543ec89431e4224ba0ffc1ff11e6232442f88750f5e22ca43ac8c910be07fc47982e310e92486429891f8e4a2ac2488d0450fb123264908927119224940ff83d711e523264938911236e2322488c91f095e498a0ffc92712460b549328925123e24844888649097207fa491c92124ca249402884b924ce04040b9891112461abc33091eb08d2098477a90089247248493289251222247c324850709ee196c28189230b5e119c2ce84791df9499e9328925123e2484389c4b90e254996493891f1242)) (q (ReplayFast.packedGroup 6 0xa0e13f8328841339846dd41ab8a8e15f20acc4f10f4d053e027819e81fb03f43368d7e81fb03f46e881bd1add03f60e081cb1ac903ee0ae812b22c5013e1c0804f0732098407d836101fa053c0b486bb15b2438c501414f93ee288c05e85bf08e62b0c68e40fd84c20e04027839901f60d845128261140a3fcc06a87d914823c7c52540fb81f6013c13080fd1cea02f468e40fd8702013c6ea80fb073219ac19d80bd0b820db468e873122f221546c886d5054e08e46e383251b4903ee4fa90330fb2280c78f89fc817711cc4498f18809f02ec0278389202e451c02740bb809e03ec05d8307228d03ee027914b040a337c1018d6722721ce43bc83811b9209841b7814e81770814101838106de02ec6b2916519b902ee1028203040e013c13080bb19ce335428d81950e7203ec151914a8177013c8a3804f07120e0405d8f2d229502ee0f982050406081c027838104c236548a582a301763d7407d8739227235c46818d7301ba03642ef8d6d187a138c6b740fb86de1de407e404f809e0e24130836f1bae03ec1838159040e080c1028de91ad218fc6704159860e375c09a8d9b064e09e40ac8ce10356312c8b58d8304121b0468782371055082601c81728357024406c80e71a1e37948bc90df1b0616dc6f54159841e084c6b48de90a363d040ca40fb87120e04027826101f637a40ac8ce1041e08146b4851b032a1ce43c387790712372c6eb813506de13ac19886c50112486c6f6828f0c760bb46a782a302720a0c6258015001e02020acc38901f637a46eb836f014a06ac10e8d9b012248046f686c502b205ca0d5c36f04c20e24027813501f637a41c08dcb040635a489387330e723e5c3bc81ab0bb208046f5850124360bb4151892110160a0c6c1876122a2343a0d5d2190142343c06c8c4a82b337a46eb821d1b360a2c04483330e32489207dc389070209841088213040e35a467091390e721de43c381730712372c6eb836f0662022407d92170506053e15180fda4360bb2027c389070209841b7804f0422084c10380fd1b9635a467091390e721de43c382f105d619dc151814f0f5a19dc6eb81590112445c1478209203d05660808333059a28820a7ccc11bad03f61c483812296053c8a380558e6e0152027c04f229603f40a74055825e01520a7c35f129903f61c484a081770d7c502404f809e0e241c0826106de372c1758773017603f4250895681fb09841c4804f06de0e046e582eb0ee602ec3ba87351bd2375c07e84510bd60d3c6f385d7152615147d784e50af6130c3458ded20ce1b14097895a81fb02ec6f2814f01fa37aa0a7c9e30bbe379c0a782290806131c3458f68829f04bc3df8f3b0afd03f686f8d0f01fa360c8ad8c4b01b210fc670820f1ad103f67cb84e900a6053a05dcf9706ca27d42df8deb22fe360c07e8de521be343c05d84e9029f06ac6cd853704bd03f62358a0e809f0e24151914b1bd20aac027903d12a1013e155838107120a8c8a58dcb04c2013c6f5917f1012360c1538dbf0506445c00a800f01fa1c82027c3811b96375c1518261124241446c1804f029e353c0ac91631ad21d8428d80311f42343a0acc20f06c5053e145828f222e05140a78d691bda13d431e84ab0a36065436284a70e7a379c37b8800809f0564625828b051e445c0278d691bda13d427e86fd0d8a0f547b0857b0bbe379a828d16b0366056427e911692430a8c6df82a71b0646844058de70112177c51242ab84c20aac49089e3929a16fc4ab49218712278a155c38107120a8c8a58dcb1bd645fc6c182ab1242278e1b1820506552486130894d12ae24844f1504f88e617e281cc2c522d9407e6e58de70cf237b280bd14d064d0e3e2df838e901313f44044813a08a16fc40985f49c330d7c5014d958a9e1d32044c089245638641858d949ceb0d9450984730b7e2b0e5618dfe871f390c82f438187020e3c179914b1bdd38ae14381728c7f3d048934281850218fa712ce2b03aa076c7124e2b9cea07447154e8381823a0a54ad0db08ce2a52806c7d91e3d21be437913e9e2f3c5c090908c8f231e343c889139eda3f8492d48e79ff2239c0808912a01317842f48db4929f0b844a782e305ae264a7eec16906823f741bd40d780b2111406b50038bbe45d27f6c519005e0ed2618cfed01c603ac6184fed988603846834fd19b62313c0728ce285c30b844a9894f12b10b867e88a0d05c228d27e8c2d9129e285a7d6c51503b23c427d5c58b047207b27adc091037e16da7accbe50756303a79cc6af215d1bbe29485788917122c67145498dde152425784b513a53aae29e8f629c3348ac6de43199d8a3aac18c8e6498e338646384235846a36423a5c74b0d8d1c860ae872102b13c9600780849c3338647264f0b84ae282270cc1d91c313bf628d92210b493bd628d912b0fc53a2e18387e09c2f0fdc84c44fb89f620f22c0c4030b01380e2f18585084a16926aac2bf1f55350628f8fbc854b467c15281e88ec71d3c3b1919e9a7707242db4d31844e455a691c03b23c1344601e91ac992714540e0853d0ad131d61ea80868ed308b43b44c6d856e45aa62ec03700ba464a5edc60704d524f649e85cc953714e401381d907be43ea549c4f109e6174a4c0c09d1eb92306237847317b5124e2578492917f12c480b42b9a12a1f62159c9111e41) (ReplayFast.packedGroup 6 0x1fee67b91e503ae3ad4043879982a205340b945a19ad20e1406e846f1a6e378c0318aff06be3b1221fc3c119ee0e1423e8ed11ad223021e0ccf7195a36fc1e08edd0c3218f21e0c5dd195a039c768861f0c1a3b7c1e0843108ed0f062c28ed70a72143c65683850b423b241e08e33059a10fc7b091290e661cf488e87d30faa1f642e685670c873db43cc45a18b0a14e42878023084a0f7452d89050f3e163440387fb0b4215a42b2866103c2190c2ea4387812202341c38e649bdb039c6564dbf995a33dc23e863c9ad3108c2108edd208e3b22449c423084a3b441fb8ec890eb3b7c7ad8e508c7b039c768443799ee03a4768439787aa11da1c3c9631a6d0e1631e8875070e3a041c28d69086e0dac0978e19112609446f54385870e0e141b08ec5072e0be41af8dea870b0e1c6f1817f070a3b146df8cd506b237ae586801916410e161c38de302fe0cec1c28ded1b7f36fc2bb84c31bd634dc8f780d30d8241ba6f6ccd51a9e0b744484387870e10dc6f180631a6e02f41c38d69086e37b40978b0d00322c8470cc8ab05f6131c13c87789bdb0dac21b49df888a3d0a43ac63d10ea277c7408bf584a62f2412a8af6886f3b141a6843693bf09ac43acde302fe0e1c7408bf51d0236fc2618deb1a6e47bc3608cad10ea3b141cb8e1905f207148bc8e5090eb0cec1b0838522f221d45258a0313be284a6f5ce811bd63b141cb82f91dd937ae19d8361070a3e24728822b0386280a1c3cde304960e1c80e8eec9bd319647b84dbf9b7e021c6568dd780e6375a6f3c0370d8136fe04389551b7e32b25fbcb0d160a0eac58c463d8c7a2fda6f0c0bd22ed29264df8a49137122464488a4c99ab2d4c00c8b6291272ecc00c8bca8c7b18f444984811d8a0db481582f91d6a378c0bf8de1070d224e2408d9b02d2378c0bf83871a9e33548cd8b210e521cc435d877d10aa224a6f0c087195a076c4aa8dd780ea28ea6dfc0771371366e5c580191741360e738835499ab41845c58b4d137d2fd666a801917e933565fd8255161930de0728cac96eb0d341ab8b748c7b2fdc66a85971bc630dc740863d1b0605bc67b4d8381d2036c0728ed11a6e32b423e90df08063b7c2f38ed68c7b2e7c60d87cf0c7933565fb8edd19aa378c61b816f1b0536560b488d8986f092c61b4d8399ee086c74080db01ca34dc4798cac99ab33545344d698302378a6b3cf7f1a61353e4df801913a5339e2f6850f22dd335655f859d15592fde1b48bf69983071470f4cbb86b6156209dc35f02f2172c09d4c3789020e1a5fcc255049e292a4efc25506b22fe21c5cac113be214c3928ff314c50e161c2838a97a3280c12a8a4a872345241cc438587220e145e84bf9870e36aa1c5cdc91d6a0e2c7584bf789023b125facc1904aa2c82408c07500e628aa1c8c3911d891db6427876d10210ba6174804e97e7172c22c80c121b92f5e13086d9072d2ec613091c097131d942e284ee96cf09445024455868222ca21cc455087127062ef89c085630d741584b558a8248ea2e8c0330ba12d462879002929f0dbc4a74a418bca29025a7c0271f592c2e2128fec91d300a44744ac380c24652420c515217503260208840818b03240624aa387aa4422520c23f22e127ce1ab89f2944b41e479180df208527c606d8c3693c72d5418f463f8b9618fa2e7c5cf03ea1652221c4430955169640385a4894f0e9c25349bda1c626924abc073188d1eb63d6909485db0d1c176492184a23c2a48fc07305c60502328c67105ee1aa2258c4490039114e2ce8650878f12c422983c68ee71dcc14d41af83ea07cc285801f0cea06ba449c321044e1b4a41fc6410445046e08d819b05311d863b082d2905715dc1d4883e902b0d2c5b3481388d211745a7480f8aee20fa405c2e313e11f162bb84c3107d1efe1a589728f5b08cc83847a786de44523bcc76105a11dce81782988ec312ac16292328e6f41742fc4721a2460964426471984f2206c7d9801e8dfb3ecc09946d5806a3bf2340cd4d1bb2120c6f046739af636cc0e68c428cdb0b1441e465188ce17d231fc0c11f0118f641d901a859f19cc167462d9c1a084c67545db902a417a2ecc2551025175e396870b01dd0e4e904847880ab0bf41b08054870f0e4c74083871d890e4e1c58392892312e424845bd8f9e1f643e286808b6f0d0c19782e68b270bec33891a68ac303946d445018cc240d21c8c3911bad0e4e1c98e7a89eb3dbc26e44eb8b823e9c34044e5897219841af89ee89c714a429986a889c3164c2a685da894f113c00e43818dd61d3c912434f8c5a1a92199c34f070205fc1c084a716a20ccc5c48a5917ee198440780bd1615129e1998e7687030ccc5c4835702d22fcc7ff89bc86670d3c1998bf717e60e0487f8abd16a10e065f9833317ee26f41c0855a86670ccc1a744a186be16fc2b0433397e60ccc3ec84db09ba12dc2288bd7154611cc5fa43339eda40cc5a882ff06660d841cc8b0b17f21b644ee8bf486672fcc1998bb102fe26f425d84db0fb2411458544918d023ec42de438186be2c2a1a7cbb106672fe41998b0a85cf1abc17384bb1976136c4f787d90fb6199c3348f6d18fe1b4c80d85170b0a1942199c34b17e60bc682287d924b6136c4298491123d0bb679f82d909c10bae0e08c6e859b32b471981d91dad0aae1d384470039))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb617187ec81af143c06b48358a3620d20d7c18f035d03ee39f80fa84cf495c1334cbb826a416219fc34d067d244e16d8ba8910f06d4165475ba07a2d8a190cf6d19750c7e1a0845502d21ad42578f21110e1d6c3ec87db0c8e03543bd8c7f18e64514190831f0d9604948c68224908b11745d7437d9076244c422433f92ba0df219ec33d067e2b5a4f1c25713c538a62418dae9c33195c85e475b8eb62ae2653c46f08d22eaa408c0d50b822bb23fbc1dd0386362203bc7f7102201da617ccf31c323a824c4cca713121a924f8c9f1185d38662128e8c9c07070463d4ded9aae48dc7094d2d80ea34b225fc4bf00ea119483f4dbf8ce204bc17d82d09a8f351c06d8ea49b5b475c8a7884096832cec16e8a2c8fdb04d43f682dd168133866218db303b2358266ecdad19c203946254561988e158466e495785c6255a6b4c2fb2081359e0618a8c93af030c4eb4d378b3a406a67bcc431b5e0f746d949a98cd642fc8e7407780ee26a2654c7ed05c131c6822878d102915f61ea857c888b163c2228fe487930aec1e44c6188b211a45dd44b1874e12c261bc18102e5305e2348a2c954314a455091a0886f100c21b4aa18a96459c0338aa0981b00ec02e88752102021257fc60515fd1e863d08daa97db0f5423e4b679d86018c6ef4aff8a8a277a419c05b1065201e9078695a486151a343c6870d2a201a565c68f0d42490c403d063100d2a860328ece94bb0a5c3524a5b8986021a0a4c471029128ce51992511c8d28ce51981bf248238a2519cc61037a32521c6c291071a05ca4becc7112fa07040e68c6092fb38bc65481bf1c9924f6237845b17dd0f1e6028bed182e0f1c606490581ee1baa461c153028e12aa460c8c1049e47a2460cb6714651a1634286aa916314a47d748939ece230a3d0c7a11a1921d601d9186908304cc1684807810a021c26382ac8ff73de400247f79022254a3d0c0df18910e8602e803707411c1611691428c8b05446ef43bf87aa0efa31ed0f722a917fe2a0893d22bd17560cb8ec68b6b1514303825e89d3483c274414f84d60e340a745a1805a3d92274c403078208a4043868f055907e6909803503f20ed221fc0911ace02aa21bc03b241506a621883968003145429e8c930fe61fd47cb87350352000478843c9857a12aa1d0d243010a0fbc20083a0878300dc8c9438788d223021c2c3ab14b90906110853d0ad21f543a34047808e05bc6f140d78bbe454a023c0d71d92011c6888240808f32b467b83c901ae3b241c28047048214b41088f82870b33dc6568241079238cc67b843f1959090606b8ec907820f5412083fb07ee00f488d8f7b1dae3b7476885eb19ee38cc1668e5101ba34dc41e91790d8204bc16242cd8382324c87b912684833b7406b8ec919ee0f047bd82408593011c7b84241995a0f247198cad07aa37b476883f51dae0b3406c8d3712fa3b7c2ef912881af0f0412083d5059213a467b8e8101ae3b7421b84031dae144c228802f073e0e142d08e65030e024406d8d37070e3b7c2f3858b0a7234c43a787f71ece1fac8aa8565076e199c0ee86450ba91686297803b04163e0a21bc4371d01035e1ea88930a322c2c3cf80e90b66036c4038ed1012234dc06b8e6489d30b2412084e91dba14bc108919689d30b2412083c107aa33dc44984e91da2100c76b8b0b0f3e201c28c85b316a2023476f897d1a6d13a6585879f100e14642d992130122023476f8e651a6e080c7aa42c9848233dc1e083d51c6614842d08edd05923a040748ed108063b5c42081d30e7a1f5406d91551a6e3b7c1c3c5ff21bd0b2667b83c10482168476e83871c6614841ea85b308423b4430c840308023b5c2da8e6509d23b7c31e80590592075c0e08eb51ca220f40d882bb05890b262c581970e663e5c7bc800503da394411e883d22f23b1416482c48c7b3b7c2908cf7005e34dc7e283c289d325f48ad8d371ca207042748733032d16ce01787fa8b4338cc290802f07aa420c58540d78806035c76b8b511dbd090667b8cad04820f260728e80848333dc1e482410b4218647354241879232b467b802f07820f5476e842516161e8438282408b4318f4656424181b202ac69b80e701223b446f18e6512fa018c3de82031dbe3b14728824114b90f266568cf707820f5471983c91dba10fe0738ed1070e10fc76b8b4f0e663de406c8d3712fa258c6f18edf1cca018c2c58ec5047a07b221fc6190a4616cc73280d908f234dc22286fb10e90f267198cad084a22c416681bf1ca2036437d8d36878310fc52d843f07823a0467b85a1120a0f2467b843f07823a0455087330e763de438180e91da217fc76f80db1a6e2bfc0538d3115952bfe01780db1a6e02ac0488acb91e63992550ce330a4200bc7de43c999ee10fc1e083c91d02168692f803b08ef016404243c9920a168467b83c1087e01a41c28e33043e3b742128e81154212dc2ee8ed10a3211dc06d9001086234dc3ee84452202415476f85570b0a380c1f3912d0ffe0f241279244920b168423e8ed08b4333dc1e080e91d0110fe1e08e81186e33da1e0c3c10b42411c76483c119ee10fc2d086191da235a43098ed7070e00bc1ec85130ff72b2c1da45a1887e17741e08cf71dba1684768861f0c1a11dc76b8edf0b0a241471987fb14b7426476449058076021402f8059089d) (ReplayFast.packedGroup 6 0x48c012867706de08341ae826113c2366c1a7820d0cee048c012836f02920d7413089e1090241cc42887b9073a0d6c6f5801917b218fc1b18fb90b862fbc05691cd1a490d765b48bfa86b7048c33b82df06c208346cd920d069f20846a7420d8cee497416f41498cee048c01285dd0292285c36d804f134a157c1068b5d069e11f41c3857f1df10d3e90681228293177433b834f08fa1b6c027855f0afe052477c434f8bba048c01286770db60b7c027833b241a083433b8d4f093a12e463d42e98b3a11ac1ad82550b7e19ac2ed42ad86b62fca09bc2550b7e114a091c123026e32d45b2413782460ab417486af15ae0d7c05e82ff131e2634398885513ba0d9413080bd06be263439888550e5a1c2c3958ff920aa048446688d111a6233c33b8025173240543698b5b091e125c33486670b8a0d3c5a98b4708ca01d41f38fdf07c6144c09b909a85d3048c156802506de0d7425d84db0fba415417483650db22f5c19d89ef0cba125c7ca8395159e11bc03a8ad107c60eac56a43958976244426d42e98976136c3ed8c7f05d2228444f90e315a234dc198878515aa0e548a5807301763b2405a80b90763041408186ea872b1abc25d84db21c61f6c63f87b30fb203547ff898d09a205940b380b907610d761ca836505fe0d721cac025176205fc4b884e513150d764b882e988e61abc27a8fb682470ba409182ad128624fc7c889d510da293a091c35d05d2048c58c90d7148d048e357866b02460e4c7958a02872712d4332435d85d20ab4012835d176205fc1c9435d85d20ab417f835d12fe26fc4e8838f0ab10e4e80388530e4a17044bf438f84aa0e3a174c86905d10e4645f8e33111d0ba615682ff07220ba217fc02502fe0bfc1b1918b24ae3f4c5d880ad025a06dc00f4391855a00941c88bb102fe0e4a1c8c1b7072205fc17f83632316495c1ca43b188ce1674365842706620ec486243959fa602b47c6439382521ea424786af21463cac234897887231274851404f804a013c1ce435987da27c406f80e519a50ba64e789c50926261216fc02507210ab617482df16c60ab44e98123183a1abc3358f2b16410b7e1748661055a0b7c5b2898f0d5e048446d42df804a0ba4156835906ba12cc16f895486db466c4c3817a86b30064586835911ce1702174c2e9055a152426d87d91dbe21a473a42e985b60db401282e90db609841ca833b0ab50ba6012839d05d237521b6c2ad0a92198429d82ad10d6497416d802506da45241ca436d804a0e746ea82df009d0ab61b180ad1f72495c08c82ff02fe00941568261009e083c60186db22d60a848e5881b245213dc5498d2124120e4c6998bdf1c6a3ae40de8e52855b05fc77b836d02fe00941ce86db1dee0cec7dc8069023229fc1b180ad24ae170c17f881b1a42285400f8cbd055a349425683c711221db45b18c1d17fa2c845f3908b18111db6330876d16a62b5c5f98b5a8edb285c839884f0fae0b7c0bb876d16090f1e4098b57162a2c741e34813a1fe204c65acb5915bb139456e4813902631ee26c91f70fb1300e012820f01f6458c2628e7a8e9716743a5910496af2d5c56dc4e515b52c76357866b02523df458e4ac79b2a466a473c8e70e5528561d3801d11f63492505c473158d276e71c8ebb03aa33224d2c02524a9261e05e8ae692a3394450a439187220e523adcd911aee06f46ea45c9839635ea17fc0af022e4492012c2ff004a0bf417985c9142640f451145c9a1c6282c434895085ff0bfc17985c9130e438c3ad498785fa438c4ed8d4e8b930bcc17e802505aa17244d08ba109822cd4332d0b91845172684289a5130e19942e4897296bb27542de89a694332da46014a1780322ffa508ce691d5d276e83d81211e9527266708f0b187a077c6b74995849e096c58f49939a92071c6a9495b9326256c8fa8cc09327256c63581bb18f5256e64791f51c4d256625a8488804b0bfc4ad83610676009416a88911bd60bf4259876d10d912ce4e989d5096627223b6c76d12b1256e17f82f3004a0ca413782d51bd60d7c0d18f2312b32d8c2598b5c90db2c8c86b8b6483472ffc00c8c1c804b0bcc16a8025034621b450c81211e4a2d62436c869034700940d182fd1329068e01282d510da0c0c4c281a312b521b617e886ba1fe276a012c2ff00491396822900c804b13944c9830705aa0dbc4ac89f510da21ac50b80bd220e283c65a871f0fb63c5c012806b18fe2844269816702ca431c3644f2588d246e24c9c86909c9256616a908489cb0b5417e895912e213944c949599e4a43fc4ac4f25a1fe1db44c14f2382520d7484790068347068c15847719fd60d6c3b885588edb04a43b690069e1733840e981d118a13b7e8228ada9da3312462b86c518a53b2625d81211ff632fa762d04515d93ac68228aea94f71ea41b246638f5229ea32fc6630cbe1632749cff512d939ee00a8f24869f11d41a74e778942295a73ac7a9132539c613c836105e63cb47eb90270ee50d3e36c8ab30aee0d3a735c19103161dca325c3af0c964242732c64d2161398612d8e60911b1964150427d84fa2232167c0c1059d398612a89f89ca31a2c8314e4d8afe13147e64e478bbe3a4a3dbcdbb01ca33aa05dc07304b602ea167c45d0f6d08ce11980ee84fb09f41674e338c8204041504e2f88ae4922000c1c10001)) (q (ReplayFast.packedGroup 6 0x1f6c79b84850d5e31fc3638519073e4364019805504da1f641a68f35212a41147e189ef0b0a02d405c81650cd2199c4418f9882fb01540c0407980e212bc26d87dd1ff201541368ed5027d01561b7911100e212bc03c80cf02fe05f45408e7100aa3cdc21e896482ff033c906817e833f12bc3a5417f80e205fc0cf90e504ce033c03884af1ce20df453486430f75067e13380710ab60d7c1be417f819e0bcc038867115661b340678071095e05fc8718cbf1e3a1f6c79b8e7114ad05fe0678071203a16f44b040cf819e079c03840cf80e23c843ec904514a901e6067807100f2135c3ec8f6d14d227748038a54819f033c03884af00f2135c22987da819f01e403884d70fb212848718a5680f301e4067867702fe01c4257900121fe3a4c3ed845312bd01e6067807900e1033e1ea80cf02fe0ab436c819f010e3e1462c42ad82fe099e03884af12da32fc87187db0cc6114c546417f819e01c480087d9208a0df41ea86d906062fc41c28df4819f01c40678101023225ac03a8ec8819f033c5628071095e2abc23083ab0446136432087dd20aa05fc4b584c7060641920bfc07110d2438c1b28a87151505f68718070819f0dbc5b48aae80e305f45448071207a29da038c17d15120e2c038826d02fa2a244f98c7f019e0bec263812f02322d2407d86411faa29a207dc2a123321942038c17d151203ec0bf8969169a40f4560807114ed03ee1338a7701f60be44b4426781f601c407d878912d103ee17e836302fa03ec5608019155903ee08c8a7f098e03ec27191a482fb2264172896902fa0d8453b8a630cd60d8c7dc85c3155a02946908a6900320ab41748ac1156a2afc692826686c30b944b48abd02fb0b944b4817d1582131c180811906c229dc097867104f23b8425582d10aa645b21b0c85714d10b961728a7705f340cc38d8387096a308c0cf42e5826a033c80e826c819f0dbc534826d12d2067c3938ac105ca29dc0c080ce85cb0b8c3578121056240cc176871b038a050425a838680af1abc25a847f05b20ac44d490111f9e42bc02b8543020604140b384cd207509a679b864112b105f6531826d105a0b940cf40cf92d201c413680cf05f22a92067c07104da0d341c3826905ee19c4387864114c6130c35789690242033c5588ab5105605f217cc07514c622a42328aac84d309b455f86df04d101c61b7807112d20be45448361157e360c53143618db240ac65d8aa485f30dbc03882f912d20e1c25a8361073229a436c8abf14c6277442684539e6e39c21f6d00515710f1e1978fdc873b1904362873682c72e640b18498871f117425d91c91ed50e1e55b838714ea0e2681987d91e3e0cca1c3c38712ce12ec1c484da870f12941c38abb098e0bec13c81191c963b8414c8659232d0e263ec904514c10e1e55384b90cc227bc53442ff84960bfc191437d9246299a1b6c06707910d7666481bf1ca90d4e8f18ea31e1217c4780434f869e3a3c74c85e11d350d3e1a785eb0bca3a7a1a7ce471d210c8e70d85e90bde3c1217fc5e70be23bea13acda903be311a130c6af0eb9091e357837d0d8d05f639487311e6e215492c848482933d3464e4123857e0a6a012c99517a100260048275127e250c0a48c1d0246009459180bd069e3e445d189d502d20d4c4c6824717d201d40be8c1b04c21b644c48322848f40ac60d873110aa1cb43ac8355048e2e8c0f2836106550b7e057894084eb0bfc16f81350012048c012827504c21b6481589891bae021c1918bf719710c8e0438c8f1972093c5238a3f075628ea13ac34f05be0484004812305461abc240836d0e521cac398877d18fe3fe442a90690da6123c24a86690cce0d745868ae7116e22d458f8b190b3a05a456385bb1cca1b1c20b84ef0fe21d943aa81ed064609d407b813d00e6280a1aec00905be0d3c24086af02420db439888550da616e4396870b026a02f406789dd180e2fec90491ef06ba2f9423e8f5921820ef403a88b886bb2a742288bf91d6e292a17fc2df024200240a48b21017a0d3c5d086b502d20d4c46b872b0e5a1cc482a870b10aa3cac0678ad90da6123c24b8495181230642dc8bfd09aa44f45f3807508ca0f8c20e80ee85bf0b7c0048123004a0d3c17f89a112fe26fc1ae89d104c21b64815898914923a345f5895486bb0e3c1aa42df8012052409189d302fe304459080bd05be2ff41b181191f721cfc69084c5149a2f9c733824f0756349c1c48d3e809f1394594400980120d3c8718b8f09ca2bb2004c35d197e1f7482a87d91eda12ec027834f024600941b790e3208a2b8c572846900122ba48158bd715c20cec03a83ab211241a2004ccbf0fb2411487188a5114e1f6c63f8d3706621e1c00489f686bb013c1a782ff21c625cc272899a86b712bc33d400980e602ec76480b9016a04140818008841b02f423988c51415013e0a4804f041a0d3e80e8122841b083465f404f8292048c0278261069e26f40bf81190e7e12b426d820d8fb2438c758404f8292048c09880250db606dc10682df1d5a26941ce804f137a04bc1b181191f7202b41078a7f1b5a0afc3ad434f824600944f0820d82fe260c27289c2829305241068a16829308340a486770cc21abc0bf8d4f202a37aa106c2db0293048c012836f0292083450b84b9143209844f084db0fb2438c762420d8292) (ReplayFast.packedGroup 6 0xe961818056809b2ed45b48bce802300440264399a1a601321c5c9e500990e1e2e7804c835f06bc02642b985720132156c2ad00990e16316804c86fb1d34026427384e601320fec1fd00990d8e3e0804c86c348d402642b19d5a0132108c2110099066e0cd804c841f083c026421384260132057c0af0099082e105804c8407080c0264207840e0132102c205009907d60fa804c83ef07dc02640ad815a0132129c5ab0099087e10f804c842f16b4026419d833a01320f9c217009905060f9804c823706440c5811906020a6202bc0091792046c4e8805705c6292a02bcbc90236274402b8b9f0242094c54c4057823627440908bc9126224d460d86af06c20d9416c82b105da430c7fc8c0f096a015c0e2814086c3306c08d89d1009a09e45e487a3181e07cc44b8c190ce20bdc58f86df023601344998181017a3ab468e8f5d05c9046e5e4811b06ca0d34819878d2026292a08dc11b173e2f2460d8bf51f49046e17a8119009a04bc13c8e4b0532046c5fd86df0032306433884c716921a1c34243039636139419942fd88b22fcc24b8e8285f3152c37742f39d6619e476942e99f2e1fea03dc13903aa46a403d42d38ce204cc16942df8d5e1aec5d1401180220b7a172c011108106be00881ae8573004438c42ad80221bf2155c0111fe109ce008878282c300440b04133802204ca136c0111fb10446008811084cf0044285401f8022007a11ac9db043b08740eb81d9194908768188e2c84370064608421987aa15ea0dbc4c70d51067e6f782351b8d05fe1a683b282fb1a4c36e40bf9ea20132058c2190099020e05f85d705850076008818f1591006e00486dc8023004400e80090036020c48188fd11ea23bc324822311d606dc0be913c8107228c00e83a5074e02c4041892f123a094447d844f09623494855860d21d2243a041c083003612e426d87d91eda0d2c839417d8b72006c5368469003502c628184ff0ba6006c04184b90556114426c87d91eda02c45b0894681630044004801b010612e4155845109b21f647b686e309ee140c2d785070cb622ec05881ff125502c625c82ab08a213643ec8f6d074a19247798f0f016207fc48c40b1894e02cc1558451084a2642041c01b002224b44a4891b095e020c4a2910502fe1f62041c01b002224b4257891b1292007423484db0fb21f947b690250106129c89e80b3121a1fe443e40838b721abc1a586d2803700440048929127602c447c850709ee196c48b801b114609440be80830dba00741d28ef3083e0eac7818475121505f600880090a0e13dc32d819f02fa3a920cfc0110db9020e00880090a0e13dc32d86dd1e1d006e48b8011127602c44a180090a0e13dc32d8503126e16bc3718ff6802f351c68040118436245c0cf821b001206dc10e890b0036004400b808304ce0604881426791f201d423282670c42228c12881811885099e1558cc30c16228c1288c86843706dc10e8009043623ac0cf80750036004400b8083074a06048da8c4c8437086c0cf421d803a0e943e2421b89760d3477891b110a61b4c2dc82ab094e114405982b909bd067e00d886110ba1394451418987b232ca0bfcf6d03fd05f630c8601055503ee7be8364819f086c026401b898e00741d28011074e006c00b8301023206dc06688dd101e34942278605226602147ce400980120132062cb7116d60eac5b64079843a0132038c65909c60a8202ac0df01d646ca026c38703120154136834d00e212bc26d87d91eda05fc36886670cd2125c7e0816502ce438c0be888b11121ea453580fb212a02cc3ee90550fb631fc79b8f350b72033c53482f714b2258403c819f150a03143268485009a1b1a0cfc071095e136c3ee9055089a2a045418e6708c2223c1d58dcd02720f8a03cc071095e015413684db0fb23db41a6817f1e66041403c418980e212bc26d87d921c605f473b8a8a82fb05f40bfc6af14d105f60bf8071095e015413684db0fb20d343d4895d02fa0b541bf87ad14a905f60bf805504da0d3403884af09b61f647b686d10cba05f43208fc109a203ec3d480cf031229c40cf8f7b0541067e0b980a514d2190403884af09b61f6c3d98ded0d021b7c362870f085a0eac537418980e212bc02a826d0f52136c3ee8ff9020204644af8ed5119505fe0be864100aa09b41a68071095e136c3ec8f6d0da2197407d8f350b724254059817f05ee25ba0bfc49f089e297a0bec05504da0d3403884af09b61f647b686d10cce19a424b8fc102ca059c3ee90550fb631fc79b90950f523cd406790d9090a04040198a690d8e05cc02681830312221413c832d11ca358a026c5850a320e7c2578f99018a1f2c02680c7101a17342f085df033e0f9c2c640fb80e212bc02a826d09b61f6c63f8f370fb2425479a834d019e03ec32090d9090a00cc1cf8a690d5e030c7e189ef0d8e226c0b381650cd2199c28c85851f32031c1be40fb80e2015413690e3019e359c03884af00aa09b43d480fb02fa257c43c866282fb015413680cf018601541368071095e136c07d896d04f21f647b6834d23f6199c334889d11361ea48718f35019e29a436e8e131b8e19341398b8906f903ee038805504da438c06784af018603ec33140cf80e2033c0be817f05b6438c07dc12f1c960bd408c8a8d098e03ec5a4417f94d2190403884af09b6))) (q (q (ReplayFast.packedGroup 6 0x24143a7414f829e083c73f414f807e077c0e28ed31c9e01848c78131070d014e6908005029e33d4002805303a6080c73180911d9a00ec3608059010a393c7d587530e0619142bd8ed307fa3b1c01784210155074e7668cf501d239fa029ccf5000a00ec3608059010a131420183ef1da6014c73f81dd038e3acc72783c922f1014e00282031cc60244029814f907a30348bc4053800a080c7318059007602141fb8ec708063b4c1ea8e4f0af63eac149923d0e9e3b6c4498d5a800b38c40298005029e074c65580590e120f0476981c103ae10cc72741d383b206fc33a414f83f6393c0a7821f00a634840e98caa83f7014c0a78981043d074e0a7821f1cfe001471887691f7e1bba0c9c5410a7219d20a7c6fd000b014c71885b91d9a053c6558059000a074c0fd923d0326356c7698ecb0062145429c8fcb0e7a1f542b483d507b2021401e8ec683f7014c0a78cab000a087c3228de683a738c40fd8e7f03a606ec33a41fb9c62064c76981c11c9e20f48bc8553079234840ab8079010e2a7489a419380120076371826a800b014c7188eb3000a075c0de8674800b00140a78cab11e6014a002ce31003a356c018814f19563b342dc8079006e00147698ecb0a2a14e47e5873d05421f542b483d507b241347634005800a1ccc0c9401d80a6053c65580591c6200e40fd8ed3003a1ccc04283fd0ba900760fd8ed3029e32ac01c805300b2001400e803900a6044c36040059ef23e5c0298e630df6001472741fb9d9a38c42ab85150a721794388873d0faa159c2b482f303f63b6a388c1951c6107ee1ea83d914523b1a0c9c1931c61053e0298e3100d2009c0708e7f0e221bec0a78e4f1d6628cc0c98e3100a61ccc7cb81fb16cd1c4676685b91da63b2c28a8a9a829f038473f80531c621bec72781bf0dc6053a070c0eb1d99014e69a80e11cfe014c382c0df19551bbe5a781971da60324763443387423aca029c0e11cfe34d4029823f81c63b32029c6ef01c239fc69a8e31047e393c02981bb0e0a1d0439a81971d8e0fdc548423f8dde00dc0708e7f1c6231749058ed307aa0fdc28a81d322aa3b1c3fa803523b903863778d351c6203846558037040a398c1e1874f1ebe1d0c11f8ecd08661c447278c5d24160e8476983f71d66145476381d7006a3c42388d151037a070475984e91da510ce3108edc847f34d437782051cc60f0c3aa878b047e162c0708cab08662904769870f0bba17348b485411c9d03860348d350dde38c465580e11d9a081473183c30e9e3d7c5a78ed30192118476346ef8e121bba387c00904d51c2610f86fd80123d1476e46ef9a6a33d406e8ecc8dc7187476e46dd838a077c33ace4f0df63b4a2e7c12d1066057a0dbc301036d0bae2e782ea87670ecc33a42eb9c921b741758c5e8dbb076438445c3993e32642128c2a813b00dc04e85c28db717bc6dd46d98daa3c2478385e31d391b568f38ea10bbe17b4751450589f214142d7835e8da32c4c8e9837e85030a041334189831232c477183dd1dcd06260c48caf07be3b920c4c3db03111b364da8b4310d22f32365c953146221a450646879cfe3b4c2f38ed88d0b0b6c5e6467b883e0cca33cc1c11d550e3e6308bb2818303041c745cf9c92075c2e74675993a412462f443d85f610f2332c00913f1198e0178519084a3dca033c06700ca22547c4435f8316063c058416386be058a31fc18118b118ee68e80dd19d518b663b81c1198917c60b58d768bc311a407a870b0fbe3c7a2edcca72015175e71c8e1f039a31aa2e9cc171461173e0e581e118b5171e70e8e37039a319a220c7b90881170e02c801e857304bc5a4911904f211746df803b00ba0ae22dec00912a516b6056801e8aab19d42e385548b570784417458d906602022bdceb30396393a021c043007e05ca2a4ced319560784759438f8b960e3a2a1d0450fb2441a29dc3472355142e1a690330f1a404a283c59d0b0a167c8f685cc8a0704841a6837f13ce1e343c784d31eda3fe481086d089ff071c67342d38ffa0b4a1b5c00906d5118601a887a870f0634230425384a60e1a27bc1910c76099a120c1c704810d86338836082c7032c2e5816289eb0b8c38844ef944e0b8c4168aea89af135c0f944e384ae01cc64744dfa08a2c1a170cca9129e0b843f689b289af185c03c44d5943a28f41978a2a899b07044e644b38c72196a258ccad199e1b1466544ad99d237f40748db8894f11941d58b5f117d129602c801c874f0e9c2528cd101d2341a252c0e3243d128e6188db11a26037c62744a1883e1b5224fc19d043d12766d88db5083e36ba24ccc3301c6320224ac11d022a007a249c115023a007223ecc3f188606ec61e4461813a018400f445d84f20bd414c445396ee0b6c5b9443d8ce206da216d0cd1e92344479e43e7839e32220cfc19f1b490ece71283b303b238821d9c1df1c490e9e6d88ce301b6344a1a7c46908d6015a10dc21b0665098625c8260864717e470a84de85ff0d3c17f85ed06450ab6616909081f700240c080fa835f0bdc13c8e19055a06ba1b7cfd7028204ca07dc0091362015c87189a313b21b7c4eb80fb139605cc7be810106ca30d413c8641094503ee1b780fb13950dbe1b788630262386413c82f7065a0e9c32c8011015e06ba1d3c8e505350dbe1b7800913610dbe4eb836f0301) (ReplayFast.packedGroup 6 0x19b600488ec8cd700245d9464d80122ef2323c00915e519160048b6e8bff00245dd45e580122dc22eac009135916de0048bc08b5f00245e245a980122efa2cfc0091799162e0048bc68af700245e9456780122ee22a4c009145d14ee0048a348a6b002451b452f801226aa289c0091369142600489ae8a0f00245bb44df8012286a26ac0091655133e0048b6c893700244cb448780122dca23bc00911bd112e00486de88830024370436980120da221bc00915f910ce0048ade87df0024578439d80122bd21c6c00915ed0e1e0048af886df00245664367801225d219fc00917950c560048bc2860b00245bc42d980122cf214ec7951e0509be338827905ee04cc3bc41799da218546274163881600a2029c11b09f2062c284865b00a504ee7038dff07b237d2065c16309a6032c0b181790276133c39684970881092654e80288303002457d413f8a5e16ba09ec3490491031e2ce8004805304f409f80c700520c1209ec13f04de060416c824b053a2df457084af0696208c004813f03020a74570834b04de2df42578b85027a13543c8926110162cb452c8998853b09bc14e813f068609bc0c082d9049622ca16cc009027a04fc16c8a5906020d9c35c42d9827e09bc18a813d067e42d41b7899905b22cb417b8da905c628721b7d0e304dd0cfe09f8b7d1212241c5f185b7136d04f609e8315827e094412b89fa85e70dbc7a341a785c601cc281413d827a04fc014813f06c209bc0d382d5067e0d3409e84c7053a0cbc47088e316fa43c40f384af1e423cd41798b2d13de1f643ef85b916f619c43348667208a425440c84690a0e02cc1238641073a164c21e8b810896155c876429da1c62e1209ec13d030304fc13780c721c62e0a09ec009027e04f40c0417f8b3e1934123413f801209bc5d584e515dd04f6063826f027e12bc0bf8029027905fe063838f060904fe1378387018e0e3c5f0413d8f522d2a063c26f07ae0c52037c257022100a6137838d071e00a44dd89b7069a12bc79089ef0fb2126c06a8ab112ed00a60148be302423c843ec80d515622c22014ccbf0fca1e4c0148b03101628e2014c009197e1f747fc87db1e6e1f647b686af09760bdc13c80c70c821934323829d02fe04044f78f330636121c09e813f0cd20e7c01482e313f63f0c2e2816500dd031e0048cbf0fb631fc3ec8f6d0d5e12ec61a82ad0d8e040c082839f0a3205fc4f78f33063619a4333858500df32fc3f287930fb23f0c84a816700de27ec43980c71f3101be171880b0b5222b4037438f82320ae21c6c26f070e3c843ec80d51eda403c8228ace870f0e245a243158a862c22182c26f060a137c3ec43059e422f82137c00904de2dfc1828bac84df0c541c38be7207a09bc5a3438780122eb48de88530e4a3fcc582431580122eb418a89b886c300240c0426f80122eb41b0826f0efe0cbc5f44315824247c43e7848f0e36247c51d4305862a0c144dc431f815e16b218ac11917d22f64357801917ce0ae45a381290cd63cac5824305960a20b41718a3a84c3192484f84b904c20dc439142f397ba2f542728b0085b30b6429d42a19b7238a46a5426b991a320a11fc0370076087a11ec009060907ee14f8693053107c627b832c83a7145418a87f30fea3de439a8d3100063f2a0e6c009071e11a442241ab865e0c7a0d3c34d12ba0dfa088c1111425064e09084bb00aa1c7c1bb8c48829f14d48734111941e13944fa40e18012460a06ec301226501b667e8d4501b2332a029c191053d00fe8c88330804704448ec401d805a3f2a002c01d1cfe001469a80db19ea05bc6ef4005800a3b640118edd0c12437a011c01d1cfe3b340748cf501c634d40758052803b00240028ed904d6182c76e400580463b3400e8005007e33d403680e901ce39fc6558ddf0406064c01d80591a46018c73186c1010a3acc761858b012213140a3823d03da19b43a78e4f0e86069a036c03f19ea008c76680dd1a6900fe0118ecd000a083c73f803f01c634d201fc03f00a73484655403f800a083c73f80e100471bf473f8023195600fc727822d01be34d40728cf50012007400289f911ca0974731858b0bfe10c4069403f800a008c65586fd1cfe039467a803f01be34d41c3813122f1008e0298e4f00da016437e8e7f0046398c2c580cf000a00ec2dc847707820f541fb8ed30d0e3b1c289824080a700140c586fd0046033c036809d007621d490584c500a501b637e80231cc6001401d8e7f003a34d404a806d1c9e482c21b83d507ee3b4c763851322aa1fcc7bc8d3080db34d4731858b003a15047b14053825640e2011c00511ca33d437e8e7f11e6036c69a401d803a34d40118005041e33d406e86fd1d99008e00e8d351cfe1c140028e7f003a34d40118875010e393c0e38ed3080608fa011c005004623940298eb302ae0014011803f248639fc731806d1da6071c81c8e4e80db014c759814d1ab6055c0028023007e490c1498edb003a34d4294880715960f0c8ff81ab0e9e3b1c1ea889280a739fc0ee81db03863b4c65591691c9d008e00e8d351cfe036c67a401d80a632ac00e86dd1cfd007600280531956053c01186fb1c9e0724759838d0039008e0298cab000a053c67a80231da615240e68e4f0f7a2b0c1428e631d863aa41938e5d030e162c0488291047a07c44538d5b00da)) (q (ReplayFast.packedGroup 6 0x287a16fc1170f5e3c7a08bc4871446045c2858b34822f288c243811713420b8c12b82df00e61204204c6d106fe123c4244117822e2e4c0658ae6822f121c6cd84c7025e0bec5c5842d022e057c034840900fd10b65cb81191b360bec09784c702be01a42438a2304ae2e8c16f8b8b085a19c40388f7109860fc422480850c82016402f8d250b25130e263867107fa11d6419808487fb0fdc1e683fc8893155c13d83f0885b0bec338804d08960d3c2ce8c63234e155c32085f90f561b1a207c793207d102623288a915cd101e0b083cd005110163d78cbe87f700a48ea83fa88070f34224419f8bda067a179c6b705e50f56296842c810b0f54042440187aa13221ddc3d507750ef61ea83bc87ff0f542bf4029881e00a21fec40700510fee204802887ef11d401443f587ea00a21f9c3f700510fae1f5802887e315dc01443e18ade00a21e8c3f100510f3e2028028874b15d4014438787fe00a21b2c3fd00510d6e2018028862b0fcc0144303880200a217cc3fb005101f603e802880ff01fc01442d187a200a20d3c3cf00510586261802880f700c403d40fb8ed6058202bc257034d0136181804d062a015c07d84bb09b61f943c9830307ae29444058b2481f703ec1d28303009a0c541818057095e0f5c1a689ef21d6438c32e8365174a04bc725811905ea09e4320815908ba0b446008f7b05f2088c8b683e100510c561818057183e150c593430380ae0c0c02b84af14f60c541c387270ce20c5422583691bde0d6c1b0438780ae3c843ee8ff90fb20354257838f01f6048409e891f14090c5602b8315095e136c3ec9045070d102e3168cc286bb175c0ecc35d03b2380a1efc76f0c36272213ec6770e26427c080833b04f90e8e1d185a48197172c065435b8232131c7708069025e015c38d83df0052102c31b8c1506b62e9a31bc0570692424c4a58a791729102e593845515d10f7e38d846f20021f9481280f3017a2c9c58d81ab15d10eb667c83ad1a790ee601983b887b7310c7e880e719b109ce205802907b60f7c1398c8687bf0f641ef8c8487b7102c0148e8f19120f6c744462d9df20f7477745db88161da22e3c36b04f20da22d8c24b0e4603ca21fc02f084210fa2d5c89105b6290a2b0cd61187a037c68144c598ae43546dc44b3898a00a2252c6850af5124e31685c6889b067410b80b0850309b4155828087cf217c62c41d39b6237ec6fb8d9d03a635b21d9c3b30b5638941f38c64881b0c0479742e19bf237ec2f18db085a737fc36d8e0c8597113401442a7864a0a7a091c1b3056e048a0c4c18902c50a1e432802884e73a1c1ee8e8e84df36ac62481df1bb90906206802883eb31240758daa835f09743a0419f8a1e0902043c087189101de2c4830f00ed021e620843b18a2315c629858900ef17b43a6403f843e14ac3b2401382e600fc01c81190d8248741d3807702e6004c08c803f010e48741d38401033e00e4040805d017e087c067828b033a16340d782ab003506be0fa8788833f42ac2254013807e05cc01c8115052207cc252819f0026017c02d821f0b220a1c3cc8201065206bc11e871909561a7c90e41af82e600e408a829103e6129417b801b2439067e01f817300721e64040403f807e15840cf817302320dac17b801b0f6e18fa0cfca2502e60a44143821f03e60ca43f040778c2a112a01fc1af04de05cc16a8077144a0c1c1398325092601840cf821f052e0b2c0728cdf19b6335c6748377054e18cc01f42cb987e3b440e18271924214d20cfc20b033d09be62182d502e6047403b8a25017e06bc1388d7b039209cc05083251b4e0a9c0888df304de006c6dd427382e607cc145832c84e305cc03081b109260afc19641af85aa0da403b419f82e6047408c811500ee289405f81f30142124c03087e1064a0a6c295819f09660b941708560833f07cc51287e1064a0a6c29580bf035e0daa062c01b04e101de16980cf03e601dc2d8817305160ca40628a25055e11ec225819e818b05cc03b8a250f22124c06781f3055e0a2c44340778ac21ae405f817302320b4c06781f306560a5c1458f7b00ee1e3c1658d5d217a09cc00d854b23e637d431b80c480ef07cc14b87951cda176c03b8f8a85a705cc08e81190d72289408080a1092601843c6828b0dae14d437e85490e2614ec16986ca8f2b033c0f986150c2229723c8ce410f1a1ae40b98a2500c21e441458f2d07311e46512806102e60a2c225895b0d951e36512806106521e323c7ce4105c11e3666e82cb219d1e261b486b905961c8c8678d0e8a7b14f40e090ee8f07180c458477d8a32107c3cd88e88ef31774387476d9f7611823b4c3dd00511d9610f8ebf03e51d6e08e803702e51d662258046879b0f34014474d8a2e1b1440285a28e97121c83e85e4846f08dc8c4400980122f6a2edc0090bb51a1600486848e87002488a46cd80121b32365c0090d951d060048e608c7f002431f473f80123e4a2e9c0090ba505f6004817c88a7002422942e180120b8203bc00900ed1cde0049158809b00240264731801230da062c00901891cae0048b408e4f00245ba47238012378238dc00911811c6600488aa8e230024478470980122402382c00911fd1bf60048a308ddf002443846e3801223da370c00916851b7e0048a2c8dbb00245d7468780122eda33ac0091675) (ReplayFast.packedGroup 6 0x6620efc10d054207840ef84350a9e492c89d808911ca45b451241df821a0a840f081df00262394636808883bf0434150802b03c209bc0ef80cf214a28920efc8e50526021c0ef8e011c0a370c1778d9e821b078401582a1054a0a4c130810d0522264c11081c71afa362c2f682ef04ea35e2177c30f0b121d32110ce011b12370c00988e51b3e088418787630fd10a961498261021a0854148899304160bbc0e38ce51b3e370c0488221061e0a92177cd7d1af218cc07b830f04ee1ba43c0825706610a8614281e084c3363c0e38e04821b36040e38ddc805707846d982610ce635ec0e08d61052636e413a82ef042a336414882851a96369c87980f70056467c3b386f5021a344415042ef8382358413a8d93052636e42888dab1b6a162436282851b4e43cc319874d066e157c7f4426183c2091413082b7011209d44e4805d05520ad416fc14300250ad610f83a1031909d6472801284c309146d581e122d645fc8bc89c9144a36dc10a88e5052636d421a90f31b7216143a6424583c20ad4142916b1391078613a82451b6636a40f08261188509161228f8684eb09d43fb8dd1038e35fa13acdb30b9236a2122c24504d3085400942619f0e00ec02e8081010a12cc8b5812f207109167c3826103ba09d401d81c71afe017404080850966091413081dd038e35fc8b6827484c33e1c6e881db038631446c4805d036a00ec2a7818d00ba02040428303048b0b14097916a831b0bfc0c6419986d602220c6c627009902260448177864e01520a3c14709f6476a0a3c18d028e01740098037013e007c0118080828f34246d380df1889045e42a879313d9042e16883fa80df0fc4026405580de045c25d8147033201d40b0817700e604440858121048a01341f8914709b601548d587db1442194409c8268848b01bc0cc8073022e042c1228f1883330664037810b022e12ec26d82458fb2035409e89f68333042c12b806f05c6140a0a9c15314b6255a0a9c1350ce20bdc16f8956821705dc0a3806f026a135426f8073099e045c25d846924061f94812810b0bca054c63a8e1706b605843288641186a04041b08173014a09120a9c4cf00de045c26f807302a602940cc4153899e01bc08b84df00e6054c0ccc5e1049e10ca0a9c199022e133c234806f09be051c0bb84d505ee054c039813506c2313400984250422314a0ccc117099e11a403784bb2406137c0a3817709aa0bdc0a987e5204a1f6c79b8073026a0e440b083611d921acc122410b899e01bc08b84bb24061f6c79b846909be01cc0bb84d5028e09840cc810b05ee1dcc2f2426180de051c0bb84d50ce204d463a816104c20b7e419875b01010986037813506c105de0378869022d054e2f283a91ef61d2c71982ac828f045c0a3850700de1cfc2ad4147822e051c5d4887900dd051e0a3815309de01ba0a9c3d7022d051e35785070cc201bc80a843280df01bc08b40a38c3a1c3a037c147014605dc037815282ef05dc1778f210fca4094489806902a60c6c234826105bd05de0bb806902a627ac72084b3014a400423787e5204a03d412b825113ed0b7e2ae8aea82ef054c16f83c48147051c0a982df014605dc1e2cb3707ae2ce218dc2db17190c16310870e85df0b6c5cd417782a605dc5ce83d7173505de0bb81531e62244c1eb8b8c82ef046479087e5204a054c2348ee11e6212cc48990a9144e43443fc40a3828e028c0a9c17708a6054c08c811f0bca135479087d901aa1704219417782a611dc2678f1f0fba1f5c720817702ff04ac096831e82ef0464798840d02b6135428384df02ee12ca0a9c4cf02a6179408c817e82a7133c22985e500d2054c2348f210fba41542578223075619041f48557087a428c26a415388a611a42f2830502a6190485184d50ce210f41e888c285973dec4468f7082a70ab41d48f210fca40943ed8c7f02a6114c03484690446137c853824581ea447c12d864503c701341f883fc82ff05cc052806908d221bc05e8432828f266c4d3849b0f7e1abc08b849b1e3e1f943c987db1e6e1ecc3ec8f6d05be051c026885b10b2427c834831b091e125c33386690b72267c0bf897311aa205412885c5133a0dfc3e587eb0fa21dd43fa874f0e660bbc0f188c7094e02cc16541e3822e126c78f87e50f2609441bf90250fba41543a487d90eae11a405480a71f7a07bc0f18ffd039209120f1c49b04a2051c12180d903c6159443f83e2828f126c08b89a720961f647b681ff12e5047e2638d6880e30b44255406f814601c452c8e41014a01ba051c1170232131c16f8ee116922cbc08f8f1f0fb20354867901880e3045c16f8147078a01c48788b3080e30f1418081190236131c338813100e210b470c84ab0b9e0f4c03f81a7003e099c0fb80d301450f4e33884c70956045c80083d30fb6151c2a685531e6e10f42aa86410676424c5c388bf172110b6419831e80df01a416f8117165e11a478f87e5204a01bc07a43c580d2045c21684c705be121c5978b3308d23c7c25787dd20aa0f14255865d219e27ba1e2c3c520fe0f32243c4c70ce201a408b84ab078a0f3425b900108de1f743f29055204a0f8c2ae8ae507562b8a216cb8f022e046426382df16723b845ce8f210fca409403484690aba2bb216fc2df022e2e7479088110fb10b7e16f8117066612bc1a28fef2026)))) (q (q (q (ReplayFast.packedGroup 6 0x374405f8df6808700ac0438013013e008c044818b019230946e783770dbe1bf478f87d90086128c689911b044a37c43a8841b0f0e0cc48168338808700ac0098087013e008c0c580c91b9e0ddc36f86fd1e3e1f9481287db1e6e37fc0448589015a085402180a50166027407780e30d3612cc3c1853b0b7a15240868dfb0c9604e411387130f2d038e6e780fb0b7a04e46a8810b0929032607580e30ba60ddc6238d0b013b0f3c04e409f8046062c0098ddd1bb607d407183cf1a1a027604e81131bcd021e043802b0026008c044c8e51b32365c05f8d9c810f00ac00982150aae063401180870112027c6bf8d87017f0ddc2e9409fa276153c0e840899bb63604071913b1a19008e1428022810f16240cf40238026085401188e51b8a00146d08077865a0c3c02a402381120a4c009809f11ca008c6fb8d9d1bfa01dc6e0402391ca02b410a818b0bde03ac07180870046342468282ef1a35027e04480131bba36f46ed850f05260a446a680f7029e35346ec8681083e0ee2044c29300260854294829121ce02240028dd90d0219ec6ed4089802623941968055015a0a4c10a818b007603ac071843b0046346c0448d16804702746f380590045022601586c504e100ee6ce830f1b8100ae044803b0056027c0e280eb1b0d027e01d8133017e027c064402b807604cc05f809f005603260648055050a0cb2064c09f017e00ec099828521e500ae01d81330112071401582691b1500ae044802b007604cc05f82911a92027c6bc8d810b2e033c14982850192363c6be8d850a2e1b14241830f0c66194c7c7919e817f00ec04480bf038a076c6bf40bf807602246bd81c91b5100ee04f802b01ca01340ae803b0162033c29480bf028a08a41e0812b04b6016c4a88dba828b066405f802b013e00ec058852901ca0134044810d1f5e05140a386911b75066605f803b0112362c6da81c31ba5051e015815d01ca027c01d80b10a520134086854504320d947d78677017e02240a28dab1af6364c6d48db91b5e12742c485170d8a249c2d38d4b0ffe0a2c37490f30e2a369a0a2c5ef1b0e070c6e740bf813e00ec058815d01ca013401580bf0d3a1e0c114810d85c240246db85ef1c1102fe04f803b01620574072804d005602fc4588229073502fe01d815d00561a8405f835b038d02fe015809f007602c4086815c80770394026825b007608540de815d006e00ac29180e51b5213a46d880bf079e36ec34e86950af102fe0728471009900ee015852302ba039404f81f30076051c05f83ff18ea086404284c700b6151a05fc09f1b26336404880891af600ac0f9803b017e148c1e783d106ca0d6c6d783a71b62108402c808103323eac6db91130a8a163c33b826d04ce0aac256862f095617440a28d4a833300bc04f8d9301223d5a0aecc43028f051c072c09f01121774072815d188206ec6248c43187e06fc0e18215188e314c149828518ae0bbc622415d82ba00ac307823f00360fc434d868b08e905760728089041200ac0ae82150bf6446c04f8dbb1b4a33ac6ff8e11087e37d20aec5dd013e378c6d28e0d02ba0a4c1428e1305de371a072c09f0056184430d80b118b20d6c63a815d050a0bd40cc409f811200ac04f81bb11ca28940728c430416314c0df8aff18aa178c026861b18b106fe6148c4301d2313a072c09f011206ec47281bf1af6039466b41bf839207146d4809f005602240dd88e507b636ec34e861b088106ee23e8133826606fc0e28d60826702249268d7a813f02240158275037a027c1e781bb026635fa0ddc02b013e0f3c13a81cf0267055c63a409f84ea00ac04f8133039e1a742c081bb1ac236c40ea83ff06ca36bc01a852108c21cec3cf83b5093a10840a18cd883ab00ac34e8d610b02177430786031b6a36dc2c281d5223612720eac02b1dfa3bd401a8d4b1b5e053463a8364837700ac0998275013e073c34e8581037635b40ea804d0c1e180c6b88d730b0a446c6b58519083e484c3ff87d316aa10c412b81cc83ab17a42f78d73222635c20e7c1bd206e3592099c2750112082204fc2750112082413a81bd011235fc015869d013e16046c3409f805609d40de80891afe1a746bd809f0c1e444c02685e91b19027e0158275037a02246bf869d1abe35ec0c7821f047e362c04f85ef009a180c6c68585039e08f4099854723fe12846c241cf829a052c6a48547006247fc77e841f1b0906f604481bd1af6073c6af41bd838606f46b0415d81122322095c08900561a6c4644113822604ac0ae41c787e21a74169804c821b00ec086814b00b6421a086c03b0a52151c2be868f060220cc8434089805645a4015854b107a00ac2518089028e186c71d40898056043404481c709462204550410d8056152c0868d6103be36a40ea916d1885078601b812f0101077e015854b0df646848b681b509460db41ef9206821b00ac2a5810d038e07468b684a2838f1bec015410d805604340588611028f096c026410d821a00ac37d854b22da15840e881cf188d0436015854b245a00ac8ce8329011200ac8ce86fb0ac21e840e88147189502268b4802b83c200ac08689c9038e493c044805d05520ad2044c2df021a272401581c7249e0784636810d0056071c92782450111071e0e381bb1add051e02a8309028d04360f082a1021a077c1058089056e) (ReplayFast.packedGroup 6 0x328412b80fb19460a3464881eb061e2aaa07dc5170d8a3e8c79440cf819e320464d8c4701d205bc61540db9936327464c83d902c5033e64e8c810276033c09c804d0bce08546508c2b01b6437c61940cf827632740678c8104ae327c2f6804d192a32943048ca101f645ec29c8c9f0a1e17b464a86c51946051433b85650fe61fd47bc87e7242a051c1468c90828f0a5c64a81eb18fa066c47282cb0b85051600d8ca481f7327c64085ed009a32943048ca10b0a14e4127850f072e10c42e6880d0fce168c64f8c950d8a328c3f39215066a3dec2e1828d11ca32440f58c7c819f327409d8c81193e17b40268ca50c12328406780fb18fa089c33240fb990217b40268ca50c1232844728c2b01b630cc3328231045a325c07d8c6e819f327c6408c9504a20dcc6238c97028a30ac06780db1866028407d8a03019a31bc16d804b09fd051612885ed009a32943048ca10a1e32544728c7d028a1fd4406915503523c9a0a2c7e7066a3ca419791a2827732746408c9518be0ecc09d835f193e02c410f85ed009a32943048ca10b0a05141b98c47192e05ac61c82990fc612f487c873318de0e5c3e9843116a9051636f8c4720c205ac1b0853b02fe3f2209dcc81035e013409cc615194904ce3078ca4825b16d4089cc4702de044a095c30f1921044e6408c2b0256327c067812d0226326a096c5450c0a277c06d8c32825704b40958c32825b320406d8c2a825717ec2228c81185603a464d41138bde01343018ca4821b186c652410b84a2095c50390610b5503f66198c7d0786328207dd179057e018406680a1065a0da2077c11905ea04bc0af8b4910490226044824081d70e5c30d824081cf050402a40bf87e20fdc203405980b2058a051c191031e1adc02a831901460c2c1848e5e814706440c786b700aa284418c4097809a0d3c239891481130e5c2058465127901fe03f807d003d01c60968070808f1a740234087812e0f2a042c2b900a901760d3802880b311c42054043809a09042388bed081500e6183839880131b64312804c800b00240028dba804f1194237866a801300ec004804d004e165c30986010422084c10b83851c0e38446bb81730c76039c62c8039247a010c6ea81d72251009e01d802719d605cc31d80e718b200e402c8e410101009e70680091bc600ec10782051aee36942c4805d18b2009c3be809d1bea48a4709405d80ba348468e405d9c1a08146d28589041e35dc28d8009009a00ec0428e110c460f0c88d87551bea1bdc433805c810b181c8ad8e070cf23642004c03b010a0e6c70685eb0012381a042c03b08e211ac239845f17de0f342cb8211040e084c1c28d771b4a05cc31d80e7005a16842238c590e02456c004923d1ebe03f47e58e0680bb146c20f81f880870efc09d403b9bfe112c01d808700ba00ac05880431bfe17f40e986770035010e01d808700ba010c058405d81d637fc05180890076177430b80bf0c1600dc6fd80ef00ba06840d881b5010a12cc0f082c481df37dc01d8d6d014637c401a80871b3a361c2b982e90e663f2a051c0ef010e00ec07d80b1014637fa07dc0ef01f6010e309804281f703bc88d8c4f010e00ec6b68d9d0086084c67180d91a261bec6c38f5b1bf615141be40ef808600ec04380ef00f214b4866817281df03bc1098df9009a37dc2ef8dfb1526439a07bc041077903be043803b01de135c6ff40ef810e00ec2ee8df71b3a01041098df90b1203bc07b808500b201746898d870ae63aaa07bc5dd0076084c6fc80ef1bee35b417c80f701f615cc0eb81b120720aec6e740fb807635b46ff860b1bf6035c3fa8735162d03de01d8d6d1bee14540438d9d00b201746898d870ae63d4a077c0871b3a162401d8d6d1bb6313c013809d245237f2075c61d1bfd00ee021820f010e376c0b9828b007603261968054811337dc62785db1be1021e04382070085021e04480c9010e038e3bc821e8193080c0214089810e02241d38203010e02241d382071bfe02fe6fc804d19c635b40168ddb0c1637ec2c2809d1bfa3bf4245809f8d5a05ca04ec51b0d8a46146a04089809a021c6718ddb011236c44b18df9040635b404e8dfb0b0a37fc30e8df7013e449c89681730e7a122c37b86ad10021b146fe409f81423d742b9409d8c1637fa044c24b0009021e10280439b620016002802b0026029402182510111010e4fe8b3f14010016002802b008602c40d7808704a2027404f89fd08d2280a04fc0550056376c6b68df9065e146c58b873d0dee168c2c181fc813b094418389fd140611a478f8ddb1ada37e46ff87dd06e60ddc3eb8de51b9e0c946e08b170e661ce450086e90f0e12bc19b86c51bfa3ed434982630f9a281a043c005008600ac00980a50dfa1b7c2e98f1f1ada37e43f2851b204a021c1838665013a02f4077409d8056174c6ed8f41225d021e01586fd0dbe3c7c3ec80d500aa3fcc33240438056004c00280a50b2e050c021804d04ba095437e86df0ba62a7c6b68d9d0fb61ecc1b1842f082a105c89b8196808700ac0098005235e010c6b68dff1be2183c2fe81970a4237dc31e8dfa8087174c011c2510ac611a44fe40058056004c10a8023008600146fc80bf1ba5010e011802b0026010c05280871bb6373c1bb80898dbe2cfc2a4408788ca11bc51f4043804600ac043809f0086)) (q (ReplayFast.packedGroup 6 0x464029406d9d1a323c1ee8e9c80bb3f5c02a404586c200ea020c62b0131008e2a5805c80430cbc06340018046000487384f9004205fc05280cf008a0fcc18a8451112213743f2902500820b6c50388430a7501060b8815a8047000487384f9004205fc8c5800102d6008400090e709f205fc02283f3169100861b080210002439c0748023019e01141fa83f31ef60104768806d1c0a382c6ba8b4f0e7a1f5406b8e0f0c122a4a036c04507e60fd4067802301d20d84010804108a201b402683f70c42034c3d086c5012636d2036c361004201962ee844a80830d8422583f70c12034c04a40218002439c28684f3015a03a401180cf1ef638346bb8e131bc6065436287390f0e0cdc18382011b4a0c2c1b48dee800300847bd8023043e03a4067804507ea0fac1f9831509e2036c2ee83f701a21834310809d01a601040368001036a20a405581b300ca0b1c3b040db9ef6008c06d40219ef6008c01040e99ef6008c29890e70043008406dc70f043d0366183836881a3008c067804507ea0fcc7bd83f70042034c279850d0a620a7c06880d901b618842f8804081b7087c0b5856081b30a7c06d80d9053e1834310819502321cf41b087d501ae384206dc0d90c4201b40b58e0c81b3177410f816b1c76131430484e70e7a1f542b4853901b5034604e821f03fa05ac18387a1098a158427387390f0e0cdc3628e00813b177430686211c723b5c6d18f0719923d847844001813a33bc67f8cd30486000204ec2cd2252395a010c04507ee177401180cf07ea0fcc7bd90e71ee2087c005800d0042183431080d1013a01047e5873d0faa324c06c85150ad214e478640d98a1e15a406b8537036a395a020cd1f18d6036467640238046011402083f70895008e022804107ee0fcc8d791ad00160034066802281bf163c2274041808a0fcc23c86190c2a46b4005800d008203441ac40db9a32315406f8db6816302c48d781f2819f01141fa83f31ef6036c02283f507d60fcc18a8f7b019e3dec02283f307ea0ecc1f583150155036e1fc830506b9033e3878621016f08d4055c3c91f1101165f680451ef603dc1dd8217043d01165f68619008a026e7bd80f7013601e2022c0f717da02ac310861f0c323dec03c8141077614c41de83bb1c2e002c02284f1036a0a7c1ae8279019a452c1d640ab97da18647bd80f7077a0eec03c800d008a13cc29882a70401027667d8d4301b2332204dc3bd077600348ae409986a6013204ac75f1a2a34644e08d16812705e436280df1a2d02461fb804c81170f9424683e880471c3c1ac400784d6322a001c0230006083c6158211193e080c63e8589000e328c64a86c50122198c7bd8c988007001c0118c5f019e0a6c0458c7d0006327c10b82130c2630ac64e802d01d23e6a001c08b18fa008c06785dd192a001c6518c5f0a3e1b142c48f29013a1ffc401883500063de47af922509ce0c1c1858c97012631bc17582390c0e3282049c29b057e048c27e90e08117033c2ee8c95000e328c62f851f0046081c1028c9f18561b14016809d1f7a13b42c2873919423ea4303860b0292193a003c09518fa03ec64f8023040a30ac00384230266326a003c007060e025463e80230406317c04580990e7a1bdc39d8703040a30ac01680fb193e02ac0468c33228232845a88299194a044c64e4007812a31f4011820318be325404c873b0e061ce43c38205185600b407d8c9f066e024c055808d000d024e65280230846167464d808f8c420132003cc9501f6327c04c87390f0e025463e80230406317c0458c39066e1b0c39e86f70e761c0c38b8205185600b428d86410496308405580070126023c49281070f8e1f2425a8c3b0e1603cc242845124260ea406d812d1941022e356810101321cf437b873b0f3e1c0c39986e9012a31f4011820318be0814615802d01f6327c3208c211932170c58587ef0156022c0038093011e0234619828f1922026c1839141040232841c18b51194a1a4464e409b84ee18d478d92528133025463e80230406317c1028c2b005a03ec64f851b1f79025607d8c9f021a317c09580950e9e3d7c3f186ad1871025605b810d01f6327c0f2809b0e7202640598095046e08ec07e922518de325c6aa8307057e00541479162813703ec64f810d18be1f8c1478c38813330cc64a802301320c2c09c8c9681331e1c0f280fb021a01e40528c9f192a008c1258c21244a026404d83370d8629943e440b781f6327c0868c5f03ca32540118c91061e06b402a9225064e02dc619813980c6311a095c0fb193e3264095841f1936008c099cca50c42033a095c10d18be326401a80fb193e162477e85dd019d044e3488f4e821b03ec011820f022632642e1810c822714cc164410d81f6327c64a8023041e30ac048802f1eca1bfc7bc828d0256489207dc023019e185c65240e9804632541098c2b012207943998f79194a135c1579121194203f47898fab192e31bc03082bf0371033e38780239902033c0898ca10046326c0748c9f0bc6043402640e99902033c0118c9b0c2206bc0264023819e044c6508c810bd201340998499019e03a401186fb1ee9008e2e98023190103a606781131942327c2c28c810bd20134228862901d230ac24c88e518fa089c4c08c6f0a8203ec3a3878b0b9a116c1f8801a81f7033c6408c950226) (ReplayFast.packedGroup 6 0x1cc09a836101c9001e12b802b00e60b8c09a8015001e0204001809b013a024c2718693000d024e015807305c6005409a800f0102000c10782050362011c197809306d605da023c04712f902760158135022a1cc204dc02b026a04543988015005604d40078081022a095c0398213042a138c64181fb065e024a044c361056101fe03f832f009e00ac04485630136293459082e300e61abc1a5840881370264015813505ee0d841a6809b0156291c51f84b50d5e0bf409090451e5629143d287bb092e02743b940ab85ee00ac09a8152813700ac02b8a02811301fc1978099005632fc3ec87db0fba1f9479b90550f26022417b834d015613d47b6802b097628044fe8773212a47ec7bd81c3092e026a055c02b197e1f6406a813c813b3dec04dc4bf039d02260158cbf0fb20354027813d0056015c503407f805604d403f83610036378a03fc07f011200ac25a82f7197e1f6c79b8e6b01360bdc338802b026a0d846e48dab0d72004c1ba85c7015e02b417291870325026e01584b504960d34411408985ee00ac09a808905c60d846e4408998e2280a03fc07f18e22c6203fc02b026a0d846f182f71b920b8c1998469007600040478dd906ea0e7c43b82e680e30cf41bd40558122034a027c02b026a0d84061403d80de058a015c02b007a026c027805500e2067c099808901162b5c1b580bd208a032c3838b5b031601fc457811080ff046c03f80be8117142c79c80bd140502265a98f39017a2c32038c3010232026c19787cf0efe20ec1f64055809e026c02a8bfd069a1abc04590ac80ab046404d809d043601541d58891011233540ca801b1ef6042c6fa4055813a046404d80711ef6065402a4071803224e404e8119013622440388deb015633540ca809904060322055c12905ae1b9a038c07102823354044c12905ae1b9c6f54071896604cc0ac838300e20694055852501ce0c7c0d9807f05a20224075802880e312cc09981190cb6068431c80e700e201fc18f8049003d027604d894b1bd5022e42a87930e8a2242027c1190136013c0b48bff034640f43e789f30d76304c5b287a50f760964338811f181601a404e83ab08ca22fc04586410aae06da02accd50a162242027c09b0346067c5b2850b149d00f6015809b013e013c1eb803d069a006c0bf8f1f018a1f643ed80d50ef631fc0c8810b02d201520c8c3d715b5042e08c809b032a02647bd810b019223941058203185d05fe1a683d705e22c3a01ec02b009e027c04d803d06663c843ec81ab033e4114568403d8056026c02783d7013e3c7c3ec87db01aa1dec63f803d02d20d0402ac3c708aa31cc19786b513c63f5201ec04f0136027c0cf87a7212600f42728ad2807b067c180811b0232064402a817f017e073c01e82ca82ff0c0426384b713de139432e8ad5107e1aa2027c09f02fe013c871819f15b9013e04d834d02fe027c06282db009d031608c8e41014a07441258257018a0bd408841d19e3e1f943c9837f106217820bfc3331e421f648228b10813f079c1c4409b813e026c076ceed01da0b6207ec119231605fc0b940ed8b3e1564429872502522ac41c6409b813e0e3404f81c9033e04ec0b485b70ce20bec097859f0d5e131c33580bd0e4203642ff809d004e0eac04d8ee3088634e204dc3d50135027e04f80ed03020fbc23490e32146067c1b740ed89ca0acc199409f813e150c1f7409f8972136c3ec82db09ca438c04f903306dd027e1ce81410c82088c25989ea813b131c048809c805700ac284852f09ca0d9a015c3610056353c4df89d501fa114422c8465138e01bc0b08407039e01a44bf8251017a41144168f390e0e0b544c780ed1096029404f40fd807600040e8897f01220944454810d1b7601a407e8cf680570d840f1803b0056078412b8251129900ae0f18361007602440ef810d005625320efc03b04a2077c0868dba83c711a44e2834d05e225e2086c08f021a000463a83e683c30d84069897b1a0e023c68e41df869202f401d88c5011e210c0edc0a50025027603781cf080e0bec425803d1bd1015604e805483af0ea42ab83dd07ce034462a41d598b203f462841d393d2441a0e8c97f0196271a055c0ab093d07260e4866a839f05840f141c980320cfa0e3d0e3067d07160a8823c838702f44ff40c786c2001202ac0c700a906fe6fa8dbb1b2235dc7038d1d045600d429e409b860e026a0dec5dd21bd0136224804c837717745f640eb81d6013205fc0bf009906d62ee8478812f177404b40438bba010a072c0e5009906ce1fe804c80ab0a0402a403f8bba00fa0d6c5dd0ec906a62ee8758834b1134026417982f201320d0c1f100a9067e1c7805483330bcc02a413f8bba04fa0cbc5dd0a09065622e8054832301341298054831f1774726418d850601520c5c38b00a905c62ee8aa0804b1774012415f8bba20220aec307219d056e2ee8ece829f46ec02a41498bba06920a3c6b700a905162ee82ae8283392c02a413b860e120209cc5dd1ce504ce40d8054825b1774836412b86560152091c32900a9044e2ee825e821b187c02641078c3a013207ec61b009903ee30c804c81d3185c02640db8c2a013206bc60b00990346304804c819f181c02640c78ada0132055c217009902762b8804c813309e402a40958bba1102049c27f00a901260cd804880a7))) (q (q (ReplayFast.packedGroup 6 0x14400140218042000a098c1bd000504b62658002825306ec0014123836a000a02cc0590005010e0218002807f00fc001411d835a000a08dc1a90005045e09f8002822b1b54001411389d6000a086c1970005042e0d78002820f0c8c0014105841a000a081c501000503ee33f800281e704dc00140eb831e000a074d04f000502ee05d800281cf11b400140e59c5e000a070c1710005036e3bc8002804b009400140d78bb2000a069c491000503460af8002819f2a5400140c783fe000a062c72f0005030e7cf8002818348e400140bf82b6000a057c149000502ae3bb800281470514001409d8272000a04dc817000502660968002812f417c0014095a1b6000a049c355000502468258002811f2a5c001408b8226000a044c5bb0005020e2f3800280ff157c001407b84b6000a03ac25d000501be2df800280d717b400140678b36000a032c59d0005017e2cc800280b71bb4001405788ae000a02ac4630005013e2338002809b11ac001404988e6000a01ec5f3000500ae2fa8002804f11c400140238bee000a00ac0650005003e2fc8002800f000c003847308d619ac5ff825d001e2ff400a907310aa103c51f40158cd60d2c586400f800611ac239866b147e003c5a991cf068e045a007c00308d611cc335825d1f4a067c1b04007800611cc2358451000a025c335809501fa26fc02b8a3e8007000c01584bb002a136c3ec80d5000e008c0b483511fe61ad40ba80b5073a003c3208003002a00ac25d84db0fb631fc36382ad22e614642c3841b0745008e001802b0976005426d87d901aa003c320800700460cec8498fff236226340b3875d017a02e401383ef0056000c0078641055a0e7c61a813506c2001c234822300760cc404887850e220ec2013c02b000612ec26d87d901aa008c19d898d017a001c1ce40238006001c011833309ca0e72011c003002a001c091809900463df433a40238056000c0078641026a0d8461a810102460a24146818d02e60294156814708d2088c1d7803b063e024406980550096340c437807b1a150056015813506c2000c0078641000e005478f84690fb21f743f2803b01aa1ed481287050e12162c61a82ad0206088c0808105075e02440b985a900b6029482d911f05863f9c214907721660cec03581670b0a14fc24b812308323e6200ac0070acd000e00381c9002a000c0078659004629cc0e7402380be000a00fc2d906420e3200ac007003e00542db401f815e029400385ff039a000c034866b00560724041911f02d21c1c53e833b03321d0a00ac00300d2003c320802b026a0d840b981210e39000e00385b7002a167c357866b001e190401586590dfa01cc0268003003e3dc465c8067075602fc143804f09c20cec09d812a803f00ac0398cc9001e196408e82b102de066c024821d06ba00041dd868905ee1a640119222800700ac09a8089000e005437e802b00e6003c0be800305ba0b64098866b0c8216dc02686570cb21b8c7b88027050e00f40d382d101a2036c133801f03ee1652013c02b00e6003c3208007004e0eac13d8cb703ba023c6424067800e19ac00a802b0dfa01cc65c8ccd075602fc2ff85cb0719005600381c8801f019c015800f000e1bf403985b70cd604d41b081c9002a31d45514067801e001c16c86fd0056167c3b8838c801f003c015813518ea001c0078027005604d41b0803b0002043403a84bb09b61f948128c59002605e40ea8c43189a029421b823303ad017e015813518e9016e003802b06a216a202ac0070e4501162728180802f139421b401582c201bc328400f801e005c00a840309a600ac25d84db0fb203540598174802b00540074017801e024400ac00700561abc21b80c10b51003e00a80450122015402f801b000e016c01584bb09b61f647b6800f0cc21b3c0708067005612ec00384db0fba1f5c3ec8f6d215a0cec05186610fb631fc167839d1eee1924126866f0d920dbc00b82d5061a004404c827c80bf024402d816100de001c033802b000e0b3c328836f10721992022c02b0976001c26d87d9008a41141f74045805604d42348044802b005407480fb005604d40634015802a024402d8091000e017c033c4e50c8d017e0488451005612ec00384db0fca4094167866500e616c202dc0070dba0b3c1f74015805612ec00384db0fb23db402d805f0806092405985b9019e019c234856703a61b3c343865d0029019e125802b0976001c26d87e5204a0a7407980730a69017e00381cd053a159c07084390b51016e0158007026a035c12481cd0089013e003838d0cd60bf42ff400f800e00ac0c080c10c99001e015800f0976136c3ee8ff90fb203540038121027a247c504400f800e293c02b802a800f001c0158405001d011e1b08dba802b0584351400f8116001e027802b00fe04441718073000e1c7c5b1400780fe00540888007001d0056015811100e60b8c38f88ce801f00ac088807305c604d4007801500060d846248e2b065e0dac0914015822200ac09a8c7502c200540448080802b00ac171813500b6017c00a400f805604441718135063e003c63a805b00be058400ac3610f4e0dac6f784ab0d1a372a007c02b00e60b8c001800f041e084c00a84b118d61a6434b8f8903b10056083869f0d26019c0158073008e124c3628c79198e0704634400f8056) (ReplayFast.packedGroup 6 0xb4020916102ba0054018802f1dd20c0400f80010c8200fc0b68e3d008d0106022802d096604bc02086710086005463183a509560f44077404786b62d22021c3e1002a318a020c007002e071c0e48661097243d2016c01b000e04a400b8041005a0eac02183571dc5010e06c8016805b03dc016402b8036005c015804d00861754284913f0fb23db404983668087005c87181c90dc603f2020c01721c616da00fc01b0d5e01943638247003e20ea01fc01b0d5e019402081510d4a44cc320865d15521b1a018c59f21461b82012c015025200c200bc01b002e007401f859f0a8610da00bc04308a201140cf80ed0036005c012836f200e214c7f0913f07390096012801a808b006c015851306ce0094284404380360054026803181b6042c74b402f80360074252402d9ef60eec27885270a5a01e4045801500a100a60148001048100ae09a8361003600ac33b801d03920e5421b402b803600ac026802d00ca00bc06b8646805f006c35784130182039412587b103b604b2016c5a9019610da015c01b024200c41e68015000a114401f8161005a01a41ad804300ca1abc706802f00560bdc37e85b707260b62015c01500561aac05986711e720b62017c01b00ca12ec26c8f150fb60b5463f8837005d010e00a81350b3e1b3478a86711fb500fe00d801d0af500b600d801518b201cc0028451026a00b42ab83e1074a14d437786fd0d9602fc03284bb020e004412580128063006c02a81290075006e00d8567008e006e01f801b006201d41a6801500120dac06d8e848013046409780850282065406d819d0cb603ac04e80d1001100c61b08030807f006c19780c512962c32018c01b00ea005406d8dba8037005436f807b0cd6012400d8333227e1f9481287dd1ff20114021852f0062491c05d80730b2e19d407a80e705ee19c4046803e805f0054352401b8cd6012434391d10fba1f5c1998649005e0ccc00d80438cd6012489f87df10321f7482a87d70fb63cdc257866d0dbe01ec021852f008a1a1c7e3864900fe030c242826501d219f42c2803300ce197a022c049227e1f6406a84af008a19d408983ee808b067c7f983ee80871b7c03d866b009244fc3f2902505aa04d408180bb00e61cac34380f50ce2023401f8c750252330a01fc049227e1f7c40c87db1e6e12bc0b086a70d5619042ab848501d2019c2d940318cd601240188687066644fc3ee8ff9007e0c0417b852f0cea491c36f403f8cd60124199913f0fb63cdc3ec84af08fe3ad475e8eb900ce017c3628123025212142448ec1086200cc91f83b51c5a1e747b3828d0e2e1e1c36f8ea7066247e41888087017500c63358049066647443ee87d70c9200be07d86de8057037c010cfe300b500760158021003a01bc590402b8032007600e801b005601948308e0d013a02bc8fe402b808a13941eb834d1e3e1f7c40c87db0f661f647b6804f00ca01d4015800f0a723f0c84a90690112091c268816702ca02e43188511084e10ac1cf802f117a3e62012cf1f0fbe2064079401d803a00860e48021030200941ce40218392013c01091d10c861f62012c04f23a21f6c03286491f8e34ac08080a505b605ca010c1c9009e16bc83a913e803b01bc16a801d0d6a0cbc0108095019e20ec4238f6d0f2601c400a82d505ee02bc76b83430da6020c1bc401d80ca00c416a801d007e050417b8b21004a280c4bf8661098201fc026809a807f007401f8ad712fe1e9c2ac8301109e280c58c8b210fae03e201fc01d15ae1abc03a82ec803b005403282d500ea02443f287df0f2620641bf809701d20cec2dc80db0f4e045400e805c806f1a0c6ac4031806201b404c403180da00c406d801b06c2042c6dd403180da00dc00d828905260a5401f902900620d7409984b3016d00c609a8d571c0e35dc6e380310df23f2a01fc2f500da006c14980370c820b540aa800700860d7408888910b5613743ed803f00ca34ac05280608087001c00d822f00860ea405b8111112216ac26e87db0f6631fc047803f8a6a294c1a280d2806f01b414a82890036016401b84a900da00fc0e2823d000a05cc3ad812900fa014c055403f85ea0a4c0368059006e0af406d8a8f013a00fc11f8de70102012c1b081be80b301b40ab817d013a100418180071df23bfc03580db1d2d00de06d810d00b2052c0a680a1006e0a2441980ab81fe16b202cc05901430a4c030406d85261a4c34b806d01b600fc914804080db1a2434c82930d261a5c06e805900c3036c01f4059806e1632020c059005b04a4055401d840e155c02080011d1a082c71385151d4614e40a18cf3005a3a0406380611c8a070400e87330e721cec39e8f970f0e1e7c3ea91511a5e0284745803f1d4a0cdc07191cd00d9038e1db86490ad5031e10385570082031c0508123089e04a41e640c7840e3a8c151820b1c4e050c679802d007e3a946a087331f2e031c72281c122a2133418e8d2e818f081c0a180a3214a45b41ac4061818e018405181b8818f081c0a1916b06b101be03a806f012e390c06340ab824600041e68286813f0f3409140478156027c02340ab808e142c51f4047808e2d644e280ab180a2ffc2a18b10818b05a41a080c481572ffc0978007023213745a487e500d240940558b10808f04d403a801501b6011a001c0e3000504ce811800280a3)) (q (ReplayFast.packedGroup 5 0x2605285570012006c0038005000601d422885b9004620747f0870d1e3e210c591400980120f342274009800e006c00280a500060e1c03a8451016603c44638707034624fc06a87c316ca004433884428007001c00d8075009a00ec004800b000605ac7bd80db003e33c2001c00b0012000c06d80070036001402680751cfa309c7488d591ef6007c7438cf1073e106c01988e51cb200348c087e8801b001c0c38169062e005c20880b9016a1ca48c48c730e9e0494375400b800e006c0048003009a00ec03a8211042a082c7bd8e7d184e3a1c6788e59073e029c054841d030e00346ac800b00320d040b48317002e104456380b301721ca42018c73075604940844019803600147bd8e8703d20a343a790611d2a209c28e80370ca9005e0038169228a0c5c46c400d803601340b6803a8017001c00d804d00ea396473e80771cdd002606d801b0016013401d80090a5a02c40a1811c80170014003801b0006013401d807501b639f47438e23073e14840c180350016003472c81f3014a05ac6ac84610e661ce439d8f790e2e1e1c3cf8337068205a418b86f1016a1b940f68125082a31cc394872d22e61c2c1db8d2d021d0036003801b000a013403a8e231cfa1db4003801b000a01d4026814319e210742c88e23006a060c290839f184e39f40b4803908c234a439987390dca3ea40928c730e52035420887d906261af435f80911cde1f4400c85370c9e3a5429584f68017006c02680db007600260b7821e8007000c004800b001a036c00d8007000a013403a8e7d1d0e1db4711400d81b6006c003800b009a00ec03a8e87073e003467886b1015a05ac10a898111ca059c0b280cd1ab23a4471f8e59009600cc0c28380801b006c003804d00ea3a1c1cf800b017a0d2405380a9003e082c72c8187001a1cb42a8817b02ca049c379875303de160c08b400d8036001c0268075003e082c72c8e87084a1c2c40c8ffd00d209cc2ab80e1007a08e471f400b800e006c05e8349009a00ec03a81691fe61ac439680a50e1620647fe8069001609cc01c8e87003e155c070820b084a00f471f82391cb1002e00d8007009a01d403181891dc6155c212800e801302f40044003817a002400d804d0076002c0b780028017003400580cc801b00348d6400b801646b2004c01b000e01d402680db1a51000e7bd8002800b046c00a801b000e0cbc00e80050602002400d800700ca0dac3d38eeb029e0082004c007000a0cbc00440058036001c1978075003a01941b080051c1a36ec00b8129040e04ac0b080c905820daa015c0151d2d007e00d91df1d21005e094809e800f005c0158045000e) (q (ReplayFast.packedGroup 3 0x302a000c00b00120f3400a80010146036c003800500ea3a746dd8e8106c212cc01480690f3245b473c8e4506e2072c52781051411000600d80070006002c00a800100ea0032005c009079a029406d80150036001c00280751b760d84259802900d21cdc2f08e790346293c16b8c6316c9002600a80090016036c009400b800e000c1ad80750016036c647400b80360014003800306c200441d283e108a20d6c1fa80090016029c2ab807501b60d64617811d0262165c105816d1d46003c72d811f103e11ec8be87931c8a34ec1bf4011800e006c00183f5001201d4057800d81b630ba005c007001201d400a80db19e5) (ReplayFast.packedGroup 1 0x2009c012400181b60004001810b024600aa001c0490006015c00d4003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30107 : (runProg 6 (evenMask 217) (s30107,get4 s30107 0) p30107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h63 h64 h78 h79 h84 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1094 u87 87),(R (R (R Z5334 u84 84) u87 87) u106 106),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1881,(R Z5832 u102 102),Z1881,Z1881⟩,⟨Z2870,(R Z7388 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4307 u84 84) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1287 90),(R Z5455 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6819,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z3075 u64 64),(R (R Z7659 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z459,(R Z4583 u126 126),Z459,Z459⟩,⟨(R u90 Z1455 90),(R Z5552 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u113 Z2515 113),(R Z7036 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R Z7841 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R Z4975 u87 87),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨Z1656,Z5721,Z1656,Z1656⟩,⟨(R Z2680 u84 84),(R (R Z7311 u16 16) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3598⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z1149,(R (R Z5367 u84 84) u106 106),Z1149,Z1149⟩,⟨Z1956,Z5989,Z1956,Z1956⟩,⟨Z2886,Z7424,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),(R Z4375 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5473 u22 22) u102 102),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2229 107),Z6845,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3098,(R Z7684 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z4656 u112 112),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1490,(R (R Z5578 u87 87) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2532 49),Z7083,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3436⟩,⟨⟨Z936,(R Z5007 u112 112),Z936,Z936⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5744 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2755,(R Z7328 u16 16),Z2755,Z2755⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1166,(R (R Z5393 u84 84) u102 102),Z1166,Z1166⟩,⟨(R Z2022 u47 47),(R Z6766 u16 16),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2946,Z7507,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4414 u87 87) u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1398,(R (R Z5500 u22 22) u112 112),Z1398,Z1398⟩,⟨(R u43 Z2252 43),Z6872,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3165,(R Z7768 u64 64),Z3165,Z3165⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4703 u112 112) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u15 Z1575 15),Z5669,(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u49 Z2588 49),Z7160,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3500⟩,⟨⟨Z993,(R Z5032 u102 102),Z993,Z993⟩,⟨(R Z1781 u106 106),(R (R Z5774 u106 106) u112 112),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2797,(R Z7347 u16 16),Z2797,Z2797⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4104 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1242,(R (R (R Z5425 u22 22) u87 87) u106 106),Z1242,Z1242⟩,⟨Z2060,(R Z6784 u94 94),Z2060,Z2060⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7596 u64 64),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u8 Z360 8),Z4517,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1423,(R Z5533 u87 87),Z1423,Z1423⟩,⟨(R u49 Z2490 49),(R Z6924 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R Z7796 u64 64) u94 94),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z616,(R Z4955 u22 22),Z616,Z616⟩,⟨Z1599,(R Z5698 u112 112),Z1599,Z1599⟩,⟨Z2647,(R Z7295 u16 16),Z2647,Z2647⟩,Z3553⟩,⟨⟨Z1009,(R (R Z5316 u22 22) u84 84),Z1009,Z1009⟩,⟨Z1858,(R Z5804 u106 106),Z1858,Z1858⟩,⟨Z2843,(R (R Z7368 u16 16) u94 94),Z2843,Z2843⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(R (R (R Z5338 u84 84) u87 87) u126 126),Z1127,Z1127⟩,⟨Z1885,(R Z5844 u112 112),Z1885,Z1885⟩,⟨Z2874,(R Z7392 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4325 u22 22),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1337 90),(R (R Z5459 u22 22) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2178 u46 46),Z6824,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3082,Z7668,Z3082,Z3082⟩⟩,⟨⟨(R Z481 u14 14),(R Z4599 u106 106),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1467,(R (R Z5557 u87 87) u126 126),Z1467,Z1467⟩,⟨(R u113 Z2519 113),(R Z7057 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3393,(R Z7847 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4992,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1660,(R (R Z5726 u102 102) u106 106),Z1660,Z1660⟩,⟨(R u49 Z2688 49),(R Z7315 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1153,(R (R Z5371 u84 84) u126 126),Z1153,Z1153⟩,⟨(R Z1965 u46 46),(R Z6715 u16 16),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2890,(R Z7444 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u8 Z260 8),(R Z4380 u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1365,(R (R Z5481 u22 22) u102 102),Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R Z6851 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3102,(R Z7701 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R Z4676 u106 106) u112 112),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R Z5584 u87 87) u126 126),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2552 113),Z7112,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨Z959,Z5012,Z959,Z959⟩,⟨Z1731,(R Z5750 u126 126),Z1731,Z1731⟩,⟨(R Z2760 u22 22),(R Z7333 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3654⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z1173,(R (R (R Z5406 u84 84) u106 106) u126 126),Z1173,Z1173⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R Z6770 u16 16) u94 94),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2958,Z7526,Z2958,Z2958⟩⟩,⟨⟨(R u15 Z318 15),Z4488,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1403,(R (R Z5506 u22 22) u126 126),Z1403,Z1403⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6877 u64 64),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7781 u64 64) u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z597,(R Z4724 u126 126),Z597,Z597⟩,⟨(R u15 Z1580 15),Z5676,(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R u113 Z2604 113),(R Z7174 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3510⟩,⟨⟨Z997,(R (R Z5042 u106 106) u112 112),Z997,Z997⟩,⟨(R u43 Z1792 43),(R Z5779 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u63 Z2805 63),(R (R Z7353 u16 16) u94 94),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3722⟩⟩,⟨⟨⟨Z141,(R (R Z4254 u22 22) u84 84),Z141,Z141⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R (R Z5429 u22 22) u87 87) u126 126),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2064 8),Z6791,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7611 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4548 u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1433,(R Z5538 u87 87),Z1433,Z1433⟩,⟨(R u49 Z2495 49),(R Z6930 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3320,(R Z7807 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R (R Z4961 u22 22) u112 112),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5703 u126 126),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨Z2651,(R Z7299 u16 16),Z2651,Z2651⟩,Z3561⟩,⟨⟨(R Z1063 u22 22),(R (R Z5320 u22 22) u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1863,(R (R Z5809 u112 112) u126 126),Z1863,Z1863⟩,⟨Z2850,(R Z7373 u16 16),Z2850,Z2850⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R (R Z5357 u84 84) u106 106),Z1134,Z1134⟩,⟨Z1889,(R (R Z5854 u106 106) u112 112),Z1889,Z1889⟩,⟨Z2878,(R (R Z7396 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4338 u22 22) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1347 90),(R Z5464 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2214 43),Z6829,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3089,Z7674,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z486 78),(R Z4624 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1472,(R (R (R Z5564 u87 87) u102 102) u126 126),Z1472,Z1472⟩,⟨(R u49 Z2524 49),(R Z7061 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4998,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1670,(R Z5732 u106 106),Z1670,Z1670⟩,⟨(R u113 Z2714 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1157,(R (R Z5377 u84 84) u112 112),Z1157,Z1157⟩,⟨Z1996,(R Z6732 u16 16),Z1996,Z1996⟩,⟨(R u49 Z2895 49),(R Z7457 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4392 u87 87) u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1385,(R (R Z5485 u22 22) u102 102),Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z6857,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3111 45),(R Z7733 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4693 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5656,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2556 113),Z7129,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5017,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1749,(R (R Z5762 u102 102) u106 106),Z1749,Z1749⟩,⟨(R Z2782 u126 126),(R Z7337 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1209 8),(R Z5412 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2049,(R Z6774 u16 16),Z2049,Z2049⟩,⟨(R Z2970 u26 26),(R (R Z7538 u64 64) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4495 u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1410,(R (R Z5524 u87 87) u102 102),Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R Z6885 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7786 u64 64) u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z608,(R Z4941 u84 84),Z608,Z608⟩,⟨(R u63 Z1585 63),(R (R Z5681 u102 102) u106 106),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2616 113),(R Z7182 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3522⟩,⟨⟨Z1001,(R Z5047 u112 112),Z1001,Z1001⟩,⟨(R u107 Z1819 107),(R Z5784 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2834 u127 127),(R Z7357 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4274 u84 84),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1275 u26 26),(R (R Z5446 u22 22) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2068 8),(R Z6797 u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u107 Z3035 107),Z7645,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4561,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1439 u26 26),(R (R Z5543 u87 87) u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u113 Z2506 113),Z6976,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3324,(R Z7829 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R Z4967 u87 87),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1626,(R Z5711 u106 106),Z1626,Z1626⟩,⟨Z2665,(R Z7303 u16 16),Z2665,Z2665⟩,Z3579⟩,⟨⟨Z1068,(R (R Z5324 u22 22) u84 84),Z1068,Z1068⟩,⟨Z1873,(R Z5819 u102 102),Z1873,Z1873⟩,⟨Z2859,(R Z7377 u16 16),Z2859,Z2859⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u94 94),(R (R Z5361 u84 84) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1913,(R Z5863 u112 112),Z1913,Z1913⟩,⟨Z2882,(R Z7402 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4352 u22 22) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5468 u22 22) u112 112),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2223 43),Z6841,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3094,Z7678,Z3094,Z3094⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4636 u102 102),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1477,(R (R (R Z5572 u87 87) u106 106) u112 112),Z1477,Z1477⟩,⟨(R u49 Z2528 49),(R Z7065 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3418⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5003,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1674 u94 94),(R Z5739 u106 106),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2736,(R (R Z7323 u16 16) u94 94),Z2736,Z2736⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,(R (R Z5384 u84 84) u106 106),Z1161,Z1161⟩,⟨(R Z2017 u47 47),Z6754,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2921 113),(R Z7482 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R (R Z4404 u87 87) u112 112),(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1393,(R (R Z5495 u22 22) u106 106),Z1393,Z1393⟩,⟨(R u43 Z2248 43),(R Z6868 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7758 u64 64),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z579,(R Z4698 u112 112),Z579,Z579⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5661 u126 126),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2576 49),Z7145,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3493⟩,⟨⟨(R Z988 u87 87),(R Z5024 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,(R (R Z5766 u102 102) u126 126),Z1756,Z1756⟩,⟨Z2787,(R Z7341 u16 16),Z2787,Z2787⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,(R (R Z5421 u22 22) u87 87),Z1219,Z1219⟩,⟨(R u8 Z2053 8),(R (R Z6778 u16 16) u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u90 Z2987 90),Z7572,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4505 u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1419,(R Z5528 u87 87),Z1419,Z1419⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z6920 u16 16),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3308,(R Z7791 u94 94),Z3308,Z3308⟩⟩,⟨⟨Z612,(R Z4949 u84 84),Z612,Z612⟩,⟨(R u15 Z1589 15),(R (R Z5685 u102 102) u126 126),(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨Z2633,Z7232,Z2633,Z2633⟩,Z3540⟩,⟨⟨Z1005,(R Z5052 u126 126),Z1005,Z1005⟩,⟨Z1849,(R (R Z5791 u102 102) u112 112),Z1849,Z1849⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7363 u16 16) u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,Z3758⟩⟩,⟨⟨⟨Z161,(R (R Z4293 u84 84) u112 112),Z161,Z161⟩,⟨(R u90 Z1281 90),(R Z5450 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),Z6804,(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨Z3067,(R Z7651 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u1 Z420 1),(R Z4572 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1446,(R Z5547 u87 87),Z1446,Z1446⟩,⟨(R u113 Z2510 113),(R Z7015 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3331,(R Z7836 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R (R Z4971 u87 87) u102 102),(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨(R Z1647 u64 64),(R Z5715 u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2676 u84 84),(R Z7307 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3585⟩,⟨⟨Z1088,(R (R Z5330 u84 84) u87 87),Z1088,Z1088⟩,⟨Z1877,(R (R (R Z5826 u102 102) u106 106) u126 126),Z1877,Z1877⟩,⟨(R Z2866 u64 64),(R Z7384 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1122,(R (R (R Z5335 u84 84) u87 87) u112 112),Z1122,Z1122⟩,⟨Z1882,(R (R Z5833 u102 102) u126 126),Z1882,Z1882⟩,⟨Z2871,(R Z7389 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4313 u22 22) u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1306,(R (R Z5456 u22 22) u102 102),Z1306,Z1306⟩,⟨Z2175,(R Z6820 u94 94),Z2175,Z2175⟩,⟨(R Z3077 u64 64),Z7663,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z463,(R Z4584 u126 126),Z463,Z463⟩,⟨Z1458,(R (R Z5553 u87 87) u106 106),Z1458,Z1458⟩,⟨(R u113 Z2516 113),(R Z7053 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,(R Z7842 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4976 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1657,Z5722,Z1657,Z1657⟩,⟨Z2681,(R Z7312 u16 16),Z2681,Z2681⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1150,(R (R Z5368 u84 84) u112 112),Z1150,Z1150⟩,⟨Z1959,Z6005,Z1959,Z1959⟩,⟨Z2887,Z7428,Z2887,Z2887⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z4376 u87 87),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1360,(R (R Z5475 u22 22) u106 106),Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z6846,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3099,(R Z7686 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u43 Z522 43),Z4660,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1492,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1492,Z1492⟩,⟨(R u113 Z2549 113),Z7087,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3437⟩,⟨⟨Z941,Z5008,Z941,Z941⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5745 u112 112) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2756 u22 22),(R Z7330 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z5394 u84 84) u102 102),Z1167,Z1167⟩,⟨Z2029,(R Z6767 u16 16),Z2029,Z2029⟩,⟨Z2947,Z7509,Z2947,Z2947⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4416 u87 87) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1399,(R (R (R Z5501 u22 22) u112 112) u126 126),Z1399,Z1399⟩,⟨(R u107 Z2276 107),(R Z6873 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3167,(R Z7772 u94 94),Z3167,Z3167⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4704 u112 112) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 Z1576 63),(R Z5670 u126 126),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2591 49),(R Z7166 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3501⟩,⟨⟨Z994,(R Z5033 u102 102),Z994,Z994⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5775 u106 106),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u63 Z2801 63),(R Z7348 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z5426 u22 22) u87 87) u112 112),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2061,Z6787,Z2061,Z2061⟩,⟨(R u43 Z3007 43),(R Z7601 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u8 Z363 8),Z4519,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1430,(R (R Z5534 u87 87) u102 102),Z1430,Z1430⟩,⟨(R u49 Z2491 49),(R Z6926 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3316 u112 112) u126 126),Z7797,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z617,(R Z4956 u22 22),Z617,Z617⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5699 u112 112),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨Z2648,(R Z7296 u16 16),Z2648,Z2648⟩,Z3557⟩,⟨⟨Z1012,(R (R Z5317 u22 22) u84 84),Z1012,Z1012⟩,⟨Z1859,(R (R Z5805 u106 106) u126 126),Z1859,Z1859⟩,⟨Z2844,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2844,Z2844⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,(R Z5352 u84 84),Z1128,Z1128⟩,⟨Z1886,(R (R Z5845 u112 112) u126 126),Z1886,Z1886⟩,⟨Z2875,(R Z7393 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z194,(R Z4327 u22 22),Z194,Z194⟩,⟨(R u90 Z1341 90),(R Z5460 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2210 43),Z6825,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3083,Z7669,Z3083,Z3083⟩⟩,⟨⟨(R Z483 u26 26),(R Z4604 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1468,(R (R (R Z5560 u87 87) u102 102) u106 106),Z1468,Z1468⟩,⟨(R u113 Z2521 113),(R Z7058 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R Z7848 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4994 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1661,(R (R Z5727 u102 102) u112 112),Z1661,Z1661⟩,⟨(R u49 Z2694 49),(R Z7316 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,(R Z5373 u84 84),Z1154,Z1154⟩,⟨(R Z1967 u46 46),Z6721,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2891,Z7448,Z2891,Z2891⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4384 u87 87),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1368,(R (R (R Z5482 u22 22) u102 102) u106 106),Z1368,Z1368⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z6852 u94 94),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3103,(R (R Z7704 u64 64) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R u107 Z542 107),(R Z4680 u106 106),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),Z5653,(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2553 113),Z7114,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩,⟨⟨Z960,(R Z5013 u102 102),Z960,Z960⟩,⟨Z1742,(R Z5753 u102 102),Z1742,Z1742⟩,⟨Z2764,(R (R Z7334 u16 16) u94 94),Z2764,Z2764⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1201,(R (R Z5408 u84 84) u112 112),Z1201,Z1201⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z6771 u16 16),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2960,(R Z7530 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u15 Z320 15),(R Z4492 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,(R Z5521 u87 87),Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R Z6880 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7782 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4937 u22 22) u84 84),Z599,Z599⟩,⟨(R u63 Z1581 63),Z5677,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2605 113),(R Z7176 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3517⟩,⟨⟨Z998,(R Z5043 u106 106),Z998,Z998⟩,⟨Z1807,(R Z5780 u112 112),Z1807,Z1807⟩,⟨(R u63 Z2807 63),(R Z7354 u16 16),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3724⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4265 u84 84),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5443 u22 22),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R u8 Z2065 8),(R Z6792 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7626 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u8 Z372 8),Z4556,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1434 u26 26),(R Z5539 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u49 Z2496 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3321,(R Z7814 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z708 78),(R Z4962 u22 22),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5708,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨Z2652,(R Z7300 u16 16),Z2652,Z2652⟩,Z3572⟩,⟨⟨(R Z1064 u22 22),(R (R (R Z5321 u22 22) u84 84) u106 106),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1864,(R Z5812 u126 126),Z1864,Z1864⟩,⟨Z2852,(R Z7374 u16 16),Z2852,Z2852⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R Z5358 u84 84) u112 112),Z1137,Z1137⟩,⟨(R u45 Z1892 45),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2879,(R (R Z7397 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4349 u22 22) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1348 90),(R (R Z5465 u22 22) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2216 43),Z6833,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3091,Z7675,Z3091,Z3091⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4628 u102 102) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1473,(R (R Z5567 u87 87) u112 112),Z1473,Z1473⟩,⟨(R u49 Z2525 49),(R Z7062 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3413⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4999,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1671,(R Z5733 u112 112),Z1671,Z1671⟩,⟨(R u113 Z2720 113),(R Z7320 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R Z5378 u84 84),Z1158,Z1158⟩,⟨Z2006,Z6738,Z2006,Z2006⟩,⟨(R u49 Z2902 49),(R (R Z7460 u64 64) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z300,(R Z4396 u87 87),Z300,Z300⟩,⟨Z1387,(R (R (R Z5486 u22 22) u102 102) u126 126),Z1387,Z1387⟩,⟨(R u43 Z2245 43),Z6858,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3113 45),(R Z7737 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4694 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5657 u106 106),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u113 Z2557 113),(R Z7136 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5018,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1751,(R (R Z5763 u102 102) u112 112),Z1751,Z1751⟩,⟨(R Z2783 u102 102),(R Z7338 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,(R (R Z5415 u84 84) u126 126),Z1210,Z1210⟩,⟨Z2050,(R Z6775 u16 16),Z2050,Z2050⟩,⟨(R Z2971 u26 26),(R Z7556 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4496 u112 112),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1411,(R Z5525 u87 87),Z1411,Z1411⟩,⟨(R u45 Z2311 45),(R Z6900 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7787 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z609,(R Z4942 u84 84),Z609,Z609⟩,⟨(R u15 Z1586 15),(R (R Z5682 u102 102) u112 112),(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨(R u113 Z2617 113),(R Z7183 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3524⟩,⟨⟨Z1002,(R Z5048 u112 112),Z1002,Z1002⟩,⟨Z1833,(R Z5786 u126 126),Z1833,Z1833⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7358 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4277 u84 84),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1276 u26 26),(R Z5447 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2069 8),Z6800,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u107 Z3041 107),Z7646,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4564,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1440 90),(R Z5544 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2507 113),(R Z6981 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z7832 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),(R Z4968 u87 87),(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,⟨Z1627,(R Z5712 u112 112),Z1627,Z1627⟩,⟨Z2666,(R Z7304 u16 16),Z2666,Z2666⟩,Z3581⟩,⟨⟨Z1076,(R (R (R Z5325 u22 22) u84 84) u126 126),Z1076,Z1076⟩,⟨Z1874,(R (R (R Z5823 u102 102) u106 106) u112 112),Z1874,Z1874⟩,⟨Z2863,(R Z7381 u16 16),Z2863,Z2863⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u94 94),(R Z5363 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1949,(R (R Z5864 u112 112) u126 126),Z1949,Z1949⟩,⟨Z2883,Z7406,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z213 1),(R Z4357 u22 22),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5469 u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2224 43),Z6842,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3095,Z7679,Z3095,Z3095⟩⟩,⟨⟨(R u90 Z499 90),(R Z4640 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1480,(R (R Z5573 u87 87) u106 106),Z1480,Z1480⟩,⟨(R u49 Z2529 49),(R Z7066 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩,⟨⟨(R u90 Z926 90),(R Z5004 u102 102),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1675 u94 94),(R Z5740 u106 106),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2745,(R Z7324 u16 16),Z2745,Z2745⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1162,(R (R Z5385 u84 84) u112 112),Z1162,Z1162⟩,⟨(R Z2018 u47 47),Z6758,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2928 113),(R Z7488 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z306 8),(R Z4408 u87 87),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1394,(R (R Z5496 u22 22) u106 106),Z1394,Z1394⟩,⟨(R u43 Z2249 43),Z6869,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7762 u64 64),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4700 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1572,(R Z5664 u102 102),Z1572,Z1572⟩,⟨(R u49 Z2578 49),Z7149,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3495⟩,⟨⟨Z990,(R Z5027 u126 126),Z990,Z990⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z5769 u112 112),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R u63 Z2789 63),(R (R Z7342 u16 16) u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1220 8),(R (R Z5422 u22 22) u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2056 8),Z6779,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7577 u64 64),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4507 u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1420,(R Z5529 u87 87),Z1420,Z1420⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6921 u16 16),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3311 u112 112) u126 126) u127 127),(R Z7792 u94 94),(R (R (R Z3311 u112 112) u126 126) u127 127),(R (R (R Z3311 u112 112) u126 126) u127 127)⟩⟩,⟨⟨Z613,(R (R Z4950 u84 84) u126 126),Z613,Z613⟩,⟨(R u63 Z1590 63),(R Z5688 u112 112),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2637,(R Z7261 u94 94),Z2637,Z2637⟩,Z3545⟩,⟨⟨Z1006,(R Z5054 u126 126),Z1006,Z1006⟩,⟨Z1850,(R Z5792 u102 102),Z1850,Z1850⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7364 u16 16) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,Z3759⟩⟩,⟨⟨⟨Z165,(R (R Z4295 u84 84) u112 112),Z165,Z165⟩,⟨(R u90 Z1283 90),(R Z5451 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6805 u64 64),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z3068,(R Z7652 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4576,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1449,(R Z5548 u87 87),Z1449,Z1449⟩,⟨(R u113 Z2511 113),(R Z7030 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7837,Z3339,Z3339⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R Z4972 u87 87),(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5717 u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2677 u84 84),(R Z7308 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3589⟩,⟨⟨(R Z1089 u87 87),(R (R Z5331 u84 84) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1878,(R (R Z5828 u102 102) u112 112),Z1878,Z1878⟩,⟨Z2867,(R Z7385 u16 16),Z2867,Z2867⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3814,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1124,(R (R Z5336 u84 84) u87 87),Z1124,Z1124⟩,⟨Z1883,(R (R Z5835 u102 102) u126 126),Z1883,Z1883⟩,⟨Z2872,(R Z7390 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4321 u22 22),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1335 90),(R Z5457 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2176 u46 46),Z6822,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z3078 u64 64),(R Z7666 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z474,(R Z4589 u102 102),Z474,Z474⟩,⟨(R Z1464 u84 84),(R (R Z5554 u87 87) u112 112),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u113 Z2517 113),(R Z7055 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3380,Z7843,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4977 u87 87) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1658,(R Z5723 u126 126),Z1658,Z1658⟩,⟨(R u49 Z2682 49),(R Z7313 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1151,(R Z5369 u84 84),Z1151,Z1151⟩,⟨Z1962,(R Z6269 u16 16),Z1962,Z1962⟩,⟨Z2888,Z7429,Z2888,Z2888⟩⟩,⟨⟨Z247,(R Z4377 u87 87),Z247,Z247⟩,⟨Z1361,(R (R Z5476 u22 22) u112 112),Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R Z6847 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3100,(R Z7687 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4664,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1503,(R Z5581 u87 87),Z1503,Z1503⟩,⟨(R u113 Z2550 113),Z7108,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3439⟩,⟨⟨Z957,Z5009,Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5747,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2757 u22 22),(R (R Z7331 u16 16) u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1169,(R (R Z5398 u84 84) u112 112),Z1169,Z1169⟩,⟨Z2032,(R Z6768 u16 16),Z2032,Z2032⟩,⟨Z2949,(R Z7511 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u15 Z315 15),Z4476,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1400,(R Z5503 u22 22),Z1400,Z1400⟩,⟨(R u107 Z2277 107),Z6874,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3176,(R (R Z7775 u64 64) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z593,Z4712,Z593,Z593⟩,⟨(R u15 Z1578 15),(R Z5674 u106 106),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u113 Z2602 113),(R Z7169 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3505⟩,⟨⟨Z995,(R (R Z5034 u102 102) u126 126),Z995,Z995⟩,⟨Z1784,(R Z5776 u106 106),Z1784,Z1784⟩,⟨(R u63 Z2802 63),(R Z7349 u16 16),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R Z5427 u22 22) u87 87),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u8 Z2062 8),Z6788,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u43 Z3009 43),(R (R Z7604 u64 64) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4533 u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1431,(R (R Z5536 u87 87) u106 106),Z1431,Z1431⟩,⟨(R u49 Z2492 49),(R Z6927 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3317,Z7798,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z4957 u22 22),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5700 u112 112) u126 126),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2649,(R Z7297 u16 16),Z2649,Z2649⟩,Z3559⟩,⟨⟨Z1042,(R (R Z5318 u22 22) u84 84),Z1042,Z1042⟩,⟨Z1860,(R Z5807 u112 112),Z1860,Z1860⟩,⟨Z2846,(R Z7371 u16 16),Z2846,Z2846⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,(R Z5353 u84 84),Z1131,Z1131⟩,⟨Z1887,(R Z5850 u126 126),Z1887,Z1887⟩,⟨Z2876,(R (R Z7394 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z195 1),(R Z4329 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1342 90),(R Z5461 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2212 43),Z6827,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3085,(R Z7672 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4612,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1469,(R (R (R Z5561 u87 87) u102 102) u112 112),Z1469,Z1469⟩,⟨Z2522,(R (R Z7059 u16 16) u94 94),Z2522,Z2522⟩,⟨Z3397,(R Z7850 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4996 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1668,(R Z5729 u102 102),Z1668,Z1668⟩,⟨(R u49 Z2700 49),(R Z7317 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,(R (R Z5374 u84 84) u102 102),Z1155,Z1155⟩,⟨(R Z1968 u46 46),Z6725,(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2892,(R Z7452 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z281 78),(R Z4385 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1371,(R (R (R Z5483 u22 22) u102 102) u112 112),Z1371,Z1371⟩,⟨Z2242,(R (R Z6855 u64 64) u94 94),Z2242,Z2242⟩,⟨Z3104,Z7708,Z3104,Z3104⟩⟩,⟨⟨(R u107 Z547 107),(R Z4684 u106 106),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),Z5654,(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨(R u113 Z2554 113),Z7116,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3464⟩,⟨⟨Z962,(R Z5015 u106 106),Z962,Z962⟩,⟨Z1746,(R Z5756 u112 112),Z1746,Z1746⟩,⟨Z2773,(R Z7335 u16 16),Z2773,Z2773⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1206,(R (R Z5409 u84 84) u112 112),Z1206,Z1206⟩,⟨(R Z2047 u111 111),(R Z6772 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2963,(R Z7534 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4493 u112 112),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1408,(R Z5522 u87 87),Z1408,Z1408⟩,⟨(R u45 Z2308 45),(R Z6882 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7783 u94 94),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4938 u84 84) u87 87),Z605,Z605⟩,⟨(R u63 (R u15 Z1582 15) 63),(R Z5678 u126 126),(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R u113 Z2613 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3519⟩,⟨⟨Z999,(R Z5044 u106 106),Z999,Z999⟩,⟨(R u107 Z1815 107),(R (R Z5781 u112 112) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2810,(R Z7355 u16 16),Z2810,Z2810⟩,Z3733⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z4267 u84 84),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5444 u22 22),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2066,Z6794,Z2066,Z2066⟩,⟨(R u107 Z3028 107),(R Z7632 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4557 u102 102),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1435 u26 26),(R (R Z5540 u87 87) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u49 Z2499 49),(R Z6945 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3322,(R Z7817 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R Z4963 u22 22),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5709 u102 102),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨Z2659,(R Z7301 u16 16),Z2659,Z2659⟩,Z3575⟩,⟨⟨(R Z1065 u22 22),(R (R (R Z5322 u22 22) u84 84) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1866,(R Z5814 u126 126),Z1866,Z1866⟩,⟨Z2853,(R Z7375 u16 16),Z2853,Z2853⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R Z5359 u84 84),Z1140,Z1140⟩,⟨(R u45 Z1898 45),(R (R Z5858 u106 106) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2880,Z7399,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4350 u22 22) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1349 90),(R Z5466 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2217 43),(R Z6839 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3092,Z7676,Z3092,Z3092⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4630 u102 102) u112 112),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1474,(R Z5569 u87 87),Z1474,Z1474⟩,⟨(R u49 Z2526 49),(R Z7063 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3415⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5000 u126 126),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1672 u94 94),Z5734,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z7321 u16 16),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1159,(R Z5379 u84 84),Z1159,Z1159⟩,⟨Z2008,Z6742,Z2008,Z2008⟩,⟨(R u49 Z2911 49),(R Z7478 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z4401 u87 87) u112 112),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1388,(R (R Z5489 u22 22) u112 112),Z1388,Z1388⟩,⟨(R u43 Z2246 43),(R Z6862 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3115 45),(R (R Z7740 u64 64) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z565,(R Z4695 u112 112),Z565,Z565⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5658 u112 112),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u113 Z2558 113),(R Z7141 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5019 u126 126),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1754,(R Z5764 u102 102),Z1754,Z1754⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7339 u16 16),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1211 8),(R (R Z5419 u22 22) u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2051,(R Z6776 u16 16),Z2051,Z2051⟩,⟨(R Z2972 u26 26),(R Z7560 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4498,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1413,(R (R Z5526 u87 87) u106 106),Z1413,Z1413⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z6917 u16 16),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7788 u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z610,(R (R Z4947 u84 84) u112 112),Z610,Z610⟩,⟨(R u63 Z1587 63),(R Z5683 u102 102),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2626,(R Z7186 u16 16),Z2626,Z2626⟩,Z3525⟩,⟨⟨Z1003,(R (R Z5049 u112 112) u126 126),Z1003,Z1003⟩,⟨Z1837,(R Z5789 u102 102),Z1837,Z1837⟩,⟨(R Z2836 u87 87),(R (R Z7361 u16 16) u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3741⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4288 u84 84),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1278 u26 26),(R (R Z5448 u22 22) u106 106),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2081,Z6801,Z2081,Z2081⟩,⟨(R u107 Z3045 107),Z7647,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4568 u106 106),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1442 90),(R (R Z5545 u87 87) u106 106),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2508 113),(R Z7005 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,Z7833,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R Z4969 u87 87),(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1630,Z5713,Z1630,Z1630⟩,⟨Z2668,(R Z7305 u16 16),Z2668,Z2668⟩,Z3582⟩,⟨⟨Z1077,(R (R Z5328 u84 84) u87 87),Z1077,Z1077⟩,⟨Z1875,(R (R Z5824 u102 102) u106 106),Z1875,Z1875⟩,⟨(R Z2864 u64 64),(R (R Z7382 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1146 u94 94),(R Z5364 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1950,(R (R Z5866 u112 112) u126 126),Z1950,Z1950⟩,⟨Z2884,Z7407,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z221 65),(R Z4359 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5470 u22 22),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6843,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3096,(R Z7681 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4644 u102 102) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1481,(R (R Z5574 u87 87) u106 106),Z1481,Z1481⟩,⟨(R u49 Z2530 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩,⟨⟨(R u90 Z927 90),Z5005,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1677 u94 94),(R (R Z5741 u106 106) u126 126),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2748,(R Z7326 u16 16),Z2748,Z2748⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1163,(R (R Z5388 u84 84) u126 126),Z1163,Z1163⟩,⟨(R Z2020 u47 47),(R Z6764 u16 16),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u113 Z2934 113),Z7489,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R Z4409 u87 87),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1395,(R (R (R Z5497 u22 22) u106 106) u126 126),Z1395,Z1395⟩,⟨(R u43 Z2250 43),Z6870,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3124 45),(R Z7765 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4701 u112 112) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1573,(R Z5667 u112 112),Z1573,Z1573⟩,⟨(R u49 Z2579 49),(R Z7151 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩,⟨⟨Z991,(R (R Z5030 u102 102) u106 106),Z991,Z991⟩,⟨(R (R Z1779 u102 102) u106 106),Z5771,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R u63 Z2795 63),(R (R Z7344 u16 16) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4092 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5423 u22 22) u87 87) u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2058 8),Z6781,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2999,Z7584,Z2999,Z2999⟩⟩,⟨⟨(R u8 Z357 8),(R Z4508 u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1421,(R (R Z5530 u87 87) u126 126),Z1421,Z1421⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6922 u16 16),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3313 u112 112) u126 126) u127 127),(R (R Z7793 u64 64) u94 94),(R (R (R Z3313 u112 112) u126 126) u127 127),(R (R (R Z3313 u112 112) u126 126) u127 127)⟩⟩,⟨⟨Z614,(R (R Z4952 u22 22) u87 87),Z614,Z614⟩,⟨(R u63 (R u15 Z1591 15) 63),(R (R Z5693 u106 106) u112 112),(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨Z2645,(R Z7292 u64 64),Z2645,Z2645⟩,Z3546⟩,⟨⟨Z1007,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1007,Z1007⟩,⟨Z1853,(R Z5797 u112 112),Z1853,Z1853⟩,⟨Z2840,(R (R Z7365 u16 16) u94 94),Z2840,Z2840⟩,Z3760⟩⟩,⟨⟨⟨Z176,(R Z4304 u84 84),Z176,Z176⟩,⟨(R u90 Z1284 90),(R (R Z5452 u22 22) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),Z6808,(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R Z3073 u64 64),(R Z7654 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4580,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1451 90),(R (R Z5549 u87 87) u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u113 Z2512 113),(R Z7033 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z7838,Z3357,Z3357⟩⟩,⟨⟨(R (R u15 Z750 15) u47 47),(R (R Z4973 u87 87) u106 106),(R (R u15 Z750 15) u47 47),(R (R u15 Z750 15) u47 47)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5719 u106 106),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2678 u84 84),(R Z7309 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3591⟩,⟨⟨(R Z1090 u87 87),(R (R (R Z5332 u84 84) u87 87) u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1879,(R (R Z5829 u102 102) u112 112),Z1879,Z1879⟩,⟨Z2868,(R Z7386 u16 16),Z2868,Z2868⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1125,(R (R Z5337 u84 84) u87 87),Z1125,Z1125⟩,⟨Z1884,(R Z5843 u112 112),Z1884,Z1884⟩,⟨Z2873,(R (R Z7391 u16 16) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4323 u22 22),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1336 90),(R (R Z5458 u22 22) u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2177 u46 46),Z6823,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3080,Z7667,Z3080,Z3080⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4597 u106 106),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,(R Z5556 u87 87),Z1466,Z1466⟩,⟨(R u113 Z2518 113),(R Z7056 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,(R Z7845 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4991,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z5725 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2687 49),(R Z7314 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1152,(R Z5370 u84 84),Z1152,Z1152⟩,⟨(R Z1964 u46 46),Z6469,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2889,(R Z7433 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z251 8),(R Z4379 u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1362,(R (R Z5479 u22 22) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R Z6850 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3101,(R Z7696 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4668 u126 126),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z5582 u87 87) u126 126),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u113 Z2551 113),Z7111,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨Z958,(R Z5010 u126 126),Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5748 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2759 u22 22),(R Z7332 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,(R (R (R Z5403 u84 84) u106 106) u112 112),Z1172,Z1172⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z6769 u16 16),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2952,(R Z7522 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u15 Z317 15),(R Z4484 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1401,(R (R Z5504 u22 22) u126 126),Z1401,Z1401⟩,⟨(R u107 Z2278 107),Z6876,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7778 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z596,(R Z4716 u126 126),Z596,Z596⟩,⟨(R u63 Z1579 63),(R Z5675 u112 112),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2603 113),(R Z7172 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3506⟩,⟨⟨Z996,(R Z5037 u112 112),Z996,Z996⟩,⟨(R u43 Z1789 43),(R (R Z5777 u106 106) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u63 Z2804 63),(R (R Z7352 u16 16) u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4116 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R Z5428 u22 22) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2063,Z6789,Z2063,Z2063⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7608,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4536 u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1432,(R (R Z5537 u87 87) u112 112),Z1432,Z1432⟩,⟨(R u49 Z2494 49),(R Z6928 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z7803,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R (R Z4960 u22 22) u106 106),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z1621 u79 79) u127 127),Z5702,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨Z2650,(R (R Z7298 u16 16) u94 94),Z2650,Z2650⟩,Z3560⟩,⟨⟨Z1056,(R (R (R Z5319 u22 22) u84 84) u102 102),Z1056,Z1056⟩,⟨Z1862,(R Z5808 u112 112),Z1862,Z1862⟩,⟨Z2847,(R Z7372 u16 16),Z2847,Z2847⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R (R Z5355 u84 84) u102 102),Z1133,Z1133⟩,⟨Z1888,(R (R Z5853 u106 106) u112 112),Z1888,Z1888⟩,⟨Z2877,(R Z7395 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z199 1),(R Z4331 u22 22),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1343 90),(R (R Z5462 u22 22) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2213 43),(R Z6828 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3087,Z7673,Z3087,Z3087⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4616 u126 126),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,(R (R Z5563 u87 87) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2523 49),(R Z7060 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,(R Z7851 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4997 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1669,(R (R Z5730 u102 102) u126 126),Z1669,Z1669⟩,⟨(R u113 Z2708 113),(R Z7318 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1156,(R (R Z5376 u84 84) u106 106),Z1156,Z1156⟩,⟨(R Z1969 u46 46),(R Z6730 u64 64),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2893,(R Z7456 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z290 78),(R Z4388 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1383,(R (R Z5484 u22 22) u102 102),Z1383,Z1383⟩,⟨(R u43 Z2243 43),Z6856,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7711 u64 64),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4688 u106 106) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1523,(R Z5655 u102 102),Z1523,Z1523⟩,⟨(R u113 Z2555 113),(R Z7117 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩,⟨⟨Z982,(R Z5016 u112 112),Z982,Z982⟩,⟨Z1748,(R Z5761 u102 102),Z1748,Z1748⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7336 u16 16),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1207 8),(R (R (R Z5410 u84 84) u112 112) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z6773 u16 16),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R Z2968 u26 26),(R Z7535 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4494 u112 112),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1409,(R Z5523 u87 87),Z1409,Z1409⟩,⟨(R u45 Z2309 45),(R Z6883 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7784 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z606,(R Z4940 u84 84),Z606,Z606⟩,⟨(R u15 Z1584 15),(R Z5680 u102 102),(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R u113 Z2614 113),(R Z7180 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3521⟩,⟨⟨Z1000,(R (R Z5045 u106 106) u126 126),Z1000,Z1000⟩,⟨(R u107 Z1818 107),Z5783,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2816,(R Z7356 u16 16),Z2816,Z2816⟩,Z3735⟩⟩,⟨⟨⟨Z149,(R Z4268 u84 84),Z149,Z149⟩,⟨Z1254,(R Z5445 u22 22),Z1254,Z1254⟩,⟨(R u8 Z2067 8),Z6796,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u107 Z3033 107),Z7637,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4560 u102 102),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1437 u26 26),(R Z5542 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u49 Z2505 49),(R Z6958 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,(R Z7822 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R (R Z4964 u22 22) u126 126),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨Z1625,Z5710,Z1625,Z1625⟩,⟨Z2662,(R Z7302 u16 16),Z2662,Z2662⟩,Z3578⟩,⟨⟨(R Z1067 u22 22),(R (R Z5323 u22 22) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1870,(R (R Z5818 u102 102) u112 112),Z1870,Z1870⟩,⟨Z2856,(R (R Z7376 u16 16) u64 64),Z2856,Z2856⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u94 94),(R Z5360 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1899 45),(R (R Z5860 u106 106) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2881,Z7401,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4351 u22 22) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1353 90),(R (R Z5467 u22 22) u106 106),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2222 43),Z6840,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3093,(R Z7677 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4632 u102 102) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1475,(R (R Z5570 u87 87) u126 126),Z1475,Z1475⟩,⟨(R u49 Z2527 49),(R Z7064 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3417⟩,⟨⟨(R Z906 u22 22),Z5002,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1673 u94 94),(R (R Z5738 u106 106) u112 112),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2734,(R Z7322 u16 16),Z2734,Z2734⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1160,(R (R Z5380 u84 84) u126 126),Z1160,Z1160⟩,⟨Z2015,(R Z6747 u64 64),Z2015,Z2015⟩,⟨Z2916,Z7479,Z2916,Z2916⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4403 u87 87) u112 112),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1391,(R (R (R Z5494 u22 22) u106 106) u112 112),Z1391,Z1391⟩,⟨(R u43 Z2247 43),Z6863,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7747 u64 64),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z568,(R Z4696 u112 112),Z568,Z568⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5660,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨Z2575,(R (R Z7144 u64 64) u94 94),Z2575,Z2575⟩,Z3491⟩,⟨⟨(R Z986 u84 84),(R Z5023 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,(R Z5765 u102 102),Z1755,Z1755⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7340 u16 16),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1218 8),(R (R Z5420 u22 22) u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2052,(R Z6777 u16 16),Z2052,Z2052⟩,⟨(R u90 Z2976 90),(R Z7565 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4500,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1418,(R (R Z5527 u87 87) u112 112),Z1418,Z1418⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z6918 u16 16),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7790 u64 64) u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z611,(R Z4948 u84 84),Z611,Z611⟩,⟨(R u63 (R u15 Z1588 15) 63),(R Z5684 u102 102),(R u63 (R u15 Z1588 15) 63),(R u63 (R u15 Z1588 15) 63)⟩,⟨Z2628,(R (R Z7187 u16 16) u64 64),Z2628,Z2628⟩,Z3536⟩,⟨⟨Z1004,Z5051,Z1004,Z1004⟩,⟨Z1840,(R (R Z5790 u102 102) u106 106),Z1840,Z1840⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7362 u16 16) u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4289 u84 84) u106 106),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1279 u26 26),(R (R Z5449 u22 22) u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),Z6802,(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨Z3052,Z7650,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z414 1),(R Z4570 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1443 90),(R (R Z5546 u87 87) u112 112),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2509 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7834,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R Z4970 u87 87),(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1636,Z5714,Z1636,Z1636⟩,⟨Z2671,(R (R Z7306 u16 16) u64 64),Z2671,Z2671⟩,Z3583⟩,⟨⟨Z1078,(R (R Z5329 u84 84) u87 87),Z1078,Z1078⟩,⟨Z1876,(R (R Z5825 u102 102) u106 106),Z1876,Z1876⟩,⟨(R Z2865 u64 64),(R Z7383 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3832,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1147 u94 94),(R (R Z5365 u84 84) u102 102),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1955,(R Z5869 u126 126),Z1955,Z1955⟩,⟨Z2885,(R Z7410 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z226 65),(R Z4373 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5471 u22 22) u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2228 107),Z6844,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3097,Z7682,Z3097,Z3097⟩⟩,⟨⟨Z512,(R Z4652 u106 106),Z512,Z512⟩,⟨Z1489,(R (R Z5577 u87 87) u112 112),Z1489,Z1489⟩,⟨(R u49 Z2531 49),(R Z7081 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩,⟨⟨(R Z932 u84 84),(R Z5006 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5743 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2751,(R Z7327 u16 16),Z2751,Z2751⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,(R (R (R Z5392 u84 84) u102 102) u112 112),Z1164,Z1164⟩,⟨(R Z2021 u47 47),(R Z6765 u16 16),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2942 u105 105) u125 125),Z7506,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R Z4412 u87 87),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1397,(R (R Z5499 u22 22) u112 112),Z1397,Z1397⟩,⟨(R u43 Z2251 43),Z6871,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3125 45),(R Z7767 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4702 u112 112) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1574,Z5668,Z1574,Z1574⟩,⟨(R u49 Z2587 49),(R Z7157 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3498⟩,⟨⟨Z992,(R (R Z5031 u102 102) u112 112),Z992,Z992⟩,⟨(R Z1780 u102 102),(R Z5772 u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u63 Z2796 63),(R Z7345 u16 16),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1223 u22 22),(R (R Z5424 u22 22) u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u8 Z2059 8),Z6783,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u43 Z3002 43),(R Z7587 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u8 Z359 8),Z4514,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1422,(R Z5532 u87 87),Z1422,Z1422⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6923 u16 16) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R Z7795 u64 64) u94 94),(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R (R Z3314 u112 112) u126 126) u127 127)⟩⟩,⟨⟨Z615,(R Z4954 u22 22),Z615,Z615⟩,⟨(R u63 (R u15 Z1592 15) 63),(R Z5694 u106 106),(R u63 (R u15 Z1592 15) 63),(R u63 (R u15 Z1592 15) 63)⟩,⟨Z2646,(R Z7293 u16 16),Z2646,Z2646⟩,Z3547⟩,⟨⟨Z1008,(R (R Z5315 u22 22) u84 84),Z1008,Z1008⟩,⟨Z1856,Z5798,Z1856,Z1856⟩,⟨Z2841,(R (R Z7366 u16 16) u94 94),Z2841,Z2841⟩,Z3761⟩⟩,⟨⟨⟨Z182,(R (R Z4305 u84 84) u126 126),Z182,Z182⟩,⟨(R u90 Z1286 90),(R Z5454 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6812,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3074 u64 64),(R Z7656 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z4581 u126 126),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R u90 Z1452 90),(R (R Z5551 u87 87) u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u113 Z2513 113),(R Z7035 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,(R Z7839 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4974 u87 87) u112 112),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5720 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2679 u84 84),(R Z7310 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3595⟩,⟨⟨(R Z1091 u87 87),(R (R Z5333 u84 84) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,(R (R (R Z5830 u102 102) u112 112) u126 126),Z1880,Z1880⟩,⟨Z2869,(R (R Z7387 u16 16) u64 64),Z2869,Z2869⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30107 ok30107)
