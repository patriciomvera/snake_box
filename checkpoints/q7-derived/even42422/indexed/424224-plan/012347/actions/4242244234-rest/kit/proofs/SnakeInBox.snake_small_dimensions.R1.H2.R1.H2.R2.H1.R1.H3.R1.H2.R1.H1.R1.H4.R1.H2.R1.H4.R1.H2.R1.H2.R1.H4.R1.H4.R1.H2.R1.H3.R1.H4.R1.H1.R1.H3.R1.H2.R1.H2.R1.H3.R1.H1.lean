import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s33150 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198961) (lf 3589) (lf 3589)) (node (lf 31052357287) (lf 7189592200469548) (lf 31052357287) (lf 31052357287)) (node (lf 50159263) (lf 17610473263112) (lf 50159263) (lf 50159263)) (node (lf 120515) (lf 9023988852385828) (lf 120515) (lf 120515))) (node (node (lf 22722974343) (lf 218023) (lf 22722974343) (lf 22722974343)) (node (lf 31855040165) (lf 17480549988416) (lf 31855040165) (lf 31855040165)) (node (lf 60657287) (lf 17616915689484) (lf 60657287) (lf 60657287)) (node (lf 32408721101) (lf 8598479728314418) (lf 32408721101) (lf 32408721101))) (node (node (lf 7259959083209862) (lf 6765864145661968) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10703754298413072) (lf 16246159497252) (lf 10703754298413072) (lf 10703754298413072)) (node (lf 32132931215) (lf 14312737382414) (lf 32132931215) (lf 32132931215)) (node (lf 34423036112) (lf 8317831799152708) (lf 34423036112) (lf 34423036112))) (node (node (lf 29165431433) (lf 27688737816) (lf 29165431433) (lf 29165431433)) (node (lf 17068569) (lf 5780013451320328) (lf 17068569) (lf 17068569)) (node (lf 126681) (lf 6696460157996068) (lf 126681) (lf 126681)) (lf 34560931575))) (node (node (node (lf 83595) (lf 199997) (lf 83595) (lf 83595)) (node (lf 27546149) (lf 7190829419495470) (lf 27546149) (lf 27546149)) (node (lf 17070649) (lf 13076581066764) (lf 17070649) (lf 17070649)) (node (lf 26511909) (lf 6909215927991334) (lf 26511909) (lf 26511909))) (node (node (lf 7048439728771716) (lf 219519) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 16539151) (lf 34145369166) (lf 16539151) (lf 16539151)) (node (lf 14871377054916) (lf 27944591372) (lf 14871377054916) (lf 14871377054916)) (node (lf 17074804303) (lf 8386824543696952) (lf 17074804303) (lf 17074804303))) (node (node (lf 21242377) (lf 8948394743058448) (lf 21242377) (lf 21242377)) (node (lf 13388309) (lf 16246161070122) (lf 13388309) (lf 13388309)) (node (lf 15187877393) (lf 8596276678510612) (lf 15187877393) (lf 15187877393)) (node (lf 33353271) (lf 9023994757965904) (lf 33353271) (lf 33353271))) (node (node (lf 57768084) (lf 24469072926) (lf 57768084) (lf 57768084)) (node (lf 65896125) (lf 8596275067897864) (lf 65896125) (lf 65896125)) (node (lf 56994505) (lf 9018903611069476) (lf 56994505) (lf 56994505)) (lf 34560926401))) (node (node (node (lf 43324037) (lf 213327) (lf 43324037) (lf 43324037)) (node (lf 5372023466279846922) (lf 7190830493237302) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34410429624) (lf 16239836547084) (lf 34410429624) (lf 34410429624)) (node (lf 60657319) (lf 7331291494119466) (lf 60657319) (lf 60657319))) (node (node (lf 9434640309819908) (lf 45172268) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 25681546895) (lf 29973563404) (lf 25681546895) (lf 25681546895)) (node (lf 105037) (lf 8595176361568270) (lf 105037) (lf 105037)) (node (lf 34288293583) (lf 6909218880781372) (lf 34288293583) (lf 34288293583))) (node (node (lf 40184467) (lf 27418204176) (lf 40184467) (lf 40184467)) (node (lf 8470687283) (lf 28369276988) (lf 8470687283) (lf 8470687283)) (node (lf 16520780028048) (lf 12251958371348) (lf 16520780028048) (lf 16520780028048)) (lf 67482297)) (node (node (lf 20003) (lf 34132786206) (lf 20003) (lf 20003)) (node (lf 32799277) (lf 6626912288924680) (lf 32799277) (lf 32799277)) (node (lf 108235) (lf 8386546981433380) (lf 108235) (lf 108235)) (lf 198925))) (node (node (node (lf 52240007) (lf 200035) (lf 52240007) (lf 52240007)) (node (lf 6051088909) (lf 27430787136) (lf 6051088909) (lf 6051088909)) (node (lf 30791801541) (lf 22844298252) (lf 30791801541) (lf 30791801541)) (node (lf 65920747) (lf 8316180115779634) (lf 65920747) (lf 65920747))) (node (node (lf 27821153927) (lf 53577292) (lf 27821153927) (lf 27821153927)) (node (lf 17063441) (lf 14522665423892) (lf 17063441) (lf 17063441)) (node (lf 15146256012484) (lf 8386131711779854) (lf 15146256012484) (lf 15146256012484)) (node (lf 33874543) (lf 16243057807420) (lf 33874543) (lf 33874543))) (node (node (lf 48050839) (lf 7048852026711064) (lf 48050839) (lf 48050839)) (node (lf 33200369319) (lf 17624993693812) (lf 33200369319) (lf 33200369319)) (node (lf 32941386389) (lf 8316588406111252) (lf 32941386389) (lf 32941386389)) (lf 17346910781)) (node (node (lf 8033879178167428) (lf 7472303592996904) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17062190623) (lf 8386818101245960) (lf 17062190623) (lf 17062190623)) (node (lf 114335) (lf 7331840444631076) (lf 114335) (lf 114335)) (lf 199973)))) (node (node (node (node (lf 34315) (lf 207153) (lf 34315) (lf 34315)) (node (lf 8104385361822854) (lf 7191378906877996) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34275684015) (lf 9023985094289416) (lf 34275684015) (lf 34275684015)) (node (lf 100003) (lf 6626916315456550) (lf 100003) (lf 100003))) (node (node (lf 22720877189) (lf 199555) (lf 22720877189) (lf 22720877189)) (node (lf 31720821924) (lf 32264740936) (lf 31720821924) (lf 31720821924)) (node (lf 14114132549) (lf 25260226572) (lf 14114132549) (lf 14114132549)) (node (lf 32408705709) (lf 9021516830253106) (lf 32408705709) (lf 32408705709))) (node (node (lf 4464141) (lf 5921851526102032) (lf 4464141) (lf 4464141)) (node (lf 10774259140674578) (lf 17622159654948) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 32132402831) (lf 9023436143777806) (lf 32132402831) (lf 32132402831)) (node (lf 65923827) (lf 17618526326852) (lf 65923827) (lf 65923827))) (node (node (lf 14863981684872) (lf 34131213336) (lf 14863981684872) (lf 14863981684872)) (node (lf 25952612009) (lf 5991532002289672) (lf 25952612009) (lf 25952612009)) (node (lf 108183) (lf 8314941286140964) (lf 108183) (lf 108183)) (lf 9024756340350174))) (node (node (node (lf 6836920372497540) (lf 198981) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 27546121) (lf 13217525956654) (lf 27546121) (lf 27546121)) (node (lf 33337) (lf 16375128533004) (lf 33337) (lf 33337)) (node (lf 64342725) (lf 16240105017382) (lf 64342725) (lf 64342725))) (node (node (lf 11279883) (lf 51195928) (lf 11279883) (lf 11279883)) (node (lf 14910510631) (lf 62978160) (lf 14910510631) (lf 14910510631)) (node (lf 14871377054856) (lf 31703748620) (lf 14871377054856) (lf 14871377054856)) (node (lf 17074789935) (lf 8386961982651448) (lf 17074789935) (lf 17074789935))) (node (node (lf 38083720) (lf 6767375974161424) (lf 38083720) (lf 38083720)) (node (lf 16019989) (lf 17622161227818) (lf 16019989) (lf 16019989)) (node (lf 15187874321) (lf 8314939138657300) (lf 15187874321) (lf 15187874321)) (node (lf 126647) (lf 17624163474536) (lf 126647) (lf 126647))) (node (node (lf 5155429569463331854) (lf 7472302250819614) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50161323) (lf 7329775102217224) (lf 50161323) (lf 50161323)) (node (lf 56988313) (lf 6908391025828900) (lf 56988313) (lf 56988313)) (lf 199939))) (node (node (node (lf 51726981) (lf 214357) (lf 51726981) (lf 51726981)) (node (lf 31587130027) (lf 8950049110786102) (lf 31587130027) (lf 31587130027)) (node (lf 102083) (lf 11704602217484) (lf 102083) (lf 102083)) (node (lf 6489131342348980264) (lf 9020141366966314) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 10615529999) (lf 13426113413166) (lf 10615529999) (lf 10615529999)) (node (lf 13080233331854) (lf 29978816524) (lf 13080233331854) (lf 13080233331854)) (node (lf 14651005453) (lf 6907426000357390) (lf 14651005453) (lf 14651005453)) (node (lf 34288291503) (lf 9020281221839932) (lf 34288291503) (lf 34288291503))) (node (node (lf 55915157) (lf 37812240) (lf 55915157) (lf 55915157)) (node (lf 5586648824694721558) (lf 16795921606716) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 58963) (lf 6627326216400916) (lf 58963) (lf 58963)) (lf 33081635000)) (node (node (lf 85667) (lf 6415535471877160) (lf 85667) (lf 85667)) (node (lf 96941) (lf 6627324605788168) (lf 96941) (lf 96941)) (node (lf 113245) (lf 6909078220601380) (lf 113245) (lf 113245)) (lf 208141))) (node (node (node (lf 70153) (lf 199017) (lf 70153) (lf 70153)) (node (lf 14641550861) (lf 27699223616) (lf 14641550861) (lf 14641550861)) (node (lf 7473132551373956) (lf 12668289180684) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61707947) (lf 6909080099649586) (lf 61707947) (lf 61707947))) (node (node (lf 23529856651) (lf 55658068) (lf 23529856651) (lf 23529856651)) (node (lf 11817489) (lf 15346766466084) (lf 11817489) (lf 11817489)) (node (lf 16247379040964) (lf 8597650262749198) (lf 16247379040964) (lf 16247379040964)) (node (lf 29678161) (lf 8390123615475772) (lf 29678161) (lf 29678161))) (node (node (lf 48053911) (lf 24467500056) (lf 48053911) (lf 48053911)) (node (lf 8668436978558102) (lf 11425696716808) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 8600134121530516) (lf 14313542688788) (lf 8600134121530516) (lf 8600134121530516)) (lf 6849983639570143292)) (node (node (lf 7394316839) (lf 8950047231737896) (lf 7394316839) (lf 7394316839)) (node (lf 50691759) (lf 7331424369671176) (lf 50691759) (lf 50691759)) (node (lf 54887) (lf 8598477849266212) (lf 54887) (lf 54887)) (lf 197927)))) (node (node (node (node (lf 75397) (lf 219445) (lf 75397) (lf 75397)) (node (lf 10767909) (lf 8458291189422124) (lf 10767909) (lf 10767909)) (node (lf 98881) (lf 14312731057164) (lf 98881) (lf 98881)) (node (lf 30724709) (lf 12666691153958) (lf 30724709) (lf 30724709))) (node (node (lf 27017945737) (lf 213919) (lf 27017945737) (lf 27017945737)) (node (lf 89647) (lf 8951014136257612) (lf 89647) (lf 89647)) (node (lf 5912387943877872708) (lf 17617452562444) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8460567284127916) (lf 8601228507404338) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 8719) (lf 6766963657297936) (lf 8719) (lf 8719)) (node (lf 16654588003474) (lf 29974122534) (lf 16654588003474) (lf 16654588003474)) (node (lf 8389164252630158) (lf 6274108103346196) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8813030826419378) (lf 16245742162000) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14868143220872) (lf 22590017566) (lf 14868143220872) (lf 14868143220872)) (node (lf 48590505) (lf 5851894024521736) (lf 48590505) (lf 48590505)) (node (lf 126663) (lf 6274522567693348) (lf 126663) (lf 126663)) (lf 8989227831901374))) (node (node (node (lf 18092549) (lf 209221) (lf 18092549) (lf 18092549)) (node (lf 24874666633) (lf 27694505006) (lf 24874666633) (lf 24874666633)) (node (lf 25954187961) (lf 11704333781004) (lf 25954187961) (lf 25954187961)) (node (lf 118375) (lf 6908391831135274) (lf 118375) (lf 118375))) (node (node (lf 27156618379) (lf 41453086) (lf 27156618379) (lf 27156618379)) (node (lf 14910508559) (lf 15346490689544) (lf 14910508559) (lf 14910508559)) (node (lf 28088907) (lf 17623895037964) (lf 28088907) (lf 28088907)) (node (lf 32409245391) (lf 8388198933241912) (lf 32409245391) (lf 32409245391))) (node (node (lf 54600328) (lf 24465402896) (lf 54600328) (lf 54600328)) (node (lf 30700053) (lf 17620552712242) (lf 30700053) (lf 30700053)) (node (lf 28105872017) (lf 8315214016566292) (lf 28105872017) (lf 28105872017)) (lf 66973367)) (node (node (lf 29846224526) (lf 26885001246) (lf 29846224526) (lf 29846224526)) (node (lf 33604335794) (lf 6485625043702792) (lf 33604335794) (lf 33604335794)) (node (lf 63003) (lf 8597240898675748) (lf 63003) (lf 63003)) (lf 207763))) (node (node (node (lf 10228231) (lf 210263) (lf 10228231) (lf 10228231)) (node (lf 61693611) (lf 32260022326) (lf 61693611) (lf 61693611)) (node (lf 11428727301) (lf 16240104983564) (lf 11428727301) (lf 11428727301)) (node (lf 120427) (lf 8317828309491754) (lf 120427) (lf 120427))) (node (node (lf 4866635141830415366) (lf 47793718) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 16380782791822) (lf 29985120268) (lf 16380782791822) (lf 16380782791822)) (node (lf 5984586550283110412) (lf 6626088460504078) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 8460704723606702) (lf 8387374836385852) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 77335) (lf 6415121007530008) (lf 77335) (lf 77335)) (node (lf 25684176563) (lf 17620555857982) (lf 25684176563) (lf 25684176563)) (node (lf 108179) (lf 6697969839011860) (lf 108179) (lf 108179)) (lf 33356411)) (node (node (lf 11817509) (lf 23397948456) (lf 11817509) (lf 11817509)) (node (lf 8740695583) (lf 12662664622088) (lf 8740695583) (lf 8740695583)) (node (lf 58043085) (lf 8386821859342372) (lf 58043085) (lf 58043085)) (lf 213273))) (node (node (node (lf 9808654857) (lf 209257) (lf 9808654857) (lf 9808654857)) (node (lf 16013837) (lf 28504533056) (lf 16013837) (lf 16013837)) (node (lf 101959) (lf 23918044172) (lf 101959) (lf 101959)) (node (lf 16806894157) (lf 8597929972496434) (lf 16806894157) (lf 16806894157))) (node (node (lf 27824823943) (lf 62971971) (lf 27824823943) (lf 27824823943)) (node (lf 29645329) (lf 14524548673572) (lf 29645329) (lf 29645329)) (node (lf 6020121941324106766) (lf 8316450161850382) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34557255405) (lf 9023992073611324) (lf 34557255405) (lf 34557255405))) (node (node (lf 6564361) (lf 8457463871340568) (lf 6564361) (lf 6564361)) (node (lf 94777) (lf 12937530972168) (lf 94777) (lf 94777)) (node (lf 61017) (lf 16375128576020) (lf 61017) (lf 61017)) (lf 6849983638762731580)) (node (node (lf 5298136284355380230) (lf 8950596987555880) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25954184863) (lf 8598474091169800) (lf 25954184863) (lf 25954184863)) (node (lf 124645) (lf 8388196248887332) (lf 124645) (lf 124645)) (lf 208167)))) (node (node (node (node (lf 75399) (lf 214327) (lf 75399) (lf 75399)) (node (lf 27546151) (lf 45152300) (lf 27546151) (lf 27546151)) (node (lf 33343) (lf 11702186289164) (lf 33343) (lf 33343)) (node (lf 28625477) (lf 8316453383075878) (lf 28625477) (lf 28625477))) (node (node (lf 7047339141565572) (lf 211867) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 29122091) (lf 34144844876) (lf 29122091) (lf 29122091)) (node (lf 28104298121) (lf 17617720998924) (lf 28104298121) (lf 28104298121)) (node (lf 122479) (lf 6909080904955960) (lf 122479) (lf 122479))) (node (node (lf 8717) (lf 7470651104317456) (lf 8717) (lf 8717)) (node (lf 30700083) (lf 14525355555882) (lf 30700083) (lf 30700083)) (node (lf 15187877453) (lf 6907426805663764) (lf 15187877453) (lf 15187877453)) (node (lf 32827989) (lf 8390126299830352) (lf 32827989) (lf 32827989))) (node (node (lf 96404) (lf 6415534129699870) (lf 96404) (lf 96404)) (node (lf 48583321) (lf 6907425195051016) (lf 48583321) (lf 48583321)) (node (lf 111193) (lf 6907841270010916) (lf 111193) (lf 111193)) (lf 17347437121))) (node (node (node (lf 9710085) (lf 211277) (lf 9710085) (lf 9710085)) (node (lf 24740448392) (lf 45676590) (lf 24740448392) (lf 24740448392)) (node (lf 25953925304) (lf 13078728558604) (lf 25953925304) (lf 25953925304)) (node (lf 64872167) (lf 6627329169190954) (lf 64872167) (lf 64872167))) (node (node (lf 9434636550935556) (lf 51204136) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32123999911) (lf 14527762571272) (lf 32123999911) (lf 32123999911)) (node (lf 61710027) (lf 5780426573490190) (lf 61710027) (lf 61710027)) (node (lf 32409243311) (lf 8390123078604856) (lf 32409243311) (lf 32409243311))) (node (node (lf 47001235) (lf 8950044010512400) (lf 47001235) (lf 47001235)) (node (lf 30689813) (lf 15349992946744) (lf 30689813) (lf 30689813)) (node (lf 32401365649) (lf 6626913899537428) (lf 32401365649) (lf 32401365649)) (lf 67497657)) (node (node (lf 17055249) (lf 27690310686) (lf 17055249) (lf 17055249)) (node (lf 96829) (lf 8315212405953544) (lf 96829) (lf 96829)) (node (lf 113355) (lf 6908803342692388) (lf 113355) (lf 113355)) (lf 200969))) (node (node (node (lf 43848327) (lf 218459) (lf 43848327) (lf 43848327)) (node (lf 16013867) (lf 7472856570040384) (lf 16013867) (lf 16013867)) (node (lf 28642218693) (lf 12942094390284) (lf 28642218693) (lf 28642218693)) (node (lf 62773995) (lf 9023439901874218) (lf 62773995) (lf 62773995))) (node (node (lf 23526186635) (lf 50366016) (lf 23526186635) (lf 23526186635)) (node (lf 29646381) (lf 15349981936654) (lf 29646381) (lf 29646381)) (node (lf 31864494789) (lf 6626363338413070) (lf 31864494789) (lf 31864494789)) (node (lf 123505) (lf 8317830725410876) (lf 123505) (lf 123505))) (node (node (lf 14429703) (lf 11565305712664) (lf 14429703) (lf 14429703)) (node (lf 25684176551) (lf 16799283079276) (lf 25684176551) (lf 25684176551)) (node (lf 6128138514200037396) (lf 8316450967156756) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 128755)) (node (node (lf 30781297317) (lf 24471694376) (lf 30781297317) (lf 30781297317)) (node (lf 17062723103) (lf 6909074462504968) (lf 17062723103) (lf 17062723103)) (node (lf 65119) (lf 7331428127767588) (lf 65119) (lf 65119)) (lf 210207))) (node (node (node (lf 4758337233298133508) (lf 207213) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14645746213) (lf 50395200) (lf 14645746213) (lf 14645746213)) (node (lf 60658375) (lf 12943973445644) (lf 60658375) (lf 60658375)) (node (lf 16805829165) (lf 9020279879662642) (lf 16805829165) (lf 16805829165))) (node (node (lf 7258857692533894) (lf 66668158) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 29655569) (lf 15349987703844) (lf 29655569) (lf 29655569)) (node (lf 32132931275) (lf 13075786791950) (lf 32132931275) (lf 32132931275)) (node (lf 34423037164) (lf 8601230118017086) (lf 34423037164) (lf 34423037164))) (node (node (lf 20574972553) (lf 26883428376) (lf 20574972553) (lf 20574972553)) (node (lf 8739122729) (lf 18280880136) (lf 8739122729) (lf 8739122729)) (node (lf 6165082517612825622) (lf 9023986704902164) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6886012574028577854)) (node (node (lf 24607806119) (lf 28498241576) (lf 24607806119) (lf 24607806119)) (node (lf 34276212383) (lf 8388192490790920) (lf 34276212383) (lf 34276212383)) (node (lf 124647) (lf 17614231359524) (lf 124647) (lf 124647)) (lf 207147))))) (node (node (node (node (node (lf 5637) (lf 201009) (lf 5637) (lf 5637)) (node (lf 31052353159) (lf 23398997036) (lf 31052353159) (lf 31052353159)) (node (lf 66944687) (lf 8601222870259720) (lf 66944687) (lf 66944687)) (node (lf 120483) (lf 6626366559638566) (lf 120483) (lf 120483))) (node (node (lf 27017941639) (lf 214387) (lf 27017941639) (lf 27017941639)) (node (lf 31859235499) (lf 27432884296) (lf 31859235499) (lf 31859235499)) (node (lf 8106588688450694) (lf 13081949796364) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32408721069) (lf 14317569220658) (lf 32408721069) (lf 32408721069))) (node (node (lf 74257) (lf 7469551592681488) (lf 74257) (lf 74257)) (node (lf 10703754297888784) (lf 16247770109988) (lf 10703754297888784) (lf 10703754297888784)) (node (lf 32132404935) (lf 8599299530203150) (lf 32132404935) (lf 32132404935)) (node (lf 124531) (lf 8599306777960516) (lf 124531) (lf 124531))) (node (node (lf 29173822101) (lf 28494047256) (lf 29173822101) (lf 29173822101)) (node (lf 14963225) (lf 6624438387743752) (lf 14963225) (lf 14963225)) (node (lf 111255) (lf 6907566392101924) (lf 111255) (lf 111255)) (lf 34560931567))) (node (node (node (lf 99979) (lf 197951) (lf 99979) (lf 99979)) (node (lf 14103628297) (lf 7261198164197422) (lf 14103628297) (lf 14103628297)) (node (lf 33341) (lf 13488899500044) (lf 33341) (lf 33341)) (node (lf 64346853) (lf 8386959566732326) (lf 64346853) (lf 64346853))) (node (node (lf 71179) (lf 221567) (lf 71179) (lf 71179)) (node (lf 29130287) (lf 32267886676) (lf 29130287) (lf 29130287)) (node (lf 7614145052117128) (lf 16245742149644) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 14926257711) (lf 8597930777802808) (lf 14926257711) (lf 14926257711))) (node (node (lf 21242377) (lf 7189451003418640) (lf 21242377) (lf 21242377)) (node (lf 30696997) (lf 16383600024618) (lf 30696997) (lf 30696997)) (node (lf 15187876425) (lf 9018489146722324) (lf 15187876425) (lf 15187876425)) (node (lf 126707) (lf 16386939738216) (lf 126707) (lf 126707))) (node (node (lf 57768084) (lf 8949358694788126) (lf 57768084) (lf 57768084)) (node (lf 49637035) (lf 9018487536109576) (lf 49637035) (lf 49637035)) (node (lf 111317) (lf 6486178557617188) (lf 111317) (lf 111317)) (lf 67494593))) (node (node (node (lf 51712645) (lf 216399) (lf 51712645) (lf 51712645)) (node (lf 10492233063875594) (lf 7472305472045110) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 34410428600) (lf 16377276024844) (lf 34410428600) (lf 34410428600)) (node (lf 16936995753126) (lf 12942105933866) (lf 16936995753126) (lf 16936995753126))) (node (node (lf 73231) (lf 51206188) (lf 73231) (lf 73231)) (node (lf 32128196263) (lf 28364526604) (lf 32128196263) (lf 32128196263)) (node (lf 14649955909) (lf 5851894829828110) (lf 14649955909) (lf 14649955909)) (node (lf 34288293551) (lf 7331431348993084) (lf 34288293551) (lf 34288293551))) (node (node (lf 28628560531) (lf 27686640656) (lf 28628560531) (lf 28628560531)) (node (lf 7664854567) (lf 29979889724) (lf 7664854567) (lf 7664854567)) (node (lf 16520780026000) (lf 8315763772384276) (lf 16520780026000) (lf 16520780026000)) (lf 34424350936)) (node (node (lf 22051) (lf 16513913380894) (lf 22051) (lf 22051)) (node (lf 21732014455340) (lf 7330599735944200) (lf 21732014455340) (lf 21732014455340)) (node (lf 128723) (lf 8597653215539236) (lf 128723) (lf 128723)) (lf 199949))) (node (node (node (lf 43855495) (lf 202083) (lf 43855495) (lf 43855495)) (node (lf 14641550885) (lf 8458293873776704) (lf 14641550885) (lf 14641550885)) (node (lf 28642216581) (lf 16240641856524) (lf 28642216581) (lf 28642216581)) (node (lf 62772939) (lf 8386548860481586) (lf 62772939) (lf 62772939))) (node (node (lf 23529857679) (lf 16520106008652) (lf 23529857679) (lf 23529857679)) (node (lf 29655599) (lf 15350788818964) (lf 29655599) (lf 29655599)) (node (lf 16245767640260) (lf 8597237945885710) (lf 16245767640260) (lf 16245767640260)) (node (lf 29679185) (lf 16380497285180) (lf 29679185) (lf 29679185))) (node (node (lf 41758355) (lf 23393754136) (lf 41758355) (lf 41758355)) (node (lf 25683650215) (lf 9776422983688) (lf 25683650215) (lf 25683650215)) (node (lf 32939281045) (lf 8598063384919060) (lf 32939281045) (lf 32939281045)) (lf 17346902589)) (node (node (lf 15690632610948) (lf 25813876776) (lf 15690632610948) (lf 15690632610948)) (node (lf 11197297584794670) (lf 8597924335351816) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 52837) (lf 13491056445476) (lf 52837) (lf 52837)) (lf 202021)))) (node (node (node (node (lf 4650039322884967428) (lf 208177) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8104935117636742) (lf 7472853885685804) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34275683999) (lf 11289062546444) (lf 34275683999) (lf 34275683999)) (node (lf 8530729332999330) (lf 8315766188303398) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27015844485) (lf 201607) (lf 27015844485) (lf 27015844485)) (node (lf 31724755626) (lf 52492360) (lf 31724755626) (lf 31724755626)) (node (lf 10890807817) (lf 16243057784844) (lf 10890807817) (lf 10890807817)) (node (lf 31869737645) (lf 16241715630130) (lf 31869737645) (lf 31869737645))) (node (node (lf 10876100109) (lf 21244165136) (lf 10876100109) (lf 10876100109)) (node (lf 48064147) (lf 14522670142502) (lf 48064147) (lf 48064147)) (node (lf 8389164252632262) (lf 9023573582732302) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64349875) (lf 8601230923323460) (lf 64349875) (lf 64349875))) (node (node (lf 14868143221908) (lf 6133646834028574) (lf 14868143221908) (lf 14868143221908)) (node (lf 25952611993) (lf 6624850704607240) (lf 25952611993) (lf 25952611993)) (node (lf 114375) (lf 8385310030842916) (lf 114375) (lf 114375)) (lf 9024756340341950))) (node (node (node (lf 68101) (lf 200005) (lf 68101) (lf 68101)) (node (lf 24874667685) (lf 8950048037044270) (lf 24874667685) (lf 24874667685)) (node (lf 33849913) (lf 16787446966284) (lf 33849913) (lf 33849913)) (node (lf 64342693) (lf 8390120662685734) (lf 64342693) (lf 64342693))) (node (node (lf 44899979) (lf 13426109218846) (lf 44899979) (lf 44899979)) (node (lf 14910510607) (lf 34154282096) (lf 14910510607) (lf 14910510607)) (node (lf 14871377053832) (lf 32779587596) (lf 14871377053832) (lf 14871377053832)) (node (lf 6597710796861000750) (lf 8598068216757304) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 27955371144) (lf 7048850952969232) (lf 27955371144) (lf 27955371144)) (node (lf 30702137) (lf 14524552343602) (lf 30702137) (lf 30702137)) (node (lf 32401366733) (lf 8596414117465108) (lf 32401366733) (lf 32401366733)) (node (lf 66973427) (lf 17624968783976) (lf 66973427) (lf 66973427))) (node (node (lf 25677344399) (lf 25811255326) (lf 25677344399) (lf 25677344399)) (node (lf 65896107) (lf 11425714031624) (lf 65896107) (lf 65896107)) (node (lf 111257) (lf 7330603494040612) (lf 111257) (lf 111257)) (lf 201607))) (node (node (node (lf 13491068014725) (lf 217429) (lf 13491068014725) (lf 13491068014725)) (node (lf 45438603) (lf 26891292726) (lf 45438603) (lf 45438603)) (node (lf 104131) (lf 12941557517324) (lf 104131) (lf 104131)) (node (lf 12673603213496360) (lf 9020278805920810) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10615537167) (lf 45696558) (lf 10615537167) (lf 10615537167)) (node (lf 16380782793894) (lf 28369254412) (lf 16380782793894) (lf 16380782793894)) (node (lf 14649952781) (lf 7329638468569102) (lf 14649952781) (lf 14649952781)) (node (lf 34288279215) (lf 7331843665856572) (lf 34288279215) (lf 34288279215))) (node (node (lf 28628560517) (lf 34129116176) (lf 28628560517) (lf 28628560517)) (node (lf 5588619561984091174) (lf 17620555333692) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 109267) (lf 8316176089247764) (lf 109267) (lf 109267)) (lf 34424336568)) (node (node (lf 87715) (lf 6767379195386920) (lf 87715) (lf 87715)) (node (lf 50690733) (lf 6697693350490120) (lf 50690733) (lf 50690733)) (node (lf 24422989) (lf 7331290688813092) (lf 24422989) (lf 24422989)) (lf 197903))) (node (node (node (lf 5509489161) (lf 201065) (lf 5509489161) (lf 5509489161)) (node (lf 16013861) (lf 8458431312731200) (lf 16013861) (lf 16013861)) (node (lf 8036082504795268) (lf 13080607613964) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8812479994762410) (lf 7331292567861298) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27824823947) (lf 55674452) (lf 27824823947) (lf 27824823947)) (node (lf 29645353) (lf 14522669618212) (lf 29645353) (lf 29645353)) (node (lf 106063) (lf 6909075267811342) (lf 106063) (lf 106063)) (node (lf 33874537) (lf 8601229849581628) (lf 33874537) (lf 33874537))) (node (node (lf 48049799) (lf 7050088977301528) (lf 48049799) (lf 48049799)) (node (lf 8668024526163094) (lf 11700575672328) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8599858840176788) (lf 8599300335509524) (lf 8599858840176788) (lf 8599858840176788)) (lf 6849983639570135100)) (node (node (lf 13838864935) (lf 7472853348814888) (lf 13838864935) (lf 13838864935)) (node (lf 50691743) (lf 8316586795498504) (lf 50691743) (lf 50691743)) (node (lf 6381115388755739682) (lf 9020690317477924) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 200999)))) (node (node (node (node (lf 83589) (lf 220469) (lf 83589) (lf 83589)) (node (lf 14103629349) (lf 27693980716) (lf 14103629349) (lf 14103629349)) (node (lf 17071677) (lf 17611278523404) (lf 17071677) (lf 17071677)) (node (lf 27576901) (lf 6909078489036838) (lf 27576901) (lf 27576901))) (node (node (lf 27022140041) (lf 215421) (lf 27022140041) (lf 27022140041)) (node (lf 12342823) (lf 28507678796) (lf 12342823) (lf 12342823)) (node (lf 5911824443228325896) (lf 25528663052) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16524545464492) (lf 9023440975616050) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 21242383) (lf 7048438636105744) (lf 21242383) (lf 21242383)) (node (lf 16020019) (lf 14523744937002) (lf 16020019) (lf 16020019)) (node (lf 8389164117101710) (lf 6485214337452052) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125557) (lf 16383181639760) (lf 125557) (lf 125557))) (node (node (lf 8140307) (lf 11566111019038) (lf 8140307) (lf 8140307)) (node (lf 48590489) (lf 6274106492733448) (lf 48590489) (lf 48590489)) (node (lf 102039) (lf 6485628801799204) (lf 102039) (lf 102039)) (lf 131713))) (node (node (node (lf 5511685) (lf 211273) (lf 5511685) (lf 5511685)) (node (lf 24740449444) (lf 28499814446) (lf 24740449444) (lf 24740449444)) (node (lf 34544647869) (lf 12254091692044) (lf 34544647869) (lf 34544647869)) (node (lf 29151847) (lf 12254911161386) (lf 29151847) (lf 29151847))) (node (node (lf 10346568203) (lf 51199006) (lf 10346568203) (lf 10346568203)) (node (lf 5444222897720151054) (lf 14522662278152) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 54368971) (lf 16799526607884) (lf 54368971) (lf 54368971)) (node (lf 32409245359) (lf 9021517635559480) (lf 32409245359) (lf 32409245359))) (node (node (lf 13380115) (lf 7050087903559696) (lf 13380115) (lf 13380115)) (node (lf 16009749) (lf 17622163324978) (lf 16009749) (lf 16009749)) (node (lf 32401366673) (lf 8596688995374100) (lf 32401366673) (lf 32401366673)) (lf 64868023)) (node (node (lf 15281266961550) (lf 27421874206) (lf 15281266961550) (lf 15281266961550)) (node (lf 33604335786) (lf 6626362533106696) (lf 33604335786) (lf 33604335786)) (node (lf 6237280849675981850) (lf 9019453366887460) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 209815))) (node (node (node (lf 10231303) (lf 214359) (lf 10231303) (lf 10231303)) (node (lf 8245123388097674) (lf 47773750) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5840188786643076100) (lf 17614499761164) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29153899) (lf 16240641888298) (lf 29153899) (lf 29153899))) (node (node (lf 4866635143709728266) (lf 51211318) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 12343849) (lf 31730751500) (lf 12343849) (lf 12343849)) (node (lf 31864494795) (lf 8314938333350926) (lf 31864494795) (lf 31864494795)) (node (lf 8953355324464302) (lf 8598481070491708) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 8139287) (lf 6766964731039768) (lf 8139287) (lf 8139287)) (node (lf 24878343847) (lf 17622166470718) (lf 24878343847) (lf 24878343847)) (node (lf 109141) (lf 6909076073117716) (lf 109141) (lf 109141)) (lf 66975475)) (node (node (lf 26497573) (lf 8456229068233768) (lf 26497573) (lf 26497573)) (node (lf 17062723127) (lf 8316174478635016) (lf 17062723127) (lf 17062723127)) (node (lf 113365) (lf 8597928093448228) (lf 113365) (lf 113365)) (lf 214297))) (node (node (node (lf 4757210232804084740) (lf 199021) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 28604973) (lf 8458843629594688) (lf 28604973) (lf 28604973)) (node (lf 20746823) (lf 16241715602444) (lf 20746823) (lf 20746823)) (node (lf 16806894125) (lf 9020142440708146) (lf 16806894125) (lf 16806894125))) (node (node (lf 27829018247) (lf 63014512) (lf 27829018247) (lf 27829018247)) (node (lf 17060369) (lf 15349182394404) (lf 17060369) (lf 17060369)) (node (lf 6020685853485732878) (lf 8386818906552334) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409246417) (lf 7331843934292030) (lf 32409246417) (lf 32409246417))) (node (node (lf 7656974857) (lf 13214573166616) (lf 7656974857) (lf 7656974857)) (node (lf 17068599) (lf 13074970449928) (lf 17068599) (lf 17068599)) (node (lf 45591) (lf 8390118246766612) (lf 45591) (lf 45591)) (lf 130687)) (node (node (lf 5299825684777029154) (lf 7473128226723880) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34276212407) (lf 9020686559381512) (lf 34276212407) (lf 34276212407)) (node (lf 117443) (lf 8599302482993188) (lf 117443) (lf 117443)) (lf 197931)))) (node (node (node (node (lf 83591) (lf 219447) (lf 83591) (lf 83591)) (node (lf 14103629321) (lf 34136456236) (lf 14103629321) (lf 14103629321)) (node (lf 33849919) (lf 12251944200204) (lf 33849919) (lf 33849919)) (node (lf 28625445) (lf 8386822127777830) (lf 28625445) (lf 28625445))) (node (node (lf 7048438653193348) (lf 213375) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16539175) (lf 28508203086) (lf 16539175) (lf 16539175)) (node (lf 28104297097) (lf 16244131530764) (lf 28104297097) (lf 28104297097)) (node (lf 17075330639) (lf 7331293373167672) (lf 17075330639) (lf 17075330639))) (node (node (lf 21242381) (lf 22586347536) (lf 21242381) (lf 21242381)) (node (lf 16016933) (lf 14526160865322) (lf 16016933) (lf 16016933)) (node (lf 10892384785) (lf 7329639273875476) (lf 10892384785) (lf 10892384785)) (node (lf 64349909) (lf 8601232533936208) (lf 64349909) (lf 64349909))) (node (node (lf 112788) (lf 6767377853209630) (lf 112788) (lf 112788)) (node (lf 13219017609368) (lf 7329637663262728) (lf 13219017609368) (lf 13219017609368)) (node (lf 23374409) (lf 7330053738222628) (lf 23374409) (lf 23374409)) (lf 17346912833))) (node (node (node (lf 18098693) (lf 212301) (lf 18098693) (lf 18098693)) (node (lf 87595) (lf 34136980526) (lf 87595) (lf 87595)) (node (lf 17618139969720) (lf 13491046991884) (lf 17618139969720) (lf 17618139969720)) (node (lf 62770887) (lf 6697697913892906) (lf 62770887) (lf 62770887))) (node (node (lf 4830535838627795972) (lf 14041878648867) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25681548943) (lf 15352396292104) (lf 25681548943) (lf 25681548943)) (node (lf 54367883) (lf 6273007786403854) (lf 54367883) (lf 54367883)) (node (lf 34288819919) (lf 8601229312710712) (lf 34288819919) (lf 34288819919))) (node (node (lf 14455020267667) (lf 7472850127589392) (lf 14455020267667) (lf 14455020267667)) (node (lf 10844766130430996) (lf 29978841144) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 32401363601) (lf 6697282644239380) (lf 32401363601) (lf 32401363601)) (lf 67496665)) (node (node (lf 17052177) (lf 28495620126) (lf 17052177) (lf 17052177)) (node (lf 17070637) (lf 8385581150655496) (lf 17070637) (lf 17070637)) (node (lf 128733) (lf 7331015810904100) (lf 128733) (lf 128733)) (lf 201993))) (node (node (node (lf 52236935) (lf 207763) (lf 52236935) (lf 52236935)) (node (lf 11818509) (lf 26893914176) (lf 11818509) (lf 11818509)) (node (lf 30789702341) (lf 13079533868044) (lf 30789702341) (lf 30789702341)) (node (lf 65919723) (lf 9023577340828714) (lf 65919723) (lf 65919723))) (node (node (lf 27821153931) (lf 51216448) (lf 27821153931) (lf 27821153931)) (node (lf 17063465) (lf 15350787246094) (lf 17063465) (lf 17063465)) (node (lf 31867642573) (lf 6626913094231054) (lf 31867642573) (lf 31867642573)) (node (lf 15195757161) (lf 8388199470112828) (lf 15195757161) (lf 15195757161))) (node (node (lf 40185491) (lf 8948395816800280) (lf 40185491) (lf 40185491)) (node (lf 25684176535) (lf 16799286225004) (lf 25684176535) (lf 25684176535)) (node (lf 6128983214411523092) (lf 8386819711858708) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 128747)) (node (node (lf 30780246661) (lf 8949360036965416) (lf 30780246661) (lf 30780246661)) (node (lf 8470158879) (lf 7331286930716680) (lf 8470158879) (lf 8470158879)) (node (lf 48671) (lf 8316590553594916) (lf 48671) (lf 48671)) (lf 205089))) (node (node (node (lf 20573393543) (lf 209261) (lf 20573393543) (lf 20573393543)) (node (lf 14641547789) (lf 34141699136) (lf 14641547789) (lf 14641547789)) (node (lf 52792967) (lf 13081412923404) (lf 52792967) (lf 52792967)) (node (lf 6561189211801688108) (lf 7331842323679282) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 7259957204161670) (lf 66684542) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 10700453347086352) (lf 14527769911332) (lf 10700453347086352) (lf 10700453347086352)) (node (lf 28105873039) (lf 7331837491841038) (lf 28105873039) (lf 28105873039)) (node (lf 32408983760) (lf 9023442586228798) (lf 32408983760) (lf 32408983760))) (node (node (lf 24870465173) (lf 8950594840072216) (lf 24870465173) (lf 24870465173)) (node (lf 8739122713) (lf 16236078438408) (lf 8739122713) (lf 8739122713)) (node (lf 111315) (lf 6274247689784356) (lf 111315) (lf 111315)) (lf 6886012574026480702)) (node (node (lf 31050257063) (lf 32256352296) (lf 31050257063) (lf 31050257063)) (node (lf 50163375) (lf 8599298724896776) (lf 50163375) (lf 50163375)) (node (lf 118467) (lf 8601226628356132) (lf 118467) (lf 118467)) (lf 208171))))) (node (node (node (node (node (lf 5639) (lf 203057) (lf 5639) (lf 5639)) (node (lf 6415535501558918) (lf 24472742956) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 66944671) (lf 9023435338471432) (lf 66944671) (lf 66944671)) (node (lf 124611) (lf 8315216432485414) (lf 124611) (lf 124611))) (node (node (lf 27022135943) (lf 203659) (lf 27022135943) (lf 27022135943)) (node (lf 31859235493) (lf 27701320776) (lf 31859235493) (lf 31859235493)) (node (lf 102985) (lf 13494268229644) (lf 102985) (lf 102985)) (node (lf 32408718029) (lf 8317829383233586) (lf 32408718029) (lf 32408718029))) (node (node (lf 2285640201) (lf 20438855696) (lf 2285640201) (lf 2285640201)) (node (lf 91699) (lf 16795915315236) (lf 91699) (lf 91699)) (node (lf 27836386959) (lf 8390117441460238) (lf 27836386959) (lf 27836386959)) (node (lf 30729779) (lf 9021519246172228) (lf 30729779) (lf 30729779))) (node (node (lf 29173822089) (lf 32252157976) (lf 29173822089) (lf 29173822089)) (node (lf 8739115545) (lf 7328125834763272) (lf 8739115545) (lf 8739115545)) (node (lf 108231) (lf 7329778860313636) (lf 108231) (lf 108231)) (lf 34560931519))) (node (node (node (lf 83603) (lf 209815) (lf 83603) (lf 83603)) (node (lf 14963209) (lf 25815449646) (lf 14963209) (lf 14963209)) (node (lf 33849917) (lf 19891496972) (lf 33849917) (lf 33849917)) (node (lf 62245573) (lf 8317003138893862) (lf 62245573) (lf 62245573))) (node (node (lf 3938827) (lf 51191824) (lf 3938827) (lf 3938827)) (node (lf 29122063) (lf 55638100) (lf 29122063) (lf 29122063)) (node (lf 14320680929416) (lf 16795500060684) (lf 14320680929416) (lf 14320680929416)) (node (lf 17074802255) (lf 9020143246014520) (lf 17074802255) (lf 17074802255))) (node (node (lf 41489) (lf 23123220496) (lf 41489) (lf 41489)) (node (lf 30696981) (lf 16795916888106) (lf 30696981) (lf 30696981)) (node (lf 10891858449) (lf 6274245542300692) (lf 10891858449) (lf 10891858449)) (node (lf 130807) (lf 16799258171496) (lf 130807) (lf 130807))) (node (node (lf 81439) (lf 7050089782607902) (lf 81439) (lf 81439)) (node (lf 65895091) (lf 6485350165793800) (lf 65895091) (lf 65895091)) (node (lf 56994457) (lf 6626916047021092) (lf 56994457) (lf 56994457)) (lf 34560663744))) (node (node (node (lf 43330181) (lf 211285) (lf 43330181) (lf 43330181)) (node (lf 45963947) (lf 25817546806) (lf 45963947) (lf 45963947)) (node (lf 35395) (lf 16789594458124) (lf 35395) (lf 35395)) (node (lf 15194165801) (lf 8316453919946794) (lf 15194165801) (lf 15194165801))) (node (node (lf 6316368399) (lf 16518892019756) (lf 6316368399) (lf 6316368399)) (node (lf 32123997839) (lf 29975139340) (lf 32123997839) (lf 32123997839)) (node (lf 14651005509) (lf 6625951021549582) (lf 14651005509) (lf 14651005509)) (node (lf 32139746991) (lf 8316593774820412) (lf 32139746991) (lf 32139746991))) (node (node (lf 55913107) (lf 28491950096) (lf 55913107) (lf 55913107)) (node (lf 8470687271) (lf 16246165788732) (lf 8470687271) (lf 8470687271)) (node (lf 16520779501712) (lf 8597238751192084) (lf 16520779501712) (lf 16520779501712)) (lf 34424350904)) (node (node (lf 26147) (lf 7189454224644136) (lf 26147) (lf 26147)) (node (lf 50690733) (lf 8315762161771528) (lf 50690733) (lf 50690733)) (node (lf 128715) (lf 9019865683750948) (lf 128715) (lf 128715)) (lf 203021))) (node (node (node (lf 52252295) (lf 207203) (lf 52252295) (lf 52252295)) (node (lf 8199099917) (lf 14044575602752) (lf 8199099917) (lf 8199099917)) (node (lf 30789700229) (lf 16790399767564) (lf 30789700229) (lf 30789700229)) (node (lf 62772907) (lf 8597655094587442) (lf 62772907) (lf 62772907))) (node (node (lf 27824824975) (lf 27431598156) (lf 27824824975) (lf 27824824975)) (node (lf 29646353) (lf 29969403924) (lf 29646353) (lf 29646353)) (node (lf 16247379040970) (lf 6627325411094542) (lf 16247379040970) (lf 16247379040970)) (node (lf 29678185) (lf 16792815718460) (lf 29678185) (lf 29678185))) (node (node (lf 48049811) (lf 11977622576152) (lf 48049811) (lf 48049811)) (node (lf 6697699689188502) (lf 10188741416968) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 8600134121530564) (lf 9020275853130772) (lf 8600134121530564) (lf 8600134121530564)) (lf 16807942717)) (node (node (lf 15691169481860) (lf 8457466018824232) (lf 15691169481860) (lf 15691169481860)) (node (lf 11197297584790558) (lf 9020136803563528) (lf 11197297584790558) (lf 11197297584790558)) (node (lf 54885) (lf 8317002870458404) (lf 54885) (lf 54885)) (lf 207141)))) (node (node (node (node (lf 69253) (lf 199987) (lf 69253) (lf 69253)) (node (lf 8104935922943110) (lf 26888671276) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34275679903) (lf 12938336279564) (lf 34275679903) (lf 34275679903)) (node (lf 117349) (lf 8597241167111206) (lf 117349) (lf 117349))) (node (node (lf 27022135941) (lf 211325) (lf 27022135941) (lf 27022135941)) (node (lf 16243074880676) (lf 34143796296) (lf 16243074880676) (lf 16243074880676)) (node (lf 14112033289) (lf 16380497262604) (lf 14112033289) (lf 14112033289)) (node (lf 16524545476812) (lf 16379155107890) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 4464137) (lf 8947707548285968) (lf 4464137) (lf 4464137)) (node (lf 63794867) (lf 15349988228134) (lf 63794867) (lf 63794867)) (node (lf 7825252091006094) (lf 5851895635134484) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64874163) (lf 9023443391535172) (lf 64874163) (lf 64874163))) (node (node (lf 7612489329617032) (lf 6415121812836382) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 50688695) (lf 7328538151626760) (lf 50688695) (lf 50688695)) (node (lf 126687) (lf 8596416264948772) (lf 126687) (lf 126687)) (lf 9024756338244798))) (node (node (node (lf 3412485) (lf 202053) (lf 3412485) (lf 3412485)) (node (lf 22726658697) (lf 26889195566) (lf 22726658697) (lf 22726658697)) (node (lf 33849913) (lf 17612083832844) (lf 33849913) (lf 33849913)) (node (lf 60132005) (lf 8601226896791590) (lf 60132005) (lf 60132005))) (node (node (lf 53288587) (lf 41436702) (lf 53288587) (lf 53288587)) (node (lf 8468057615) (lf 66649212) (lf 8468057615) (lf 8468057615)) (node (lf 104011) (lf 34393346060) (lf 104011) (lf 104011)) (node (lf 6597218146260130862) (lf 9020280684969016) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 54600334) (lf 23391656976) (lf 54600334) (lf 54600334)) (node (lf 14961173) (lf 16247773780018) (lf 14961173) (lf 14961173)) (node (lf 28105874065) (lf 6485626654315540) (lf 28105874065) (lf 28105874065)) (node (lf 64874167) (lf 9023586199198828) (lf 64874167) (lf 64874167))) (node (node (lf 29838093454) (lf 8457464676646942) (lf 29838093454) (lf 29838093454)) (node (lf 65889963) (lf 8314937528044552) (lf 65889963) (lf 65889963)) (node (lf 63069) (lf 8315765919867940) (lf 63069) (lf 63069)) (lf 203659))) (node (node (node (lf 69127) (lf 218453) (lf 69127) (lf 69127)) (node (lf 61692587) (lf 27428165686) (lf 61692587) (lf 61692587)) (node (lf 100933) (lf 13078996995084) (lf 100933) (lf 100933)) (node (lf 12674084653010984) (lf 8317003675764778) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 4865508142411944966) (lf 51207214) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 16378768215182) (lf 29979867148) (lf 16378768215182) (lf 16378768215182)) (node (lf 5984586550283113540) (lf 8385169639098382) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 8953355324476622) (lf 13494277670972) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 55913093) (lf 21246262296) (lf 55913093) (lf 55913093)) (node (lf 5588619561984091158) (lf 17622165946428) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108227) (lf 8597651068055572) (lf 108227) (lf 108227)) (lf 34423812280)) (node (node (lf 91811) (lf 7048854174194728) (lf 91811) (lf 91811)) (node (lf 97855) (lf 6908799584595976) (lf 97855) (lf 97855)) (node (lf 32815701) (lf 12941300627492) (lf 32815701) (lf 32815701)) (lf 206095))) (node (node (node (lf 9804456457) (lf 202089) (lf 9804456457) (lf 9804456457)) (node (lf 11815437) (lf 14182014557248) (lf 11815437) (lf 11815437)) (node (lf 8036632260609156) (lf 13492926047244) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 121453) (lf 8316454993688626) (lf 121453) (lf 121453))) (node (node (lf 27829018251) (lf 62971939) (lf 27829018251) (lf 27829018251)) (node (lf 17062417) (lf 15347303339044) (lf 17062417) (lf 17062417)) (node (lf 14919441935) (lf 7331287736023054) (lf 14919441935) (lf 14919441935)) (node (lf 29676113) (lf 9023442317793340) (lf 29676113) (lf 29676113))) (node (node (lf 6414433838244998) (lf 7190826466705432) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8668436978551958) (lf 12250333583368) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8600133718083732) (lf 9021512803721236) (lf 8600133718083732) (lf 8600133718083732)) (lf 6849983639568037948)) (node (node (lf 7394315783) (lf 26887622696) (lf 7394315783) (lf 7394315783)) (node (lf 66945727) (lf 8386955540200456) (lf 66945727) (lf 66945727)) (node (lf 118501) (lf 14315690172452) (lf 118501) (lf 118501)) (lf 202023)))) (node (node (node (node (lf 99973) (lf 210231) (lf 99973) (lf 99973)) (node (lf 14963239) (lf 28499290156) (lf 14963239) (lf 14963239)) (node (lf 17071673) (lf 11289867855884) (lf 17071673) (lf 17071673)) (node (lf 27576869) (lf 7331290957248550) (lf 27576869) (lf 27576869))) (node (node (lf 27022144137) (lf 219517) (lf 27022144137) (lf 27022144137)) (node (lf 16539179) (lf 32265789516) (lf 16539179) (lf 16539179)) (node (lf 5912387943877871624) (lf 16243326221324) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16317982808236) (lf 9023990731434034) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 4463113) (lf 7189176125509648) (lf 4463113) (lf 4463113)) (node (lf 14968357) (lf 14524550246442) (lf 14968357) (lf 14968357)) (node (lf 107089) (lf 6625951826855956) (lf 107089) (lf 107089)) (node (lf 32828019) (lf 16795500073040) (lf 32828019) (lf 32828019))) (node (node (lf 8140299) (lf 8948396622106654) (lf 8140299) (lf 8140299)) (node (lf 50688681) (lf 6485212726839304) (lf 50688681) (lf 50688681)) (node (lf 126615) (lf 6626366291203108) (lf 126615) (lf 126615)) (lf 17347443313))) (node (node (node (lf 9705989) (lf 213321) (lf 9705989) (lf 9705989)) (node (lf 22726396040) (lf 14591915501614) (lf 22726396040) (lf 22726396040)) (node (lf 34544647865) (lf 12666410125324) (lf 34544647865) (lf 34544647865)) (node (lf 27577895) (lf 8315766725174314) (lf 27577895) (lf 27577895))) (node (node (lf 10346570253) (lf 21918971934) (lf 10346570253) (lf 10346570253)) (node (lf 25681548967) (lf 15348369744904) (lf 25681548967) (lf 25681548967)) (node (lf 61709003) (lf 17624163474444) (lf 61709003) (lf 61709003)) (node (lf 34288819943) (lf 16242520936504) (lf 34288819943) (lf 34288819943))) (node (node (lf 39660179) (lf 25807585296) (lf 39660179) (lf 39660179)) (node (lf 30702117) (lf 14525090789432) (lf 30702117) (lf 30702117)) (node (lf 32401365705) (lf 9018901463585812) (lf 32401365705) (lf 32401365705)) (lf 67497717)) (node (node (lf 8139281) (lf 8458289310373918) (lf 8139281) (lf 8139281)) (node (lf 33603806378) (lf 6696731277808648) (lf 33603806378) (lf 33603806378)) (node (lf 114397) (lf 6627328363884580) (lf 114397) (lf 114397)) (lf 222127))) (node (node (node (lf 37556871) (lf 217431) (lf 37556871) (lf 37556871)) (node (lf 88621) (lf 34139077686) (lf 88621) (lf 88621)) (node (lf 5840189336398889988) (lf 12254897001484) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28628523) (lf 17615036665898) (lf 28628523) (lf 28628523))) (node (node (lf 4866635143709728262) (lf 50364451) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 17063469) (lf 34418262028) (lf 17063469) (lf 17063469)) (node (lf 31863445189) (lf 8385307078052878) (lf 31863445189) (lf 31863445189)) (node (lf 8953355323415726) (lf 9020693538703420) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 14430743) (lf 7470652178059288) (lf 14430743) (lf 14430743)) (node (lf 24878343831) (lf 17622171189328) (lf 24878343831) (lf 24878343831)) (node (lf 15725791765) (lf 7331288541329428) (lf 15725791765) (lf 15725791765)) (lf 66975467)) (node (node (lf 5263725831013024772) (lf 8948810281147432) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740691487) (lf 8386543223336968) (lf 8740691487) (lf 8740691487)) (node (lf 113357) (lf 9020140561659940) (lf 113357) (lf 113357)) (lf 218393))) (node (node (node (lf 4758337232222555140) (lf 200045) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 28596749) (lf 14594331420736) (lf 28596749) (lf 28596749)) (node (lf 20745735) (lf 16791473513484) (lf 20745735) (lf 20745735)) (node (lf 15195216429) (lf 8316592432643122) (lf 15195216429) (lf 15195216429))) (node (node (lf 27829026447) (lf 83580) (lf 27829026447) (lf 27829026447)) (node (lf 29655593) (lf 14525085546532) (lf 29655593) (lf 29655593)) (node (lf 6020685853485730830) (lf 8597925140658190) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34557255377) (lf 16243326242878) (lf 34557255377) (lf 34557255377))) (node (node (lf 14955017) (lf 8950045084254232) (lf 14955017) (lf 14955017)) (node (lf 14970409) (lf 13487288883208) (lf 14970409) (lf 14970409)) (node (lf 60999) (lf 8601224480872468) (lf 60999) (lf 60999)) (lf 17347436095)) (node (node (lf 5299825134215644166) (lf 27424495656) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25954180767) (lf 14311932076040) (lf 25954180767) (lf 25954180767)) (node (lf 117411) (lf 9021514951204900) (lf 117411) (lf 117411)) (lf 199979)))) (node (node (node (node (lf 99975) (lf 220471) (lf 99975) (lf 99975)) (node (lf 14963237) (lf 6767929756511278) (lf 14963237) (lf 14963237)) (node (lf 33849919) (lf 12664262633484) (lf 33849919) (lf 33849919)) (node (lf 30722629) (lf 8597928361883686) (lf 30722629) (lf 30722629))) (node (node (lf 7048439726935172) (lf 215423) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 12340751) (lf 32266313806) (lf 12340751) (lf 12340751)) (node (lf 29178038921) (lf 16793889441804) (lf 29178038921) (lf 29178038921)) (node (lf 17075330607) (lf 12943984982072) (lf 17075330607) (lf 17075330607))) (node (node (lf 21242381) (lf 8455813530144784) (lf 21242381) (lf 21242381)) (node (lf 16016917) (lf 14527771484202) (lf 16016917) (lf 16016917)) (node (lf 15187877449) (lf 11289885689876) (lf 15187877449) (lf 15187877449)) (node (lf 64342741) (lf 9023445002147920) (lf 64342741) (lf 64342741))) (node (node (lf 57768084) (lf 23395327006) (lf 57768084) (lf 57768084)) (node (lf 50166451) (lf 11288275077128) (lf 50166451) (lf 50166451)) (node (lf 23374361) (lf 8315216164049956) (lf 23374361) (lf 23374361)) (lf 67501809))) (node (node (node (lf 18106885) (lf 216397) (lf 18106885) (lf 18106885)) (node (lf 10488109895271434) (lf 16516060864558) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 17618139969720) (lf 14315683858444) (lf 17618139969720) (lf 17618139969720)) (node (lf 62770855) (lf 8316179042037802) (lf 62770855) (lf 62770855))) (node (node (lf 9434640309819914) (lf 14041901471788) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 32128196267) (lf 29966258184) (lf 32128196267) (lf 32128196267)) (node (lf 61707915) (lf 6624851509913614) (lf 61707915) (lf 61707915)) (node (lf 34288819887) (lf 9023441780922424) (lf 34288819887) (lf 34288819887))) (node (node (lf 76309) (lf 26881331216) (lf 76309) (lf 76309)) (node (lf 10844766130423828) (lf 16795920558136) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 16520780028104) (lf 6908388878345236) (lf 16520780028104) (lf 16520780028104)) (lf 67496633)) (node (node (lf 38671498256) (lf 32253730846) (lf 38671498256) (lf 38671498256)) (node (lf 32801341) (lf 9018899852973064) (lf 32801341) (lf 32801341)) (node (lf 114379) (lf 12666422718500) (lf 114379) (lf 114379)) (lf 206089))) (node (node (node (lf 39657095) (lf 220075) (lf 39657095) (lf 39657095)) (node (lf 28596779) (lf 8458018995867712) (lf 28596779) (lf 28596779)) (node (lf 27567426181) (lf 13491852301324) (lf 27567426181) (lf 27567426181)) (node (lf 62248651) (lf 9023989657692202) (lf 62248651) (lf 62248651))) (node (node (lf 21378702983) (lf 52528712) (lf 21378702983) (lf 21378702983)) (node (lf 12341777) (lf 16247764342798) (lf 12341777) (lf 12341777)) (node (lf 31867640517) (lf 12251153064974) (lf 31867640517) (lf 31867640517)) (node (lf 29679213) (lf 8599305704218684) (lf 29679213) (lf 29679213))) (node (node (lf 41759383) (lf 23125317656) (lf 41759383) (lf 41759383)) (node (lf 33201943223) (lf 17624188387438) (lf 33201943223) (lf 33201943223)) (node (lf 6128983214008076308) (lf 8597925945964564) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 17346914925)) (node (node (lf 11842341913732) (lf 7050091124785192) (lf 11842341913732) (lf 11842341913732)) (node (lf 17062194735) (lf 12937542531080) (lf 17062194735) (lf 17062194735)) (node (lf 114383) (lf 8598065532402724) (lf 114383) (lf 114383)) (lf 206113))) (node (node (node (lf 22720877191) (lf 205711) (lf 22720877191) (lf 22720877191)) (node (lf 14645746189) (lf 16518476783680) (lf 14645746189) (lf 14645746189)) (node (lf 60661447) (lf 16242520911884) (lf 60661447) (lf 60661447)) (node (lf 6561611630829410348) (lf 13492935493682) (lf 6561611630829410348) (lf 6561611630829410348))) (node (node (lf 7259959083474570) (lf 32263436400) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 10703754298415144) (lf 15352403632164) (lf 10703754298415144) (lf 10703754298415144)) (node (lf 32132931271) (lf 8316999917668366) (lf 32132931271) (lf 32132931271)) (node (lf 17624595028176) (lf 9023580025183294) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 24870465161) (lf 27420301336) (lf 24870465161) (lf 24870465161)) (node (lf 7664849433) (lf 16785836349448) (lf 7664849433) (lf 7664849433)) (node (lf 114393) (lf 6485353923890212) (lf 114393) (lf 114393)) (lf 6886012573489609790)) (node (node (lf 24606232199) (lf 44103720) (lf 24606232199) (lf 24606232199)) (node (lf 50163359) (lf 9021511193108488) (lf 50163359) (lf 50163359)) (node (lf 118435) (lf 9023439096567844) (lf 118435) (lf 118435)) (lf 213295))))) (node (node (node (node (node (lf 34311) (lf 204081) (lf 34311) (lf 34311)) (node (lf 8104935923207842) (lf 25814925356) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25683648159) (lf 9023572777425928) (lf 25683648159) (lf 25683648159)) (node (lf 124579) (lf 6486178826052646) (lf 124579) (lf 124579))) (node (node (lf 20573393541) (lf 215971) (lf 20573393541) (lf 20573393541)) (node (lf 25278370980) (lf 28506630216) (lf 25278370980) (lf 25278370980)) (node (lf 10890808841) (lf 14318905096204) (lf 10890808841) (lf 10890808841)) (node (lf 32408717997) (lf 8599304362041394) (lf 32408717997) (lf 32408717997))) (node (node (lf 4464141) (lf 8454714018508816) (lf 4464141) (lf 4464141)) (node (lf 30174771) (lf 17620549042212) (lf 30174771) (lf 30174771)) (node (lf 32132404879) (lf 8601223675566094) (lf 32132404879) (lf 32132404879)) (node (lf 6669628066400871474) (lf 16244131549252) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 12664958429320) (lf 39909400) (lf 12664958429320) (lf 12664958429320)) (node (lf 10981929802813464) (lf 9016975707610120) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 126675) (lf 11429472128036) (lf 126675) (lf 126675)) (lf 34560925375))) (node (node (node (lf 99987) (lf 222127) (lf 99987) (lf 99987)) (node (lf 27554345) (lf 8457466824130606) (lf 27554345) (lf 27554345)) (node (lf 33849917) (lf 16237689055244) (lf 33849917) (lf 33849917)) (node (lf 62245541) (lf 8599302751428646) (lf 62245541) (lf 62245541))) (node (node (lf 11278859) (lf 42807320) (lf 11278859) (lf 11278859)) (node (lf 6319525391) (lf 34146942036) (lf 6319525391) (lf 6319525391)) (node (lf 14870436743304) (lf 17620136927244) (lf 14870436743304) (lf 14870436743304)) (node (lf 14925209135) (lf 8316593237949496) (lf 14925209135) (lf 14925209135))) (node (node (lf 28089589385) (lf 8456088408053776) (lf 28089589385) (lf 28089589385)) (node (lf 16020005) (lf 17620550615082) (lf 16020005) (lf 16020005)) (node (lf 15187876369) (lf 6626089265810452) (lf 15187876369) (lf 15187876369)) (node (lf 126695) (lf 17623895038056) (lf 126695) (lf 126695))) (node (node (lf 16530959) (lf 7190827272011806) (lf 16530959) (lf 16530959)) (node (lf 65895083) (lf 6626087655197704) (lf 65895083) (lf 65895083)) (node (lf 111305) (lf 6697284791723044) (lf 111305) (lf 111305)) (lf 199555))) (node (node (node (lf 51718789) (lf 212309) (lf 51718789) (lf 51718789)) (node (lf 23533541003) (lf 13218599698486) (lf 23533541003) (lf 23533541003)) (node (lf 101059) (lf 17614231324684) (lf 101059) (lf 101059)) (node (lf 12674084653025320) (lf 8386822664648746) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 10611335695) (lf 26217609260) (lf 10611335695) (lf 10611335695)) (node (lf 32128196239) (lf 29977240588) (lf 32128196239) (lf 32128196239)) (node (lf 10891856397) (lf 6696319766251534) (lf 10891856397) (lf 10891856397)) (node (lf 34288291535) (lf 8598068753628220) (lf 34288291535) (lf 34288291535))) (node (node (lf 40184453) (lf 32250060816) (lf 40184453) (lf 40184453)) (node (lf 8470160935) (lf 16247776401468) (lf 8470160935) (lf 8470160935)) (node (lf 43603) (lf 9019451219403796) (lf 43603) (lf 43603)) (lf 17625267679416)) (node (node (lf 84643) (lf 23129511976) (lf 84643) (lf 84643)) (node (lf 99005) (lf 8597237140579336) (lf 99005) (lf 99005)) (node (lf 17209723299018) (lf 6697971986495524) (lf 17209723299018) (lf 17209723299018)) (lf 206093))) (node (node (node (lf 6977933276680327) (lf 209251) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14645746219) (lf 7473268886903872) (lf 14645746219) (lf 14645746219)) (node (lf 8036632798268098) (lf 17615036634124) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 65918635) (lf 9019867562799154) (lf 65918635) (lf 65918635))) (node (node (lf 27829019279) (lf 54101582) (lf 27829019279) (lf 27829019279)) (node (lf 17062441) (lf 17622155460628) (lf 17062441) (lf 17062441)) (node (lf 16247378252996) (lf 8386544028643342) (lf 16247378252996) (lf 16247378252996)) (node (lf 33874541) (lf 17617452585020) (lf 33874541) (lf 33874541))) (node (node (lf 41758343) (lf 6767926803721240) (lf 41758343) (lf 41758343)) (node (lf 8668436978558118) (lf 11288257239048) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 7755433910044820) (lf 8317000722974740) (lf 7755433910044820) (lf 7755433910044820)) (lf 6849983639570143324)) (node (node (lf 85543) (lf 13216720650280) (lf 85543) (lf 85543)) (node (lf 50691767) (lf 6909211901459464) (lf 50691767) (lf 50691767)) (node (lf 58981) (lf 8387371615160356) (lf 58981) (lf 58981)) (lf 208165)))) (node (node (node (node (lf 71301) (lf 214325) (lf 71301) (lf 71301)) (node (lf 86569) (lf 27425544236) (lf 86569) (lf 86569)) (node (lf 8950050333482142) (lf 13075775757324) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 28627557) (lf 6627328632320038) (lf 28627557) (lf 28627557))) (node (node (lf 22722978441) (lf 212349) (lf 22722978441) (lf 22722978441)) (node (lf 31724755620) (lf 27702369356) (lf 31724755620) (lf 31724755620)) (node (lf 14114132489) (lf 16792815695884) (lf 14114132489) (lf 14114132489)) (node (lf 16524545476780) (lf 8390122273298482) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 10876100105) (lf 6133644954980368) (lf 10876100105) (lf 10876100105)) (node (lf 63792787) (lf 15350793537574) (lf 63792787) (lf 63792787)) (node (lf 8389164252632206) (lf 5992633124538388) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65922739) (lf 9023580830489668) (lf 65922739) (lf 65922739))) (node (node (lf 14868143221896) (lf 6766965536346142) (lf 14868143221896) (lf 14868143221896)) (node (lf 24878338713) (lf 8313700577454088) (lf 24878338713) (lf 24878338713)) (node (lf 114327) (lf 9018628733160484) (lf 114327) (lf 114327)) (lf 9024755801373886))) (node (node (node (lf 9703941) (lf 206149) (lf 9703941) (lf 9703941)) (node (lf 24874667657) (lf 27426068526) (lf 24874667657) (lf 24874667657)) (node (lf 66113) (lf 11429454825484) (lf 66113) (lf 66113)) (node (lf 16799287838884) (lf 9023439365003302) (lf 16799287838884) (lf 16799287838884))) (node (node (lf 53302923) (lf 42810398) (lf 53302923) (lf 53302923)) (node (lf 14914706983) (lf 15344343197704) (lf 14914706983) (lf 14914706983)) (node (lf 20748875) (lf 16799258171404) (lf 20748875) (lf 20748875)) (node (lf 34288819947) (lf 8598480533620792) (lf 34288819947) (lf 34288819947))) (node (node (lf 27955371144) (lf 8456225847008272) (lf 27955371144) (lf 27955371144)) (node (lf 30700069) (lf 16795918985266) (lf 30700069) (lf 30700069)) (node (lf 32401366729) (lf 6907839122527252) (lf 32401366729) (lf 32401366729)) (node (lf 66973415) (lf 9023998516062316) (lf 66973415) (lf 66973415))) (node (node (lf 29846224534) (lf 13215378472990) (lf 29846224534) (lf 29846224534)) (node (lf 25550742698) (lf 9018624975064072) (lf 25550742698) (lf 25550742698)) (node (lf 63051) (lf 8386134664569892) (lf 63051) (lf 63051)) (lf 206083))) (node (node (node (lf 3936775) (lf 221525) (lf 3936775) (lf 3936775)) (node (lf 45962891) (lf 28501911606) (lf 45962891) (lf 45962891)) (node (lf 11428729413) (lf 22307425292) (lf 11428729413) (lf 11428729413)) (node (lf 12674084652486696) (lf 9020691122784298) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 4866634042318787590) (lf 16518892544046) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 16380782793870) (lf 29981968396) (lf 16380782793870) (lf 16380782793870)) (node (lf 5984022775292528652) (lf 9018488341415950) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8953355324476590) (lf 8317006091683900) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 14588969297028) (lf 6133646028722200) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984085014) (lf 16385215880254) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 124627) (lf 9019863536267284) (lf 124627) (lf 124627)) (lf 128635)) (node (node (lf 84517) (lf 7189591663598632) (lf 84517) (lf 84517)) (node (lf 8740695599) (lf 7331012052807688) (lf 8740695599) (lf 8740695599)) (node (lf 32815693) (lf 8316453114640420) (lf 32815693) (lf 32815693)) (lf 211225))) (node (node (node (lf 9808650761) (lf 207209) (lf 9808650761) (lf 9808650761)) (node (lf 28596773) (lf 8951012525644864) (lf 28596773) (lf 28596773)) (node (lf 8036632797480068) (lf 14317562913804) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16805844557) (lf 8386823738390578) (lf 16805844557) (lf 16805844557))) (node (node (lf 23529856647) (lf 62998128) (lf 23529856647) (lf 23529856647)) (node (lf 29655597) (lf 14523743364132) (lf 29655597) (lf 29655597)) (node (lf 6020685853485732934) (lf 12938347837454) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33874513) (lf 9023579756747836) (lf 33874513) (lf 33874513))) (node (node (lf 78361) (lf 25809682456) (lf 78361) (lf 78361)) (node (lf 8668436843023510) (lf 12662652016648) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 45639) (lf 16237689098260) (lf 45639) (lf 45639)) (lf 6849877879488034876)) (node (node (lf 13838868007) (lf 13766476468264) (lf 13838868007) (lf 13838868007)) (node (lf 25954184879) (lf 7331836686534664) (lf 25954184879) (lf 25954184879)) (node (lf 120549) (lf 8317827504185380) (lf 120549) (lf 120549)) (lf 207143)))) (node (node (node (node (lf 71303) (lf 213303) (lf 71303) (lf 71303)) (node (lf 10767881) (lf 32257400876) (lf 10767881) (lf 10767881)) (node (lf 17071673) (lf 11427307333644) (lf 17071673) (lf 17071673)) (node (lf 30726757) (lf 12941569062950) (lf 30726757) (lf 30726757))) (node (node (lf 5921439234722948) (lf 210303) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 12342799) (lf 53540940) (lf 12342799) (lf 12342799)) (node (lf 27030030985) (lf 16793084132364) (lf 27030030985) (lf 27030030985)) (node (lf 16524543891628) (lf 6697974670850104) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 4463113) (lf 7259544870211600) (lf 4463113) (lf 4463113)) (node (lf 14968341) (lf 14525087119402) (lf 14968341) (lf 14968341)) (node (lf 10892384841) (lf 6696320571557908) (lf 10892384841) (lf 10892384841)) (node (lf 32828005) (lf 17620136939600) (lf 32828005) (lf 32828005))) (node (node (lf 58030741) (lf 23126890526) (lf 58030741) (lf 58030741)) (node (lf 50688665) (lf 6625950216243208) (lf 50688665) (lf 50688665)) (node (lf 8670640303869078) (lf 6696735035905060) (lf 8670640303869078) (lf 8670640303869078)) (lf 17347443265))) (node (node (node (lf 18094597) (lf 216393) (lf 18094597) (lf 18094597)) (node (lf 24740449416) (lf 32257925166) (lf 24740449416) (lf 24740449416)) (node (lf 34544646841) (lf 12941289080844) (lf 34544646841) (lf 34544646841)) (node (lf 29150759) (lf 9019454172193834) (lf 29150759) (lf 29150759))) (node (node (lf 9432437527680004) (lf 44123688) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 23533014671) (lf 14524541333512) (lf 23533014671) (lf 23533014671)) (node (lf 53843595) (lf 17624968783884) (lf 53843595) (lf 53843595)) (node (lf 32409243343) (lf 16379960414264) (lf 32409243343) (lf 32409243343))) (node (node (lf 47000211) (lf 8457462797598736) (lf 47000211) (lf 47000211)) (node (lf 30702101) (lf 14525359225912) (lf 30702101) (lf 30702101)) (node (lf 28105347729) (lf 6486176410133524) (lf 28105347729) (lf 28105347729)) (lf 64875193)) (node (node (lf 17055257) (lf 14040012199966) (lf 17055257) (lf 17055257)) (node (lf 33604330666) (lf 7330049980126216) (lf 33604330666) (lf 33604330666)) (node (lf 113363) (lf 6697697108586532) (lf 113363) (lf 113363)) (lf 198921))) (node (node (node (lf 39654023) (lf 218455) (lf 39654023) (lf 39654023)) (node (lf 11818533) (lf 7191381591232576) (lf 11818533) (lf 11818533)) (node (lf 5840189336935760900) (lf 12667215434764) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29152811) (lf 8601227433662506) (lf 29152811) (lf 29152811))) (node (node (lf 21378702987) (lf 50415168) (lf 21378702987) (lf 21378702987)) (node (lf 12343825) (lf 14522663851022) (lf 12343825) (lf 12343825)) (node (lf 29717011141) (lf 8596413312158734) (lf 29717011141) (lf 29717011141)) (node (lf 8953285932850350) (lf 14318911397948) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14433815) (lf 22588444696) (lf 14433815) (lf 14433815)) (node (lf 33200369331) (lf 34418262120) (lf 33200369331) (lf 33200369331)) (node (lf 6128983214411523140) (lf 12939153143828) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 130811)) (node (node (lf 23264053893) (lf 6767928951204904) (lf 23264053893) (lf 23264053893)) (node (lf 17062723119) (lf 9019861925654536) (lf 17062723119) (lf 17062723119)) (node (lf 48719) (lf 6909215659555876) (lf 48719) (lf 48719)) (lf 220441))) (node (node (node (lf 4758337233298133510) (lf 203117) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8199096845) (lf 32262643776) (lf 8199096845) (lf 8199096845)) (node (lf 54366919) (lf 17616110380044) (lf 54366919) (lf 54366919)) (node (lf 16805841485) (lf 8598067411450930) (lf 16805841485) (lf 16805841485))) (node (node (lf 6132957785691270) (lf 99964) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 29643281) (lf 15349719267364) (lf 29643281) (lf 29643281)) (node (lf 6020685853350202382) (lf 9020137608869902) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34557254353) (lf 8390123883911230) (lf 34557254353) (lf 34557254353))) (node (node (lf 5047131659050690568) (lf 7472851201331224) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 14970393) (lf 14311925749768) (lf 14970393) (lf 14970393)) (node (lf 60951) (lf 9023436949084180) (lf 60951) (lf 60951)) (lf 6886012574028586078)) (node (node (lf 5299825683971458054) (lf 27692932136) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34276212399) (lf 8317823746088968) (lf 34276212399) (lf 34276212399)) (node (lf 120551) (lf 16239836581924) (lf 120551) (lf 120551)) (lf 203051)))) (node (node (node (node (lf 75403) (lf 198969) (lf 75403) (lf 75403)) (node (lf 10766857) (lf 24473267246) (lf 10766857) (lf 10766857)) (node (lf 17070649) (lf 12939141589004) (lf 17070649) (lf 17070649)) (node (lf 30722597) (lf 9020140830095398) (lf 30722597) (lf 30722597))) (node (node (lf 7048439728771718) (lf 217471) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 29122087) (lf 54065230) (lf 29122087) (lf 29122087)) (node (lf 29180138121) (lf 17618526308364) (lf 29180138121) (lf 29180138121)) (node (lf 15195741743) (lf 8316455798995000) (lf 15195741743) (lf 15195741743))) (node (node (lf 8713) (lf 11564231970832) (lf 8713) (lf 8713)) (node (lf 30702131) (lf 28364558378) (lf 30702131) (lf 30702131)) (node (lf 10892382737) (lf 8314801699702804) (lf 10892382737) (lf 10892382737)) (node (lf 32946899156) (lf 9023582441102416) (lf 32946899156) (lf 32946899156))) (node (node (lf 112828) (lf 8948808938970142) (lf 112828) (lf 112828)) (node (lf 50166443) (lf 8385168833792008) (lf 50166443) (lf 50166443)) (node (lf 23368217) (lf 8596691142857764) (lf 23368217) (lf 23368217)) (lf 67501761))) (node (node (node (lf 39129733) (lf 210255) (lf 39129733) (lf 39129733)) (node (lf 10492233332577826) (lf 8953346571952174) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 34410429628) (lf 22038988812) (lf 34410429628) (lf 34410429628)) (node (lf 64868007) (lf 6909079025907754) (lf 64868007) (lf 64868007))) (node (node (lf 9434640309031940) (lf 14044990838828) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 32123999887) (lf 28362950668) (lf 32123999887) (lf 32123999887)) (node (lf 8247326714725514) (lf 8313701382760462) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32409231023) (lf 9023991536740408) (lf 32409231023) (lf 32409231023))) (node (node (lf 22295061) (lf 8950593766330384) (lf 22295061) (lf 22295061)) (node (lf 93751) (lf 14525360274492) (lf 93751) (lf 93751)) (node (lf 14390073069712) (lf 7330601346556948) (lf 14390073069712) (lf 14390073069712)) (lf 64336569)) (node (node (lf 18979) (lf 41482270) (lf 18979) (lf 18979)) (node (lf 16794286637) (lf 6486174799520776) (lf 16794286637) (lf 16794286637)) (node (lf 128735) (lf 8316178236731428) (lf 128735) (lf 128735)) (lf 208137))) (node (node (node (lf 43851399) (lf 197987) (lf 43851399) (lf 43851399)) (node (lf 8199099941) (lf 13769697693760) (lf 8199099941) (lf 8199099941)) (node (lf 28641168005) (lf 14316489167884) (lf 28641168005) (lf 28641168005)) (node (lf 62248619) (lf 6627330242932786) (lf 62248619) (lf 62248619))) (node (node (lf 23526186631) (lf 53560908) (lf 23526186631) (lf 23526186631)) (node (lf 29646377) (lf 16385203297294) (lf 29646377) (lf 29646377)) (node (lf 8318658068976836) (lf 8315762967077902) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29679209) (lf 9021518172430396) (lf 29679209) (lf 29679209))) (node (node (lf 40185479) (lf 6767377047903256) (lf 40185479) (lf 40185479)) (node (lf 24878337687) (lf 17624990548084) (lf 24878337687) (lf 24878337687)) (node (lf 32940337813) (lf 9020138414176276) (lf 32940337813) (lf 32940337813)) (lf 17346914877)) (node (node (lf 15691170269858) (lf 7190828614189096) (lf 15691170269858) (lf 15691170269858)) (node (lf 17062194719) (lf 8316449356544008) (lf 17062194719) (lf 17062194719)) (node (lf 130783) (lf 9020278000614436) (lf 130783) (lf 130783)) (lf 198949))) (node (node (node (lf 27015844487) (lf 209263) (lf 27015844487) (lf 27015844487)) (node (lf 25412589221) (lf 8953348987871296) (lf 25412589221) (lf 25412589221)) (node (lf 54365831) (lf 16792278822924) (lf 54365831) (lf 54365831)) (node (lf 6561611630827837484) (lf 8317004749506610) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 7259959083474566) (lf 6132545443344400) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 10703751881969680) (lf 29973598244) (lf 10703751881969680) (lf 10703751881969680)) (node (lf 28105870991) (lf 9020687364687886) (lf 28105870991) (lf 28105870991)) (node (lf 34423037136) (lf 9023992342046782) (lf 34423037136) (lf 34423037136))) (node (node (lf 24870464137) (lf 8458288505067544) (lf 24870464137) (lf 24870464137)) (node (lf 17068585) (lf 17610473216008) (lf 17068585) (lf 17068585)) (node (lf 111303) (lf 6626091413294116) (lf 111303) (lf 111303)) (lf 6885977045520137278)) (node (node (lf 31052354215) (lf 34135407656) (lf 31052354215) (lf 31052354215)) (node (lf 66944695) (lf 16236078485512) (lf 66944695) (lf 66944695)) (node (lf 124651) (lf 8601364067310628) (lf 124651) (lf 124651)) (lf 215343))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1159ed25d4484b0e3862e18c971a21297f5153c09a5e1838e153976e7b084565e797ea189862e18c97b65c697f60228c560f2850a5bb97ee0538c1e3728caa1218fe63d390e633d90fb26089967a997dd153c5220e3854e5f4903e5e784565d4853e14e97f25c28cca05584a61cf90435ed863e5fd85025ed97ea5fb872a37288465fb97b639e97fa3808ec253e4fb743e8fb540fc38e189862e18c97b65c697f613f884b0228c560f2478722480c22848c76241454f148838e151853615097f25d4970a3328456055979e129862613f97b5026c38e212971a022809a79b83ca2f88c4e3159e665fa97ee5fd8dca153903e1e185227d584a61d481565f485425c2503f12e84e62b0dee65db478710785fa40090063d38f563f990421c3976e1d197b63b287851c3ccaa11f454f212971a0e3808a02683ca2f89e6619f8c565fd854e5ed87461ce976e5f49f4620a979d153c656209979e1a897d1026c84a5c6841e0e384aa026976e1c3979e1158abe5d49ec25fa867e7ce8c6a7998fe63fa8fee2fc8bfe3818e163ac8f4e3d58f5a5fd90023f590c630883ea153800e5c28bd632b8caa5fc97ee14297b61d9858e2b0884617e4ac336c8dd63678f0e5fe470f212971a0e3870e7998e165fd86567d9470f026976e0ec84aa212971a09b808a107957255d867e7d59f3a3f98f4e3e0900240f9f6214297b65bb865620f814e5fd85fa36c870e0b7829e2b18ac25f7806e05f89827dbcd1a7daccb632e8b8d7d8c09a5db9f567ce8fe63d390027d89f671e497b57d8d7ee12a841e20f85fa7d7cdca5fa5f575db9ec214a86c65f45f430cb8b8d2afdf425db409b212971a14097ee13f97b60ec84aa09b808a107838e1d4875a122849612697d22098abe3028e1601497f602686565e784565d497ea14d8c6a37283ea7d3c5fa464cfd244490012afd7b65f488265fb838e79984065fd86563b2979e11587125d4853651444070e39e665f4826e022957255d8abe10188962e38ac238f440730580521018c160148e660b586d92afc38e799826e022957255d84561c486aa1ab871e5d4829e14d8abe4648b2e3058902014484b107884a5db940212a84fe14097b65fb86525e784565d497ea31a8c1e37287525f4853620985fa4028f5a4368c8d500d4025e787465ed866e5fd87227d35ed75bb84e27b9484b212924712d96ed212ded619f884a7d397f6198979e5fa84761159ec27d58c4e31692465fb97de26596ed7d6d00217f5f570e383ca008805602486225bb97de2ff9ede260899634a97ed7d3c38e3158e160f28022188484b11d841e12a9f4e5e784565d49ec25fa8c6a21297ee32a8c1e372847e3f99f533d390d2323484b12a850a5ed96ee19b9f1e5fd8fe63d3900239e97fa375884a17e5f3f21297f97b5c4761079ed67d39f3e5e75f4f12a841e19497b614296ee5fb814e32a84863f98f4e43490e65fa8c1e3728cf626089965f79f262428c997d2c6e211b5ed77d1979e19486625ed9ed65fd5f4711d9f431079f3f11597527b097ea31a83e63f58f563fa9f3b5bb9f1f05384b611e5ed7107838e3158e160f2802a01580925bb97de1ce814e12d97d214a847a3f98fea3d38f564008fd67cd9752115979e5fa882a17e9ed636c8dca2609f1d7cdc3e63188c6e7b58c165fc899632c97ed7ccd1163fa5f2f0e383c97cadf1a3e05f27223809231688d57c8c88e0248c5a2365f1f34997ed7c6d1123f95f1732f8d21406d1164065f132d2831d7c3c02e12949d32c186d9271c9d22dc89c57c2c96e2725f0743c9f0342d8f8d7bfcba62b45efb3e29ef744290597bcc38e0ee5eef0e3809231683c17bad10a3f1517b45e862e190979e5cd83ca0ef845645d97e97b9c7465ed5403194862e5ed87465e1538b055917a0f28bde31384a65fb857e3728df65085177500975210c938a148917601583b65bb8d2e7b7976e15f97f236f942237d9ee332f8d297b7c14e7b59edb3d38fe611e5ed73e0817d500d75245e94027b4dec214e853e5c297f20558cca12952473068c4e5fb8caa372847e3ecccf63f991124394d2f5bb970a09582124914d273498bde34b454f0e180a615383e907fd1323ec41fb07e802e07f57db5cd97b619997195ddc0a231a83e95dad76a14c852a5f6576b5dd85465da5ecf2be8af67b2c15e2e35ec70568b8d41bd10241b5ec35d485265db5ebf06e83597aec43210897397a3cbba7a35eb715c9eb33328da1333ccce1295eaf1da9eab3ad8eb2305495723c88f6106494b2558afe2525ea72238ac631488dd7a8c38e31683c97a7ccc63308b8d7a6cb520c65e972d4831d327d1224234c9b3278bc63265e9320087fa50f5e8f23b8a217a2ceae3c64dab25989bd369cdaa2fb8da57a1c7267a0cb560c743231298cce3348b8d0c3c3222c1830d79fc2c60d95e7b162841979dc2aa09f82ed79ccb222c0812a2535e6f3018bde79ac08a0f25e6709b8621798c37e0ea56eb798806a01796e9798d8760169731) (ReplayFast.packedGroup 6 0x16283aa5c28fbe0549ed9433c7c611e8522003973615c856a1d197f25f497b613590ce36f97e911ec6a60e6800e5cd847a43b841a31e97ea5fc8c2a36f90f65db87461d497b65f484d615190cd43dc39a00397360df84ae14c8cae11f8fee4428fc60ea8072799971943bc6a63e1c39a00c862130fc152416447b1a9839a2fc8e1610697f602f970a11e976e1d18f8511ec00e5cd8c3e0df852e12b815211e8fee4428fc62b0401332b8c6600450cf43d88263f083ca17e47c75d487c67b085361d497d11f1c00e5cd837e1f191123ef90ce43b4ac32b083a9439c00e439973543dc00e5cd84d600397360df90ef43683aa439cc2a5fa50db00397362b0c06a5bb47c75d487c62b0503f052821205b47c74118fe63f4800e5cd837e19f903e1a883e23188bc62f48c6e5f4800200280a65fc970a43383aa1208fc25db9116332857e40187465ed882617e87c636c8ee636750cf0039736431c4da5bb4ac35d4839a0039736431862238597f62b0800e5cd837e433976e1d1866a5ed50cf3f98fd211f847a2f4800a0fa50c73f9826e433800e5cd90c62b0c4d612b8ac1431c00e5cd837e11f90c5433c00e5cd826e3f98fd25d4837e2f483ea002905a431d76e1d197d9416c37e12b8479410cdb2346503f00397360df867e1a9975210883e53eccb422cb40cb03284153ebcc822cb4f8f0239ea53e1c39200397365ed97da18d866a5e197f61a98e167994e9b1e485153a2ce8a2c08e99004c4820048bd53dad00a3d9d10a4364f6308c96ed3d6d1163e14f571f98d9d3d4c56e02f84a62fb84193d3cfd2444900217d4d2f3d4801532acc4e3474abf36f8c8d26ed19218048df0e39e69212c9ba26a8b8d20fcf6a3eb475b2e289c91c3cc4e0f1c38e0f1454f22388dd13fc0be10444073e183cb44590050efcc56026c38e0ef400f026800d0eecf6643d417f4448fd1026c3820e1838a5d4976e5e1809a115979e05f83b213f97b6194865620f971a5fd8e16125849a12287521d6840505fc3825d4809a115979e0e297860e1976e0e394025c6808a0f28c565fd874619597b5026c3865db838e05f809a31385020ef417f0e297860e19ed65db409b02683ba05f97f5003c38e003854e12a9ed20ef454f003860e5f7838e1538c4e0ef83c61428502008802a015808a5ed96ee5db971a053866e194863a5fd979e5e18e16188867e7d586a67ce97523f98fea3d38f563f59f3610c97e9153c00e02697f60ee817e5db854e5fb8c2e18397de5fa8dca5bb814e2658fb2121460f0e3809231683c50eec09a5fd97ee0e39eee0ef83ba5f78bda006808a5fa96ee271971a37289965088d2e192866245d8df65e1979e1a99e79153c09a5fd97ee0e38ca23298caa5fc976e05f9eee0ee97de00784a65bb89c615f899634b417f5fb838e13f97b65bb865618f866e5e797865c6808a0f18be23169e665fa97de27186a61a8848a265975215397d1026d7ee0e38c560ef83c60088056024808a5bb97de271971a265817e0268caa5db84fe5ed865218e979e5e18e16188875212286a65f497525fa854f10c85364e7417f7d797ed026d7ee30c8996222838e33d90ee43c8f5a3d8905a3e388ae09f817e053976e13f97b6194863a5e79786385862239e872638092fd003c09a5e1854e003979e189862e18c903e21297b65c697f65db84aa0eb850a7ce96ee5fb8fe632a8f4e43990fa7d78cf630797e9003c09a5e190ce00384fe410400f7b997ea115975231a854e0269786107976e2af9f3a1838fea3d58fd60fa800e43197ee307870d431c4565d497ea31a841e15390ce5db9f3a3fa8f563f583ea003800a0008fee3d690c63f98f4e3e0809a5e18abe18383ae0ec9ee614297b65bb863a18f971a5fd917a5f79ea6260817d45ed0023e08c262f58ca232b97f245e9ede08c81757b7c982346517b36c8de27cf85f9433dee65fa84565d48c6a153809a5e1841e433805602483b602296ee5f7971a2228c2618e97b645e976e7d19f1e7b7860e3fb89822658f5a5fb90c62f58ca234a517b5f78c2631a917a32f8d1e1cf8db25f4868e0f99f537d48fd145ed7de5bb97ee271899645e50cf7b997ea115975231a854e02697860e383ca3068c4e3168c565fb97de5fd888a382870e433976d4e2cf5a3f650cf0e383ca31697de31397ee5bb89c6265938a34b470f1c38caa3fd8bd63d990cd7b9dee6491d2465db5ee712a97ea115975231a854e0269786107838e7b997f27d883ca3068c4e3168c565fb97de5fd84e6329888a38297b62f5873e43097d23d5868e3f583e57d8dee612a809a5e183b602296ee5c684ea19297ee5fd8cbe3478e7a37f5ee77b984aa1159752153809a5e1841e0e38cca129857e15e970a5f480a61a383e23f48fd63d38f564348f527d883ca015809202296ee5f7971a052888a09980157d8d7ea115975231a841e3068c4e5fb8dca3235ee712a838e00783ca7b4d6ee31384ea5fb454f02697860e3852215384aa212979e)) (q (ReplayFast.packedGroup 6 0x3eb45570e1855513fc39213f5eb72f09ebd255c3922555e8b31e9eb5333c39633357872ef9e89233c88e23348db22388d9388ca9e38842772a882750f0c38e0f044170e48415106c39210644130e48411103c392103440b0e484092b6ca962b64acf2a58acd2b5ca962b5497f225897d234c88e23448d722388d5286cbba28649072248905129c3961294a1f2ee8a1d285cbba2854a232ee8a21289cbba2894f232ef8f213c4cbbe3c44f1b2ef8f195cdc00e5cd40130049785188c39a1885e670e69e650d6cbc20d64f172ef8f153c7cbbe3c760631fe9fd97dece567de5e7f2f09e7d817c0525f482b60c4605b0488261815cb4e3a4605309e83350d9cbc20d9604f23c8b2d812cbaa0cd604723b8a62254604301f813a80fc0320a7603b25989c980dc1c680cc8020d8cbc20d8435f2ef82d2205835d80bcba60a6833580acb2a0c560272ee88ee2cb602319886726da601f3928e95806c3160c782867f05ee72f09ee5805c7fa0b486d1804d09a44a600f0f49c3d248d08e248600b06b81ba014600729d81220c48b2625460030ae81220c45fff28b941d7fece521c98e957dccbc223b8a627dc5ff741f90652acca8e2ac4f5f3928e8d005c01642d8f5d44cc12229d825d30fcbbe30f509b42e909941fd13241f524f17a85e64935ed70e59ed57fcc7ba7f84ae72b98ae21a74acb2a58ac93eaca963ea48b722d89c57fbce4e3a14fd32028bbe3f45feb2f08fd17f9cbc20d75fe30f4869d7f7ca5e7a35fdb2f082d20d95fd72598b8d1b3c9322cb46cb1b28b2a1b35fd30a482c22d283157f3cb761d8571b2f0971930fc7fe30f5fcb28081f955dcb6a55d5fc70489e957f0c10e03d80517efca8e2278aad7eecea279a502b44c90297a1cba67a14d873619fb5428d1324288af17edce563978c157bfca967bf5fb344f908744090857ebcb222535f5f2f09f5d5fcdeaa5fc5f0f2ec87c27c35fab1f39fa71e388717e8ca9e2e357f31fd87621d9861a5fc5f9f07480517e6c2ba7e45f972998a217e4cbc21f5835d7e3c66a6d95f8b1a6903344390313e9d10e3e95f873938e463055f830a280513e7caf23e7913242847f32ef87f20d75f7f3aa8ea63055f7b2a78ea63885f772ef8eae2028f217dcc1ca2864ad32a58ad12b2c8b22b25f672ea8a5a25989c17d8ca962b25f5f202835d050cbbe2068d7a3c7413f04f801a0505f573618d923055f472a3827e2ad5f3f1cb88857cecd5e35a8c157cdcb560c55f0f34e8ef51f8cbc21f89575411cb564115ebf0b39ebd7b9c1ae0d65edf1009ea940ed04e40e4fe71de8fe57b6cb4e3a55ed732f84a544bd13244b5ed32ec8e421e98ef17b0cbc20d787620b182d21885ea709e83317a1c2920ce5e6b2ec8e421ef8ef15fcc4a230557db39087a650857d30a38282014511f23b8951424d1224474ed74248ed644391255dbc92a423d08e44890695d4d10e424571b1fe95770b4835d508cbb23a88f2e3f98ef2500d11e44891354e7d08e4488fa1436ceae3928bbe3cf87da3c550c70ae8315411c2c20c54feb2a58e3a7a78c153f9cf2e3f6cea23b54fd30ae835d3f1c97a2e343ab2d18e8d01ec07a0ea4faf2d08ba62b34fab2e888b22b34f6303a8fd24448f6d3baccca3674c3f3ab8e623c540cb0e48c820324c373938fad1f2cc062fb80b21044073003973643180710e9d0ba3ea40733d88c365f4883230d97d214880125e1800e5cd837e1f2970a0e99752162856e5fc976e32b847e3fa911640180710e9c68e10885f6402910a0e98fc51f2cc365f48522004978600397360df87ca5d4868e10880a617d91920f847cb436979e004978600397361f297fa1918e7a5fd47cb30d97d2148800e5cd8fda40091123f9904630f976e15c97f23ba834e1f24fdb148800e5cd807301c85f50e9cbc60df8fda0e983e5491c4aa34750db0049786003862a5cd4c3730d800e01c97353f1c37e3f18fda0ea80020f84c3730d976e148800e5cd837e49190da5bb814e08c816e3e28f8244291123f18fe60ea8bca12052474918c370049786003973618d873e5ed43cb0f28fc1004c0125e7800e5cd8c365db87464e74c3730d94225ed4c3750097d214a874a003973612b80125e7843a0df865a197971a5fd90da30d83aa3ef91123f99f3955ccc4634a4c37003973655c957630d5423004979e003864e5cd5403004979e00397361ce939f19397b530dcc4230d97de5fb808e2129ea54bfcc7a3329f0e106517b2ff8d1d45dc2c27a150fb2d58e4a3a4455732b8556054848143dc1ee02e8b2d43bc29e439cba60cf50cf222899622b50bf0e68e16188505f0e68e1e188505b42d905d381cb720cf4ac30e68be218848ab2f88bfe34a47c723d805111ec88a2aa88a9004c00e5cd801201cc4425fa401300397360df87c61a9847a14890ce5db84ae43997ea01c8e062b08fbe4448fe642f905a00481525fc858a5c24ac300397360df8ac101cc00e5cd84ae148839a0df9e6643d971a5fc8072) (ReplayFast.packedGroup 6 0x7580518b5ce022808df18b4c3920e384698b3c08a0248acd8b2cbf63008da18b1cbde36862c31068e5e31e8f218afc11209862bb2e99f618adcd768acca6637f62af2e990218aac07e11a5f9f897a07a7f983620a682ce7e762a72dd87658a8c3f6321629f23b8a02254629b30d84198a5c9760146293288a28f2c983653eacb423ea628b32e897d8a1c4a63328cbe37e43472e9829a0d149df35488e625789de3bf600b897a00a0d862837ed8f1d89fc1b206f805189ec11203e805189ddf7e361cf163618f1989cc78e21f626f324a26b42c8fcd899c41a11a62632c18b26253621f049a21d897c2c67f9625b18f8699895ca7609862530b19f91893c48a145624b30a83c9891cc9203aa2433de90dd279c95e279623f122875d88ecb8a3c660870b3a08588dc7d61e2887d88cc1c60d8622f25f8b8d408c78e0ce49a32e5889e26846772ad902219d622b7909d121919be9889deea3e2622333c8ed9887ca76252621b88684ae13684d662c621b88698621389b29886c4b612c986d885c4ae13698c90b6c26a0b6603f006a03d884c08a883cc567cb620b4c493820da9295881c01e00f829d880c57a37c61ff023854d87dcb962ad61d72ce8b364bc5f8f4c2a1f64de5de3778a1d67e39ce5875c63e1919ba9778dc028759de187ed2d24d0836a498503b40e909d87dc36a4a361f309b829d87bc89e2ac61eb8048fd9879ce1a79961e33859e65877c762333875d876c01e12961d718d9d29874c48a1d961cf2ea833d872c49a305514740e9145408d09a4085f8b3909f8a44e5f337cc90053ebc12a1c782c27a548bf22f829a3eb61c735e8f1d870c71a394a1a586fcb4e25061bb29c825586dc01e04c47df1f78875823cb3682361b305580513d4c1563d461af33285721294cab32f8ca986acd7a5e161a73d19ed9868cd76285619f2279d95866cb2a0d961977df8f11864c3f2119618f3118cb2305618b0fc846d3d7cf3e3d761733988d8e85c61873ab8761860cbaa0d0617f1628da185edefa2296177128876585cc7e67df8f1585bcd8e3608c1585acc4a23561670758359822c9062cb49a32aba08a268616331488cd857c2be04d615b0a4a079855ceae3c8615323b8a15853c2c20c7614b15f9eb1851c1220c3614329c89c984fce46388613b2c08b2a0c461372d5873280aa12584ccc52236612f3ab8f1184ac8e681961272d587323a561230708051847c7323a2611b2368c4a272611707481de014504f02f904d36aca5636a61133cea01d843c732047830d842c2ba7b99eb65f461073928f11840c61a38860ff3908ef183ecc5a15360f70ae835983ccb2a0c760ef0ae831d83adeaa2e360e707581e25f4605f0afa05d816ca6e81660e32c88a25267df62226899d5dbc89e2e5976e2ac60df0aa86ee0bb60db8048ecd835c1e20d660d32ca9fe5833c08e0cd60732e6827e81c60cb2e289cd399c3fe3998c85831c08604c60c302a813182fc80a82eceae3c560b72a9889e8279e1982ccb223a560af25c8d62285508f01f813124ac92a4238aad283de9e283897d82ac8ee28660a725b89c1828c8e627850ab32390aa435609f02188d1826cc46347511725a8b8d0b5c2d64455f8309880fa0449f81825c1260985f832598baa7d989ca096833634281b67e088d9824c1262d3a045277dfb2277608f2278ab2266a08b41e909527ac9ea7ec8ef5248cb9622789222ac60870b180513bccea23bc608331488d581fc96628543cb79883ca181607b2e9833581dc2c609d607338c8ab581bcc7a106606b7a78da1005c0162f55ea30249ea1819c95e27760232c88e91806c08e235600734e87ba3be60030fc86c97fcc9a62e35f0f3a89f0d7e5ce523a45f1f23b89417aec07e0218acd79ec0b62cb5e772309f615ddce722cb52ff3118c4a3a1924f2c88941448c08a2b551170b28051444c99a277907e41c4feb38d8fe9443cb4a80643230e58321442cb5280151073909ff1440c36a4b750ff2ce9e7543ac66e80850e3173924d310cbba7e5407b31080793d4c3963d450cf30c90cd432c3964bf50c310b9eb942ec4365dd43870e19f1d0f8c3820f8504f0e49e79184c38a18443eb0e083e90f9c3820f944830e18481121c386121447f0e1847d229c88a22948af22288ad278cbae2784ab72a38ab52abca8e2ab4abb2a38ab93bccbb23bc43532ed83513bdcbb23bd4eef2ec8eed3bfcbb23bf49ef2eb89ed27acbae27a49df2eb89dd279cbae279502741390252d9d0ba2d950af42e90ad3ddd10a3dd50ab44590a934bd11634b505744590553f0d1163f050b744590e941ed10241e4e0f4438e0d429d10e429501f443901d41dd12241d504b41290fd42cd04a438506341290613eed0b63ee4f9b42d8f993ded0b63de4f974448f95383d1063834bd74328bd542ad0c22f54b6742c8b652bcd0aa2bc50a74298af142bd0ae2bc43ef0e083ed2b2cb422e88ac93becbb23be5ffb2d59ff97afcb5280050471c990453ebca96))) (q (q (ReplayFast.packedGroup 6 0x74b644b4a283724dd40f32938a324a140ef03b800203c634b3be9fb227962f71c7831d8a5c2927bf61ef2009fe582ac1ce298a0a9850ce623958621203c2d22039fe5829cb9687b60734a68372482600706f80fa0944bd310c8bd1283cb72283576f2cd976d248cb362485f0f1ca846d50ec7c250e5ed3390a005757c2c60d64aef1988aed740cf2a7c34e0f2eaa1412a4ca9238351030dc910143fc6ee43f51cb2ef91c9737cc527b44ee33a88ee1731cc7a8bd5c0f02ba349433cbaa829437f2cea07101ec37e01e50cb01b90cd387c5724324e1b3868bfe2fc8da23878f215adca2228788fe8a54f1b3978e567df9f3a3c64fb32a58fb147ecb8e283c15a28351132579111472ca9a2248b563928b2d467dd3e63c899674c4f5f1e38f5e463cf462214f5f1e3a1ce3d7888e8c1802a2f983c63028e3e3008d1a147917e462d6b6462865619a9b7d462dd3e775865e6e74f5f1e3888e8c18c0a2f98e3e3d78c020138bf600e811e45d888621c86223d187d2367841a0cf8baa912919e757918a18c9d3e63c918e74c518b7379cda36e918a47e519f2fd888e8c18c0a2f98e3e3d78c0236791ca74086567039cc2731853e36e919d472c63e18991c9757c88e769991e4639dd5740c88e74098ea4639d21472c88e8c18c0a2f98e3e75d9d5e63f918f4628996472517f45f918e4728cea47e56b775d9bf61939dd5596d65a58186465ad62bb22388962ea8a722704ed738c8ed62ad51c72d1a2b9462e4424708ce2479517f45f8ce233c918945fd1c6339917d910cbaa910644f1f688718c1cba68c14f5f1cb8b563d7644b3008be63468baa347a4471e5833d910c88e22589cd789de2236e9e2590fca6e270643b8b89a9a18a9a4190dcd9e289643306180d209450c38c090c26c3843e5d5642f8989e9513cc39e13b84f212f49a329289a190ac72a22163072d2a305909ca66906642328ba19d907d8fa12e98ad906c896224a1a1905c02a00e813a904ca7604b640f223889286f640b2d18ba62b364072d18acd900cb562a6889239482c22cb63f3305a3f246d8f3647b63ff0db91658fece523c75b5f6d7a3fa6e0863675063fb18a86266e85b5f6d79cc61939cdd8fce3f230563f71f4887d8fcd1ee3ca90da47d63ef3cea1058fae31a3468cb63c460db2e6a0da2ad63e72979f1d8f8cd3237c63df0fc87f61b65ed32b188d93b8cf2e7b44ed3201a0b92d6ced22d68ee1101c15633284058f6cf26221531f4f4931e1ef93ad8f5cd723598c158f4c01a00782018f3c39a0e58769388ce2230550bb0e090b98f2c0b204b63c72c78afa0c463c32fb84a58efe26a32363bb0db92ad8edc36e4cb565359484c256a63b30db92b98d0cb1a2be8e91566e34256684d6560634313684e257b55ff45c916e7f0557b12da341504c9965045563558957a10f95fd558c44255863af31e84158eac0b202a85994d2d35222793498e9c0b2105556311495618e8d4525408d52536639f31e840d8e6c0be102547f51f8f2a51b63973298cf550ec7b21ef94395a7cf2e51d562301f8135574c0b210453b702c84094cad32a5748442588532b10c842257f531b4c6932a1ed93b54c6c7c21ee931956fc90a29e55b356f854656c55bf56f85425a76227889816d8e4df0205b55f320c95f18d5c56e8d5561b028a37156cc522152853e56ca356586638f31e84118e2c68a0f94f333cc8f3655643ef02883ed8e1cbba2f0a38302a82018dfccae120637b36f8c66324637702985628dccc6e0fa636f36ca3198dacc6a0fa6367324a36342c8fe18d7c0aa07c51934c892ae0da9235054c15214b919217d635b31e84fd8d5cbba2f0815659dc0be08046971a5967611095e58d4cb563a54aef194865a6e9469710e844e57f46931a58aee1a4634f2d38b5604e634b0bc82d98d1c15615b84a57bec06e2299efa05c626f319a26d8d0c14e7cc626f30aa26e8cf617f32c8c7a3798a0285f633f01a9e618cedf26235a33702184718ccc9367c95f3332b853217f91937cc84812f4c0a62f4440715f84a505dc5fe10181752f4cc6a14e85fe46483e92f1cbc62f48cf58cbd0623df5a6f8cb9a6e1999b458cbc63a18d9a258cac7ea88c63273548ef58c8e322196862e6d663236df8642730631f28c8a3a541631b32c8d198c5c0ae0bc9b298c4cd6e23e8a15230cba22598a5634288c226f49a32cd89a18c3cc463a1630b32f8c4e1408d218c1c2922b36303110843211497218bfe2fe6e684da64462ff13884d661f62fb35d8a7e3805b2b01f813913bc4ee6ca98b2131986d6cac4d26ca44ef6459b9e1309c8912fc4be13284ee6ce44bf63184be6205d0b73598de13e9d098bdc57210362f36e584da6435b2b13d9b298bbd09e40986798bad88a13a9bf56bcc6466bc62e762384ea6fe5d5b756862a6ef5c9772584b664c62e38b8a2e66d8866268862e7197865a6a262e37329a6e19c9b458b7c4b612b98656c8d8aa1369b218b6cc4e026504f31e904d078c1e2) (ReplayFast.packedGroup 6 0x2a5a755933e026933a7572a78e3d9d4c78e0cf674f3988f219d2c6161a980520eb84697eccefa7ec89ed711c7ba0f49c459cec6b29ce67470168c1e265a74324688a51b1c6c6413673f140a4f99cec58211584096a6c0ba0308b2e0c18b4680f5a936a49a9a19a9a259cdc72e8d467333928f3a849672f2e6a72b38ca7273b58ae25084cd333484a59c8c2c239487269165e7738e8b4679d52ff2d392fd840ce5a8404cbb26a8cb9829cb368295f832969f8182dc90a82d55ff04795fd277ca2e277492b2cd89297b0e6667b049d32748e95895ce4a3cfa255838e0e23c7671f37f89b237c671b3858e3d82ccafe82c47df1c687dd9c5c7621da8576207671302188da3148e913a6cd121228e999c3c7021bb948d9c2c806855670735ea3ed9c0cc5638f66ff1c88e91926c72292666fb145870e14366f713a986d9bcce4e3a566ef38ca61d9bac26e94b523348c80da4f566e70fd846d9b8c73a1b666df3118e3d9b6cece1958ed99b5cea23b6582308b98219b4caa22a786219b3c08288348b729b88b59b2cf3a30f66c73a88ef59b0c49e05866bf1be91059aeca5a095649b394a49a3a466b71f0a325983ceb63588bba2598a56983a07d96cceae96c66b32c186dd9abdb426fe84d2623655337ba5519aac71e8f766a731489cd9a8c96629589c97f5c5da179938d230ca962ee896629588c12b3cbba7f548c72318acd36acbba2598a568c48daa3428d027e8669f76f8eca78e669b41590d59a5cbba8c49fa33059eaa7e847e739887e63c761a32598a56868427718582759a4e27e094668f06c97d19a2c2920c366877de9f3983ccb0283c66831f094493c6cf1a3c5667f312854d2b6def2183829a2b665870fca58599ec89e4c15cdf0239cdd820d04a3f84ad32b3a0822b466770229ef199cca62080666f09482620618a2a278561b10b961999ae48a17393f5999c39a0e5875d998c08a937665f0db92f1310c1ce35f8c41996cd1214760eb2ee8966230c8c28c4a0e9995ce621ffa1561b79e8a1db66532398a2e249664f02f84157f8c2ae1ed9fe1992cc4a3119f61991e03e08066431e3a1cd98fcb9a3b5663b1f9888198dccda13aa41d987c78298765a72e6a5a598cc25a09881b202a805198bca72098662b122850d846e11a270662729c89c5988ca72096648f2598a5a27250e3438a48e9229239987cce62d6661b02f81ed84aca2e84a66170db930d984e03e423660f2c28b8d982c8b22d087c603f8945981cd1227265b335ea5b1980c9fa2cb65ff365a5b197ecb9e3b68b5e26665f729d8e0197ce5f235d8d7a51865f354e8d9651b65ef227949d97ac5e64fd65e77ae8319978c7920d065df39887fe85565db31288cd975c7920cc65d31fda479973c5ce48d62232e7877e88865cb73c9aca1909bbd971d38a3e265c3334897d96fc6aa2cb61ab201a1a91f1c8921f165bb312894196dcf5a3dc65b339888123c865af398881287165ab3988f11969c27e3b55ecb7b28321968c7b21e894a93d8d0ba0288f61967e59e17185de501659f51b85aa50b659b966946e17a93a1966c5b617193f5965cb760d065934e885aa4e3658f1ec87aa51d658b1ea87a250f65871fd85a1924ca32065a491960d086425657f0db92d195ec262280825195de3b250365730db930995bc36e4c4656b75186666e15a6f69b9b6a72f86426a45a0f0889a0d959c41a23e8c7a28965332f6a53190dcbf62248c02225a435958d4aa1ed9475957c2c21b6655b02a81ed895c7ee87155cf048a2554aad612573864259952074aa80de48160fb024a0f9955c8d202383318cdc8d27c9a335954cde63c4654f02283c5952c12611b6547022a4f9950c40a10380c630d48f723d8fb194fc38e0e5850d94eceae1d94cbb3128cba346653732f8d1994ccbee346652f022829d94aceca79365272c08b061b4652323d810a253651f06389e175cc0aa04b5d6b75a8dbe75c63238c89a9668f862a6a1651b172943d945d20a17292c5944cafa2e3650f2f88bfe346650b3548192279650723d8951940c0aa06ca48193fd0be1da64fb3139f2d3d0c78e3d0a4c5848c1b684864f7073825993cc4961d964ef33c87822d664eb0da9259939c60e25264e32f683c5937cc560f164db37b8259935cba62e364d30da9291933cbba23b8fb1932c48a16564c71f6887d930d11a44b9fb992fc7960cc64bb3418c158bee2fa37c64b71f6a0b97afe10a7af64b3072835992bc40232164ab312a1fd929c1ce16864a302c8135287ca1e28988ee2a2649f2ef8eae7b287658a5cb4a8a547131c49fa9926cb022c1a3dd925c7920cf649334f89e5923d0e2176938d922c5ea177938d921d12e79a64830a2829a014647f2018eae91ec792874622f00f8aa288b64778c18b4a820a295817cb06817647365b864663b646f13a84b6726646b0ad827580acb0280a40cf0af80cd919cb760cd646325d8161917d84e1379829916c39a0e486d5915c8522119d49914c85220c8846)) (q (ReplayFast.packedGroup 6 0x18869333868621a4bc08204e4eef34d8eed84ad13e421a129a4aca6e0966927396861a1b469232d19efda47c12aa20691b206a231a45c1ea80c69133389e5999be652034a66da43e8ea827830d8b3e2ce883690b2a88b8da41ca6628562572e6a255a31c2be0c75e9b3938e469af5e732ca9e7204a8f8e7a666bf380a18e37f63b70aaa6bd050c142a31940e8ed8f26a3ec78e22168db052a82d033c8fe033414305094319d0c0629d041438ed8f260508e89a2fc36a4cb4143392a3b63c981422f68bf295dce3e220cb463a541432208142a3e62ef1109c21050d38e05085b6501488322092ba050a3b63c990da503a8be8448b4650aa2ee30fa79d8bbce260e7a2ed895cb362ad60d329b89c9050c142220e3b63c987ef392a351050e3b63c98142a2f940e1fb8881050c142895932d050cf26206a0d20506257895a5758edcf26a368e4a3b4a3b650164b72efa39e9508b872e1a1058ede8da392a3b64e38f2692da90316d940da3fcf26a1a68fb436940da3dcb760cf68f3161a39da3bc07e0a768eb02388d1a36e8daa31940da39c2fe3e3894da38c7d689c48c32e888c1a36d43250da3b63c9a8daa37c78e8fd68db1c6940a1cb92ba0aa938e501a6be40b8c9e0df942a2e9a751a35c3060bd8b2da34ca5e854539f4e782ed2b6c3be2b668cf0db940da2fd4323cd942d8edcf26a2fa3b6a1a68bfa31a8bda32cd52a1b63b71ca940e1cca8c64ae872a503880a8ed68c750c8f2e50d68c309fa86d7ffdffe5066423242a5da90868bf1ca940da2ec09e24680ea8908c998d9c4368d94c9742c8c958d9cc6a246806230ca76642e8cea8d9447b01d8479a2dc0ae0be812da2ccc6a7d468af021a169a2acbfe3118e3e2e99f69a29cb223a168a33a18e5239186219a6e69a326689f2428131a26c11ea2066ab0b0a6a991de47623468972d3a89339487223a5688f4238335a1be86e829688b8218b2da20cb56a20666f239895e99b6887047825127acd5227a51cb0ae91c9a20c7320c7687f3928e85a1ecb56a1dce4a3ce8e859e0cba60a48b4a9e068730348b560c4686f422907e84a686b392a0b988ece4a82f60e388ea0e1a19cd523bf67c70aea7c5a18c4ea5ef685f38d8e3a7d54ed72e68b363b5685b331897da15cbda38f8e85a14cb4e809684f2eaa4457cdc2b67cd605f817831da12cbaa8428335a11cb4e25468432808da5a0fcbaa925683b0e683921b268373ca93f99d0cc269d068333ab880a1d9682f08a816d120cc6e32b85521205f537d483e967dd80e794891a787570b5c2891a67d56eb01896e98a3c81a07a8f222e2a28e2895e9704a9e95a0ae11615da25d835c2be835682718a9d2197ecb9e2cd889e2ab90965d4833241e91261dca5f9588c0b258868230a38335438d0e2503a8224f285e2488682317485d649b681f2069fe9a06c15a07d68170af9e79a04c4160be8c35a03cb2ea02c93202d8905a01cb4623668032cda0d994ae52a795656b9509c3d6a4cf2a51c50eb6a490ea95a67ff19a9b4572fc63e7325b6b6da86321979b496dadb6a1919cbd9fec7ce799492b22789298bbc77a1c0827e8bb837d939ca7693990c19fdc0f604882fa82260671d39ec9356c53e3564eef41f912e8198aea3bb67f30b086d19fbc7167ea67eb2f68e3e3a45fe31ba9fe19f9c7ea21f67e31fa88719b3c3f2864a6ce11b67df0aea1ed9f6c58e37f67d71fe9fe9041c2be0419e95866e19a3c867d33428c159f3deba2b467cb0b49fe5738c5fa402938a8dd52ef1f484a549dcf0e1638da548cd4ee53d8f2a53c5207481923203880d649d520748192ed6d8cd1227140c703284160318b2d6a2c35a2074a3f52d8a3e53444fb0bf833113bdb6213b84fa19a86366a25b637389b626e9864a6d25b6318e866e6d85ce36889a2a18f9a4113ec4ee69c86466ae44ef19c86661909ce1133c02e007812d12fc4ee12f84fa13398618e5cdba8e54ff73f88ff6120c3ea0028481982ca6e22f8faa22c90ce0a2a60a92067c70938359857c316857830d8abc2928ab5a9f6a7865a1909ccd6a7da9e18a9a8d9f0d40e0dd92499efe0724b767bb9eea7be691863a6d967bf19986366a367bb6ea9abe1909ce59edd7ca2469da99ecc8f225367af2d38a899eac03200f81f59e9cdbe3729e599e8c01e9e8675b1f4a7599e8c1569be679f11c84669e6c0b2106659396485b617394059e5c80a82e97862ca84060d9632f309891a03ba32e22967931c385167bc47f30ae87f19e3cdc636f9e2d9e2c09e016820a03a676730990ba22990563f566f79d9a6f58e2c42a8e25ccb9e29b62738864e732678b9e29ba618a9d459e2c62618d9b85598e6d259867870a383318f7ce521c8a3dd9e0dfea0ce8862431677f00b84113a3cb563a3677b9018e3d9ddc4428cf6773029853a0fa676f02c845a04e676b6de84326be5a27689864a6e1676713784d613699159bde766139a6f59d9d8821389b9d9d8ce421a7675f8f58df19d6c78a21c6757) (ReplayFast.packedGroup 6 0x10fa9923f390b2a66963d3f2d5663f2a99658f4fcb559805e10fa9923f28f7aa5495ae561822e03a80a2585963e59384aa0e79586144a17e5918dbe89b6997593839ea658511a67c00a05b561b14f9619a66c43e376891e32669972a5890a246963626ca5d9a64d64e12a9e6230a963da5fca962a8a9670bfa8ed90ec91a90e564f58b962aa59964a9d99642137814239e964da59e9661369585a59d62e58a8a9e2a8963e110938e1c886221919625a55cb6e0cd6953027821a03a56332c38af63a4562f193865e18a962e59296261ce96329d9964256184f61e4878e20b940da44cb6e0cf65132bda51105ccf5a05c6827276a7ff8dda7a73f78f9a068677712c991598dc4aa12e88de60c641f98da41e12d9c796cee77613684ea12d9b399ddd86262084ae631586312e84de618560313684ea580676f197a8259dacb3a8366767311a755935cbda2f78d9d7efca969355ccb2cd9fbd72fcbaa84655075418a4e49e4e573978e5692e5abb6ae993e78289927864a0b2ee8b0a2828b8d6aedaba78e898e6585abb262899665350eb05581ed2bbd0ea9d98aee68a865e6ae5b6b72f9b6a7325cbf72fa7fd9d9d0ea2bb864e1959a41995c90a85a447f32b855211f660b3948e4a20765c31d58b8d6c9db2617085f251b5b2749685c64a3529f4a784da12d9b2590fc3a24fd643b018a7658cbc0628cb64373d1a429909c4da9dd641b375a7a58d6e43e9824cab1408ca95bac0d25ba62ef020a76d8b8e43613c4a0f2e08a0d7fdc0827fd62bb057a5c1334c15e3345e772e89e758a3e41a13c619b90984f185cc5c216b940d7e0e2ba7e061033aba6551f9e1721f960b7260a0b5823cb9682360e3393a3517ddcbda2fc8e4e95d5def3aca101754cbaa2e9854d708c58a8d658d76d384da6355757190864a70048c72e888c55d2dd525d2844e11297555d2dd525d284527085d5310a842e10c97a16c3db0e108842a9da5b0f6c3843a8bb5b0f6be844e6c35c572f08b8e2c49fe5711ccbe55c5a17691982a68f84ea0505a0b2ff8bde38f5857055836160ed83a615863260d59d36fe9aee1909d25669d9d2715854a66959d314f853a68259cf3e58f8166bc1ca0d84f032068d9607aa0e28a38f0286659ab35487ae3be51cf7dd8b2a7d751734a289df2e69d5113cc9de47380462fd803a13c91f666a88061ff919a080841a45991a606590da46d8eae2ef88962a68b8e2e991d647b8c0a2f9836e4548e3e1b98e3266b99d20f4873245c59ab13c91f643691b63928c022fda86a8558f3a36891e63aba47a177918513cc9de4598c022fd8be63b999ce46d91ee1e39c4666a91e636684f299088724708d1a1c68ce246987be77b44f33028c122f98c022fd99aa479a3f23b98d9a71199ce46d89de45991ce011803a1f487ce46682020659a1621a84f166adc4667391b61e38ee627791664738c020118bf600e8f468b887d21f3919a0808dae469841a06599aa0f4a42a45c62e3673a99246d62cb3d1887d711d9ce46d878e4738d3635491e64668f468fd44f3302804e2fd803a469862213c59cf277916647399ce47b87b22239c46475a3068b85c473a88f2e2e68e3290e8fe6454911a711912e8c99199673d16622391a60db8372454914a8c1a44247591c267391ee754c77aa545c4739487f6900a6aa1c9a95659c49df2779c46a599151711c9de452837646d87d6277804600e836207d9c461f590da3008bf6a648d99711c7d65c6914a711918617891e61e3a979711cbf600ea75aa5fa4c9277d1ce3008bf600e89de46d9f9a1f590da1f8a32a45491f6469919a36b841a35487ba71191721ca86ee75449df473a2caa658ee63008bf65c6a036469919a36b8e421e98d522608ee62088c022f991ee3cb8ea227791ba90391e63468f4aa44699791091c18b2d1f680da2c9a64cf4689c698f1f49fa5a62ce4a3cea12da61cb4e25369831e2a24da5fc72a105697b3d1a7e5a5dce4a3ce8ed1a5ccba2901696f3928ed18b2ce4aa5aa2ca7dd696b3928f3a82f64433008be68aea442a0f8d1da59c04600ea0f69f781f5a58c6221db62e30db91517f6dbfa65884c272c5b6329c9b61205c8167f65b871f894a113cc41a13c5a276e1a2e218c8646689643f22388962eaa43d673cb9e47b44f367099ce1a199a912fc4f212f6943a509b2e12d98719ffdccaa58a7fe6da696373286566da695f3d1a125a56c37245269571bf9171a54ce325f6694f07d8359903ca76903618b1c8a18990ecb3a1dea5a56e1e2e290e862e1909b85a52c27a41169470458261a50c4da12b98b5a4fccbe8d1693b1e3875d537d4de34f9455a4dcbe63008d1992ecd0e92e447b308891a11e666f315a7197fdc4629375f673498cb23478bda3129f6636858af2cd939e829539b9378e854b0c2225c1529f61a84ae62b49e3239889e257a6527fd89e1419d0664a780da4e6506703580de4b04baf3d19f3d2bccbae2398a8e22790a22bc9066421a66d877e1de1298bfe)))) (q (q (q (ReplayFast.packedGroup 6 0xaa4ce8a3918e3d7cee4c23f64f1b7ce8f1998ec71a3cfa6393a3c7263948e8daa3ca723448e01aa2c0d245d66c325b81b29b067d3340a7d1aa1ca6a04aa8454e9c5aa4e96a833328c7636b6a7f6d8860e9966a7b28984f122ec8ba8986a771ca88719e5e796a0c6a730dd9289a9bc58213f66db147850e992a535896e2ba9705e6b3a88e420ab87be79a913644e909240c8ece3b6a6da89649eb1f0819627a681b1d3a2ba2e34a0b0308b0a2e38a0aa0662938a48256020a7918a4c38e8a46a6b6c3974aa7ac0821c367f7020a6f99dbd7ca6ea8446773629389e825d4ebc80235fa2914a8d3ae1c086e64a853af4eb86ee4a962eb0728a660965ba76e984d6136991d6e9dba613898890c2c30a9fd5d7f75fa2de137a76d75fc62a18ca2e9733dd7e7339b661979d29a6ae9ea60a62df61984ea6d65d7fa6a9b8a1919d7d6c8e2de6c86a63a98929da99e39a4ed8251a98c62a18c9b3da97d95e19298e5a96c91a8916a03a7eaa01a95c43258bc53a26e962d891c0a231aa245a94cc225916a4f723854a66c68bb018a8b98f5c8968f56a4b2dc8161a91cd7235b82013dacf6a1805c075869c05a90ea4272484e26336a4312d84b26486a3f5bc8595a8eea3a6e2844a5d16a3b10f843a5eb6a373e69011a8cc8922258a1613c6a2fa8b84e213998f9a8bd8f213a9d3da8ad6f237f6a23224889613c8a66a886a271188885a88ea2228568a72bfa8a5a88c40635f8cd22866a1737c8e1e1195ccb2e59cc97ffdffe50963d7224aa1613c505b26e9059627d89e13584e2623589f64884da6ea56f335f84f28f556d35b4843210b96f15b4d6d2114989d9ddea22a8984b69dd6a27a889c8a13898c5a88c4e613a84ba62c6a1f14e9c05a86def20208251a85ca662866a13020a4f96d1db461379cc1a83e1160d86a0b020a20e3a26a0718c98c9a80da6213a9831632d8ca13a9cada7fc4ba65769fb12d84ba61362cf93ea41d7d8e2ce7d8618f12b84da6335b3f62284b66cf5a9f6a7a18e691560713a9605a7dc12a11c55df18c95dda7cd88e12d9b41a7bc4ea6df559356484da57969eb12d9a1da79c0827bc69e312d9859a77c95e8235823091821a60869db64a84de61c62e78b984de1369961a75c6a61d74e5f3648e5e9c269d33929ed9a73cc3657469cb0aa98ad4e4e6623a2505f1d7905e1d9531b3928f154c5d31a4c59391a71c10e0c35b7b112843e6de69c306489e9a6fe02e80269bb0ae8311a6dceae1db53a717785ce4e969ab18a863270067bf9efa9aaa6d836a4d569b79ef8376a6a69b32d3a8757a7cb0e7a79f85a6bc72a3a269ab9ef926a0db9215a69c80a8614c3315f80aa280824ea6848a730c806e22969a305581f5a66c7367b6417305c8f71a65cc2a1119e61a64c2e20396957544889e551674754c8f2e54b4f630168f619c8e7563a165c7512946e3cd9471388c3961d48e218e4cb462cb638b9988331728d94e08a97f96f7dca265184c26f7627713c8da289d8d99142cc4e14288dd8a0c56e0944eab3a98eaa7d5a2818dfd7c65f28eba5ef5f3b3a98eaa7cea28189be722468618f6e2862e6d95f5333894ed6a8cb4638e8e855a0cb063a5564f0088135592c50e8868141591c0a631a853a7d456433159f7d58fdfc20c45637a178e7a8fe563331d890558acb3a19d56274139c3d585cc4e11a53ab09f9aa14c5d3aa1ef9315416c53e41655d724da09d570c21215285fd418c53e4184cf730c8dba329899633d558757a84425a0556710c962d52cc432971962d505c53a3d3541314da38949dca0237a92754f9cde68c64abf3198c221138abd4f5c6b2160a399483cc7a16184192a6ca9e2a6a18d43cc45a574506310a8686416cc6e0f94fcb272a3923fc49cb14ca37d0c6cfca575831a0208b822a78a962a88b6e58f89ca58d958629b964a416a97e11895c21c38aaa59089ce26593e610c864a58596261a98621416cfca575963229bca9e2a5a701272ca963f295d67c8831a24da0faa448b822db89ca1429ea10c6e9123f295d6559831a58a8a6e0b7963e4f584521429586590822e41696361cc860d416c9968cb4bc74188f920604a6f3f295d6a44956658f8452561822e4f584aa14296423078dca29b9636246a746265905a43c90de2f18c9129bcfca5758b822a58aa22dba0fa7c88092272829e29a8a6e570920e09f92894f5d63e3f295d65598b0a2bd9ea258d894e24694129d9a54659293d6570541358d95862e08b6e59089ce13a94114f5d5663f295d60c6962a7a8963624684522a58aaa11e93d650590521ca845605f94b258585aa42e431b561963e5598fca575a9121b8964657082e62bd8b120c68a962c2822e593a0fa7c89ea2254850a29a8a6e5908dca483564f559822e58f8fca57586e259195c20b9844a58da32e2659642198a76659256472a58aa22c48af6022831e0a7563b3158e9158bcc6a9dc55af021a67d3f3cc2a1098c6a3244fcb58b962a3f2a97ea554fcb5598fca58e805e) (ReplayFast.packedGroup 6 0x20793420f49c3ea3ca5422c0a12d11febaeaeca47eb03a7be97aaaca11f9d929aaa5a111fe5ea107abae1229c9214892a627584aab0499ee16385827779c3e32b847e31b8ff63fb904a4e28d5a5868dc6b026c1397aac1249a87329156c13089821ab026acb4de921617c935597aeaca97a94ee17b93c5ab2d28eab29269b03e3f6aec65a396894f61ef9489aecebb26c9a68353b926a1729449962dd92b03a58a30fa58e9a094f5962e58a50ea86a53d6c0f4ce9356963879e30f9341b02ddbe5f2812a2a26bb37cf9f8e221abb2945836a1ca925a16f9235b01c22267b5f5b05f9f59af2d9ee0818252118845e6279dce2f49c3d825ca768256bc7309a3791bcc6f2afc6bc3af0813e5f2abca035abc5b00d40e05a9921af0c13e4ababc25f26bff517945a2279465803d48a512a39a80393c5afee7b67736b6776aab666486bf70718259afcc736752631f8c7950a291951dafbd0e6aeee55699e9da9673d4c252d90e6955abb9067c16e673819dafaca464a06be7512925a0dd92c54b5d2d63699ddeae5ebe634eab95af9d54234f9475af5d532439a556af59da94a9ca8276f92a6ae9d52a4a38a3654e52d754e95563699dde354946d4a9ca8276f80f2ae9525748092d603792a5487d256038921d99ed2fa99e92f1aefe8961c8a8923a293622d1a162aef6be3530abba52d6bdf1acabce70f6bdb9559da91c7d3569ef9216179871e4c867db29da7da0966bd7553889e5466bd3af3aa6670f6bcf10c9dcdaf2d27a0389235af1c0da4f66bc348280de4bc6bbfaca9375aeeeb2a5386bb709f8b3a87d6bb34de933a1729215589c52614b85325894fcb83e9daa01b89963f29dd9aebcd26aa89dd9aa5ce4a9ebaa95ae9d2822a0951e2909dbd9b5cb9e9b56aa3ae99552aa8952daeac36e4c14fcb34984aa8c28c4e724a31a0538fca7775f2b7ca89c97d4df5253068b33728c1ea2c6ba7ae9942e338941d45ecbe245e534b4d2934dae9cce633c9529ae8e64aacb6b9f3a89f09ae6c42e6c76b9734d9461a7bc4daa7b6b93a799ef2022830dae3d63a2375f1712a9f15500d40283f6b8b1eea0fdae1d88219198e5ae0eb823398cea5326b8353e8cf25316b7f52e889e5315f179bda21a9929f15adece427b491467f86b172d7a08d5fdce3273252675fd922203892655fdc0da03593b9535d7365fd864600454475358d3a34d9445535d4d6354944d618deaa618601744e90324414e5b396861a805634b3548a36064a3497eccd527ec658f963ab164e06b7754a85c65176ae30ecaae1589ddde58999edadcd3f216d946597cc18a063a5f1ad4eb524a4608313c81ca8f5a2e1355ccae0288c6e15483ea8208d55adbe16a1476997007a995ac3eb0e49685c216d9235adacdea0956b672659dd90fdc3f6a8f6ad3313a319a65c96e846586387287654adc0da03792b5356cc6e35656b7a8c96b54ebc1ea4eb523313a98613cccf3248c68e73abaad1711c05ea6548a726588a55a0cb2a5a045071419c459cec0be9ce642730aa425283cb7a283682b35a8d5e35d84f2305674b8b4a749908c98290867eb2fca7e9939c41e93965a70c1a8e5819c7928195ce314e9ce184ac396a0a5f0b2cea5a55c3c96e7e8563f084970d4d1cd5284a99a94cfe0764cf4d6329c9f0925ccd621268971395c9fe2cb4dfb35d8a6684b8e5637e470b25787094cfc2ba7b9963d3aac892225aa79361ceaa36153334cc93464cf660713c8a66a8c60a329ca6051c2ca2e82846f31c286f19a4dfc29a46b635538f2e5526b5f15c8dadad6e7aa79f6b5741fa0a1ad4c5e64fe65eb17ca5e97dedf7a7d56b4f35da3ed445ce4e7e19eaa4456b4b394a6ff2d1a6fdad1e09254f6327354a12a8c96b432a5a64a7db6b3f54a8f3654b6b3b528946e0f493f5acdd45e52683d24fa6b3328684f1448dea2448470b1bd870a4ec6b2f7da8d1d278cb3628b89e189fc4f289f6b2b2279da9ac9ca76a116b233cb937dac7e4ba9d746d31cf87461b46b1b3938e4692e6b171eb87b24ce53331eb9331aa1c7a61ec934179ccb22aa19e71ac4c6e61bf93b1ac3c5e617093a103bcc9a89080edac2cb062ca8e85ac1cb4e8f96b031c88e89abfd4aa3cb94a5abed436abdc5ce4ff53471ea879e4d1533320887a650e93319fcce529fc6af30af80f60c76aef0948162044aaeb82183599aace529aa61d3200a1d1ab9e1ea2ad43ff0ff84653cccf325548f2e5556ae32f6a79d248c8e628b8921ab7dd9220a9d49ab6c4a600783c1ab5c0aaa686a0f79f86213c0c81a3c0a25e13caa0dab4c80a1db676f4e381429db6acf1b992d11bcd2d21bc92adab0cbf2ab05f5736584f27d55f7f7dfa105ab2c5f217a9235ab1cb4e3a16ac32ff8da1aafcc7631e8b2e3a086d9aaed37e3cd9379aadd4a23cd94a5aaccd969c24cd73438e011a7c80a0d843df0f7869d25cc9723356aaf33c9e69aaacce279a6aa723c8dadaa8ccea50c6a9f020850daa6ce4aaa5e30e8fa4a1f2878a81)) (q (ReplayFast.packedGroup 6 0xf5c24e04d4347244898e3099ef9067c4aa3494193976834685a418b06281927ad971a80d819e1029c3e0f5a8e2522944a0f493c50f5e03688ea0820f5a5920cca53e84243d7208971a1bc419f0628192067a8e282599ce91587325c6a03688ea8e282599ce20c9d928baabd6afb83d60f69e9216a94090f6ce420aa83da517946251690e611f94650f6c5aa50794264d194190f5deb680da23a825abeea3899ce20c9d92214a456af5841e5c6820636c8332925827a648abca2e981ca9559daaaff871e01b962639082aa724849a77383d670f920e1179dde9ed8d5254243d7309853e7778efa36b913a2fc8c72a158fa62ccaa5a0bb4193062971a06443877f5a5ce4924193067818a06488029f99fea0e186fa9f988027fa86f20e1e7e636c841e77383d649a94c2b0094c249a852212a838617e94d24028a363d99dbe326890a29f43d72008af1064c18aa38819e06283d649a948a51283da80393c667ba0f60f48192af09c3e534a39e7f743db512948a46d91ae530926aa5a94f61ee8e428d294d20f6a0f6839a1350f6d4c252292de0aa948a1ee9d923909dce10791aa46c8db253c8b9e83f962644d913a724909240c87523f6a6d67398e263088cde3828e8a42a86e20f743d7067818aac3a96a0f582ba7a18732847a136a479d4a3e39daa1b9871d0f5ebe617092624a59292277837b4399289067c18a5c6abae12a818a0d2837a0819eb688ea49680d99224b58b722e989d60729f7295599ee9599daa0529c3eaff871e01b83da067437baeb92a60e19b260de438720081ea1229e7e417437ba38a681062c3860de83d686a860206287f6764a666ab787223d087b247d93feabeabce122a47a1458d0e7b79c3d3d0c7f6ab79322173abce4cb9c3e122a9d5062c60206283d63d08fc93edc702ab34f433eea1aa9689d923d0a1aa0db93124b492fa3ed8ba6925930e8ec8b9eaab4fb73d08fb53eee1aa9689d923ee86f13ede7da3ed4fbb7a18fba4fa93f2573a556aca4fbb7a185ceaf39c3e160856a44ca55676a8fba975828e9be4fcb86a938243993424dd89de4df4f43047873232be0f284946030f5818a1808cae4f1a8922c1a3dd32bce521fd8f424b791b646b8caeaf39c3e10086a65fc87626a88e9e5389f0a53c46033d085220818db21be841e1809dce4028f66326890a67346fb52292de4f186faafc4f437a195ce3fdabd92bcc832764447f2cd8af10f5e58a11f83d69828f42a25a892ac0a1262d1a1624124fbb506941e22794293d0cf42915abde1c9a3b93edc36eaee4f434f1abde32bdd4a7b68cae37ec7064b74caf7a1a90eaf84bd799d83310f5c47e962818a36c881e3aba3ce982a98a35a8d762f58cae9cc83d67529eda3a5a79e2d19f26ab39daa1bd871d0f5c3d68ec85aab0443d796296965a6ac125899c92125a25a2e983d69754cafac49d4a1cda98aa3c9c3eacda59235d8d327a195ce975ab72af493da09ea86e4fb4bd7207a98a35da60a86696965a6944a52294d206599ee803904e70f85267248752101849673982021a180ba03080fa7528b2e11a8e7e0eca68511fd3664ce935611fabbe16d932111fd3564ce915e459a58a0628db25a6881e32b93423ab85aa589932e72484961268dfa25f9fbe4dda7324a686f6752827e6af83d7991abc90dec386062820636c882221f8f428fd87ce0de8bae90dabd24fe93b24fa93fe4ab8b9e3a89f0a79a93f233c8ba6925938d0dec79a458915a4d9933a0de93824df93425898fb63ee8b9e83f9c9240391361d49092739a6d63f68e0a33c8cee3378bd61818c620f5841e1039c3d062c47e9ef9ffa11fa7be0628732847a12679c9e868cd9daa9158ff51c7d49a97b9495062c18a11f871e9efa1aa3f292624a5926a7a1ab52277a4493f2e1aa9689d923f283724f14fcbaf39c3e160ac051c7c47e9ef818a86a936648593564e085e64c8937e2e78fca5f693421c787f6ab74fcb389a11d11fe3f6062c47e9efa58a0629ffa207418b11f928606299ee3f281f94a1d2164ce85c24d5447f11f87ce1c6887511fd6965a6888690d872eaf091922d3abce95a418b11f819606292863f2cd76a62447f36c925a97ca9890e1d69aaeb84aa11f82066488fca148848a893a62a7248c4e05383863fc9f0205b8056019805a01b9abe5f29daa806a4aa24e9d52ad04fcb11f8fcaaeca59a1c8a89691599cd3f2c47eaecac0e962881eb028eaeaecaaca9668206aeb833e975ac122e996267248fca8416acbadd94c13f2d9223f2aaca1479dbe94ca14b280a149b04d44a0dba4561cc92c5b02ebb2b02a599b03d37a4ce85c64d56c0b67b833e09682522dc8ba604980fa8278a7a9599daa70f853aaff659b96693c653b85be5126bb3aeb9922081a4be21f833e1f687ce2e992d690aaa6670fab36ab28fca76f9baa1478a62108a5da4fcab2baca93d9ab2c98e2649daa92a9dd9412ddaa99e836e3fdd4c23fbd4e222794b5356c36e4b14caf4c8933a5a5969a) (ReplayFast.packedGroup 6 0x62c6523ad894e1590ce4a8418e8a82c8c8659063fb2d587358cfcc66111626b31a8c2a323a26a8cf63c3102840e00ba3c18efe6f21065c475458f2e546444730a84468ef9c455c1d76615597058fceaea9ef639339486b23a5569f512969e51c638b154974d870ca968e44f1f2e18bbe8fe8f1e2c0a54185bcfee227ab61839c8fa29f4d8715e8d85803cd8285ba3f24795fdfacf94c10eace360ea5fcb125a085739c24683956d35b4842210c9b995b4dafe1109c2d403c38e403535baae935923dcbf231ca855087c21e23d818aa5b90da966a42a5b49ef9720dc821499c29458c7329ef421f23d821e062916280399b23cca5ce935a24166ce42a3cc56d33738dd677048f787388f53bedf763a24b23937a9b123dcb2223d818a4588e023be8a765b480820cca6623a282fe9d156d3087818a458a00e23d8b223be825235d8e4a35e8bbe055833288e833e99882022db9a9a3a24efb8bea38aa6c4b2390d821e062916280388f63808d6a35d8d7a36c8b220818a767c98efa5b490f2118aa0a439885e12a8ff67f756d3087818a458a00e23d8d7a35d8e022c882523beccca0938ef92c8c21e062916223d838e35da7323928d7a991a2faa6c9eda3159ff6a0a8e3683ea2620d6a7bd23dc21e062a00e332916236c88f6380a43673999b2242a1c22978b4e7319fca36b857e18396d23158e862c8894ea60a9e55b4c60e0f1809a02084aa4b09fde48d96d27a486f25ef5fcb2d3a9d6024a521739ccca21f8a6698aa24166ce436380a00e36c8a7e8b588861c6872e731813e4b09ce648d48f7062a00e458821e380a7a697d97f223d860e297a3722d38cca7f2a52236b857aa9e883649a99b24f165232d3a7b2020a9d57f2ccca15f8c329ec8dad23de8da5fc8b4e2978cca0e388f67f28c5a0249d527e19f2e3a18f8e9785fcba368cca0e39fca36b857aa9e883649a92c2118aa0a7b683b27e15fcb2d3a7b2118a6f123dccca15fa9a27f28dae0b3a5222f08c7223da0f9a9edd8276289966415fdfa9e9d99739de927399fde5d38bd25ee5fcb15f9fc99e9c18a0878e029e98a665fc8d320cc833e09e8ba6217aaaf52d94e2a1b94d1a9ed9d62f49c259e9ce0229fa2d6217926a088a7a5a96d90a08499d5a93e7329ef619f49a94e252d8a4a8676a1f7fd8e85a22cbc2a2269d79379feda43c142217926a16b9449a36d1f647b8f2e46d686321792699f9e0860d967db0d8a7bd9edcc7236b67a708c98199d1c13a9a6c03243b668305583560804efb13c8bbe0e384060558efa0cc833e88e83b211b8b6e0809fb66a6664782f81f998ac57a97c59b398a821266c662b644843262559b36778432668452f14b99b214999a197ccbda36b452f14baa1d091c24608b990d973c57a21f520f48397b608997058f2c46631ea79d8dcccca31eab5d8d8c0828f2617b8d890b9834c2d61b557f39d194c1060d00605ecf5a001c17a001818151fe0d27374ebb3948735087c18a5fc8eba973808237ca00e087a5f285ea2422218bda3168c560cc91c61c6872e99da03e8d3813a1058e862c88e4a250824e4d1848a51ed47e51e617b020a3723cc9ff685e8e4a0bfa54e6a88e86986e03e8d365f3973808237ca5f22219ff61cb860e04b91c680f833197cc0828dc8f3285e8e4a0bfa54e6a8a5ef80f812d973c46237c8886118a37395d8f313aec18a5fca37237c821e8908c564fd8eba554637390aa37195de1063928ea695d659701680e9962d91a14f98958dcc18a37ca37195dce963a28b469c0656b204a3f9959cafe2c0a197321a1958f7cf328eeceae841528705592858dccf328cde8f684153474d19c3614e99e5890e54e0cc617b3cca59684160e75b8823a003600f145a7760505fdfa1896e17f5c22e5f05f7308b9915772ce8a8418e4a3a9a575724c13604f8b56a054ebb3ae9c921149dc93aedc923ae9f4f1149dc17bec85e53b5edf4e294617a4c45210b9c2d79fcafe3a153df03693dd79cc23e120d7665f0974e14985fa40290024e29f1a1205ddf586853e7d35ce75c184526775c935ef8eba5f1444b72497ba1129d39724c45211397914b0c23e4b05abfa93853214b99e5673dc8614c9dc55fcd162062569b15a887d591d6465cb84526e65647110843e5ee56270929db1526c45e221546314fa3714d1c53e15299a14b5c892a9e52a724288d52f1c91a2f1528715ba619483c24608699d9458e6f61478141456c85e0f2421f3738dc277441a308685fd027c09e08781a1062e1ce06251330848bd1412c432591500f31596f13f2c4aa7bc43d702a83d53eec2fe6ca4173016814a05ca7893e9e69a9d04f43161a2753becc7a3328a024138c3e36b4cdf30a8c6a3f390d2435817e3f083ea0009e612f1c062309a952890a3791b0c6c22cb4af3a36a5b6a5448a712a9ea11c7cc4e32f850234a434705283451bec06e08e898e85e81810d1c2160d146f301b84ea2658bc6229460302283310f7c4aa93e43db0529566029a7a5))) (q (q (ReplayFast.packedGroup 6 0x34a898270d9b4a8499ea223792c286e920a09f9a4e6ab971690e9aa502bc21e0d08de66068db25b49dde119846a1cc9e925a7852e0e59fa212a8d0e344ab1a6689f1e096a0e602b5f1f5fc969e08783423798cb236b8c1679ca52256ba1b62279c462d39f1d86dc53a70960e72da833d02bc21e31d8396379981aac6a0e62e9a1c297880ae125a481839c8f62d3a6120cc5fa30878342379825a7a4a90d7cfe522711a16e908990a7099d9aa9683d97a4c342592857a0878de6777825a11987329f64d575b48d568bf5e732d18e363a1581b2248896acc53474d19819777d6d26d25ce311197bb007a73d0d0e3360d0448332f83967eda12d111e1aa7b543430878482111834232a44471119a925b48342a0d5347089990d355d7ba6e944473cc834337f848208784461408c4e32f8d2a26d850231388de0d0455308cabcd111c21e12084463428d120508dfe29c8a6a29589a626d959a2e1855211a846613c8cbe0e59f861cc8cde7b5a5c2168a35e7e8a1ee2c98c85337c02e86d455308784463448dfe29584f229a8a725b48d0a1208cbe0e59b4a48d9f869cd813e15444471208dfe111846a1199ce2337824e4d1872a122969d337dce212a84461198dfe36c872a1cc8cde217823249a4cdf9628cde5a7890a9ef885e29f81ea3555ce3111846611a96d237f8db2087848232f814234a8c4a3119ce229d824e8bf9ba65ee872a5fc9c46471a16e1369b91738c21e1208cbe34a8c46111846aac0a9ae8478cbe34a8c463128be62f8839673881567b585760cc833e7999fcd738c332471807e881a3f15eed896a949819111d6d237f8db26d29e725ee8bae2998a76111888692f9ab701fa69a3ee44475b492ae12084aa6d28446094815621f85764e8a2368f482020b8803243b9ab55eec21e79c8d0e12084aa5b49b4a2088dfe36c8cbe0e592365ee88861cba41604fab1a2d39ce23a18c1638dabad337d6d2625986e644a58a33757bb5b49e92111822e7779895111d72e5d384465ee5e735b49b4a087848232f8d2a3128c46aec872e21f8332471a2064bb5ce33218932839562f58b9819701c0461339f869cd55eb27da2b9565c23a08499d9355d91a6258d5673898194b5c25a0cc80aa6ca4d57625842261b4b8757a84da56542472e1823a09197b5154c55221f4b8709196e1154ccbe4bb81564b0448359284824b5aa2672344834b58822087964a313855279c8ee62ef8b868418b76acb84aa70d9fd6701848208b8d5579cc5524b59c367c3a835154c21e59292d636c8822154820679c84aa70145534b59f0e70d92367cf85524e85e737c3a2d94b5c21e5928c4e79c92d63cca3aa39296421189dc9590c082ad052d75929e72020821e313838e8fa8e4a4b5a606959964211893994b5e1062e28e4a2e180822c884629cc9642a74a0c24b563eb5929e72087a596af480aaa3680820e3a38a118a3eaac69eda849a0c18fac46298a638b0208c4e0e383c28d3ab1a4e65e73087964a79c8c4e3cc8e4a890e1ce8fa5e738e284aa79c82068905e738e284aa70d8db22179e7249a659714b859a5a7638b087abca59262437f5885e7015fd73708dd67715c0770d9c06acd5c379659c357a4dfd6646455764698b21559819723d64a647821d70dde925d35c071818482402938a7019c367239dc614990b9647cc4e890583f60f990a2aa991d701d57a7014553154822e8e24d57646989662c8d565b86bdf8b6821daf6cd06af5dfb6a3d8f11af4c24e37f6b37acd9895af3c23e5b86bcb31388de0cc5ab7693853e6ad6bc352d8a2e53461977eda1956a4c72a119547b51e9a9251d6bbf009804a0a75e7f79f8c85aeecf2e4a45f3f16587d67cf9191aeccc463a26baf0cca5ef01fa5edaddd2964a38f2a4a463ab02aa3aa14ba5c5adccf364a44eeb31e85723ba6b631f38e1dad7c7ce1066b5330f904d731dcc63ba677f31ea77e86b6b438d3939933fdffa838841933ece0230c8df12f2ccfa2f28cfd26ec53e26e9619acfd2ee21f6b3796289ba5b8961a6466b2b2428a89ac4c0ae79e6afb020a4dd965c43210b97b97f0e46a7f061db028a5957bcc09a7bc8bde8766adf2d18b4e7c8475b2dd8759832cb76832544351083d25204b232ef80822c89c91a0de8364fd69d7a7591ddaa9eade4fd511f2d3a846447aaa5a0de8364ff6ab7aad9489ab7d3c63cd93f9ab3cbaa9235cc730f9cc5ab2ce962d3813daaedfce0cf5f574c38f2a4c44c0b30288967d592d5a9ee40a38f50f7a2290f5a75d1ae3cd91e9541c65e76e4a532949505a6cc0bea685c4771194b53e9c91a3e9638b5d9a38a5f056430e39641487cbc29ef51ff2c3a721419d06648791fda60ddc615599dd5c1d7065f06857a159d9a24797b1a15c91224597b9668d81a66899de89a9989111e26a31a84465b867b30bfa3516d2d3fa4f18f2e4ff5a2b69c9b4a18b9a2969cc62a1969a719e9c26a0bd829d9d1c40e1028bda00683c198ace8a8848331154d91a6258552) (ReplayFast.packedGroup 6 0x3d04343adf94e5060c45e09440af06080ae0d0859235d8d7a345852e592aad60878342164852e5b4818202b8de62848dde1d5a796931aa4d1d5c342087859214b96d25928de62848396345818202ba28e35a8d7a36c8cb212a8d0e344a4ba1d59fb64969eea79c99a256b9f0e456a1b514bcd16060859202b821e0d08de68a38cb20e38c4ea0a9fb62a78b22087834216480ae060838e379a28e313852e345846232c9fb64d1452f08783421648de6284852e02b4d17164821e0d08de60919c36345846a377c18248d4d1708783421648de602b8d7a0e38cb28a38c4e7ed818235da6463454d9343b8331345c0ae0d085920878de6091852f0608d7a345925a738852d345c50214b9259060cd9202b83421648d7635e8d1602a81823779649060cd92060a9ea087515b0d19895060c0ae0d0859235d8d7a345818211a964a03e8ddf055a23a080418370182060878d92049811293e8342087859214084aa21780ae379841e35d8db23779c82af08181377c342164885e02b8d7a5124d93164821e0d08d573798261345c5920878342269cde609647576769dae2f49c29164dc061648756aa9481b4a3ab7249a459302b8e4a0d0821e16489a62068dde345928e0919346118964a0559e91345dc062698dde02b8e4a345846a11980d2049811e1b8872282faab64d6885e873833243982ae53194ba53992e209e98ad345c9a6701821e0d080ae164881a32c8c4e3478d1a0eb8d1636892d63be4d17392a9d6363a00e259a09279c9cbd206cd9620649a716480ae087834232c8a022068da294c89b60cf481b364858e15f9a9259245931648a122068dde4a3481b096859302b821e0d08cb24568592347a09a3139616aec9aae59287322a18cde3659ed5164d15a08780ae701aa9626989b6392841e0d084aa3458592971852e7ba85022069f1e2a18b4e47f98b23558dd64a382126685f1fa758d8e803481b2a78ea662c8f15164d15a02b9c0639283423618592206a1269ef515b02b821e0d08cb24568d263478a5a2f6a96e368515ba0f825204984aa0819c0610780ae087834232c8d1a29e8c1a3138d969719eea7c79afe625806a37591597c7deea7c3cdd614e99a17badc2e14e99dd361cd9613c83963615e9382fa559777d51254a8a2e54e5d97020826162ccbbe970418362c81821815d873ee8331739cc4e3465c0743680ad6abce4aab15a9332c838e313a2756a2c3960d89fca6a253471198e968d480822d3a0c102bc0ae90a934558be5a24d5559776b97b62469d9502bc0ae565a835377cdde58b47571d5821d58bcdd676b55970879596313962d565c0ae5b4a8354eac13e75c8b4e02189414d1c0ae3cc475764796d102bc0ae90d87554b5c4620984d5762585366414a1356593451d5c21e3558d1202b834237993aa6a48bae0989aae9e8826221f858e8e180aa283821e88d87560808a120989fbe4b595ae86f5a93087834235593aa34380ae379a7a258b92360919a926abe7f65925a9302a857e07be8e207b562f5b49c364fac0820f153ab0878d563438342379981a4ea85020f1801e00880828a49c364b092354eac21e35584aa02b88220d08de636c96d214399a24ea93ea97386064e8900a14e9eea6bfa42670b53ab5b499a20849345355c21e4eaaa1235553eb625962e6444d5702b9a92087834237981428868406096834208796d2050a21a10183964ea80ae36c8cb248d8d563429c06acf4d575b4814234a93ea311816a35553ab02b9f0e4ea571772184b664453ab087834232c93aa3138d2a3799ce670da62e48d53ab087834270d8142379846a8868246101825648d40af087834202b93aa5c58d0e344a8da5a797f26ab80aa761838e140a38aac684627b68e968ce9c462d1a16e709852671f5d8702b821e0d093aa5c59aae02a8d125fc8a0ea368d0e12a8de636c8cb25b49b4a143a53e055ab1a7618112049a27a1e1a8ae7118aa2777a16e2d19e72a22aa463055ddf6429c266e4a26a7665d8702a97f25a7a8da087a9a28c48c1679c95aea1885c2ac1a19d6abcde670d9b4a11a9ce6098a8615c5c0ae087834210197160d093aa0878de6098a90d62cd89614998b14eac0ae0878342163857e35f84f24ea8d0e6ab80aa761838e8e296f2ac6846279c8e8a99b875d761c0ae0d0857e5925aaf08793aa34497f2343834235f84f202b858e3798d3270d9b4a11a83ae11ba2d21cc96f2ac69e72153a5222529aae20d92de09faaad4eac34202b857e08793aa5c5ea1259253ab0d08d7e13c80ae163821e3798cb270d97160e38c4e5bc9f8679c9b4a948a1262379ce6098926a48288364ea5aaf76199062639d81693d7b2766891e765571770d846a6d240af08783423798cb260680ae0e38c4e5c58502344852e5fc9f865a796f279ca0fa6938b4e7b6aa1e2525a4f7119f3e85b99d55c5c21e02b834232c97165a7852e129801e93e571708780aea84834208780ae0e38cb2379981a3139f865bc9e729488522)) (q (ReplayFast.packedGroup 6 0x38290a9064c21e02b81821af819211780be11186c22d18b4e2c08cfe1168886107964aa4f8d1256b8552423928682f859274c9b921969aa5154c18202b821e592a93e12a8db20e482060938dfe217ab522c8a8da22041931af844602ba42a15484561c8819215545933d097f1155c0ae060904e37f80be1068c7e3208bf62f68db20e4821e592a98aa6ca93e8d58a5629784aa5fc85568068331155dc465928156155a16e2a58b4643da482025419308780ae06084461af855211587224138dfe02f841a2fb8bda90a8db229c8a7634a84aaa6297f20649c4616485551b0e8928ef45531b0a42a154a8611d5e85656546c308780ae06086be11c87e6aeca42a36c844610780be0e482061b08dfe9818a7229da33a2178dde1d587de34a8b462fba89210647e7140a93d1f7ebb21d58d2a2fb8a5a3fb97f11d5ebb277288811b0c0ae06086c208746bf11180ae08786be11788863cc87de8ee46bf11180ae06080be08786be1ca87221068bda31fa2423cc46bf1af888615488191afc6be3be821e02b81820e486c27f591e629646c385f82611afc8863cc444706080ae15b86c202b818215b8a1202b818216084461af85529149269111c0ae11181811afc0ae060856e1af86c311696491afc0ae06085821629786111820615b841e1af9fd611c8f3237f8a7229d97f27c9a45237790e63fb46bf02b818215b8a11111c58221f41831f980ae11187561b095d231f8c8231e80b24ed81827fe964204f8b4e5928c3e8e48e966d2969e56c95861af47e702b84461d586c206095d231f80b24ed871a33faac91b0c44602b845a592821e02b81821d584461b087e63aa887602c845e33fabb20e48cbe5399f868318cde3a59ed62d1a12e344a5225a79c465fc889e675854a7684877117887602c845e3beab5d1f9c21e1b08de602b84461d5845a117a3ca82c964a30fa3723818a191b0c21e02b875611187de1b0a3dd1f7c45e1168cb231ea3ca30f8d9d1b0c44652680ad14bcbda3d54447111821e060875614b92c248d925a6af91fe591444702b875614ba39e060821e1118de67fe920e1f786c2205a7bd1f7c71a1129235111c75614b80ae31e841200ea39e0878cb20e48da23678d1611187e51b0c21e379981a02b8c7a32c8756060911ea439c4602b83920878d12ac6a4ba5fc9e7285ba5da69346bf1af86c11d5c18202b821e1d592d602c92e23aa935a52ea38a1f79b4a57b934602c9ffa2d584162f6a6f27fba756456534702b81821d592d602c934557bd68611095ed539ebb27e19ed952ec0ae06087564b5935a1f78f314d6d2e202c9786392856a59096494d1c12e01f83314b8c0b215ca3ae7fea36259247df02b92d602c87561f7841631f96424b852d71d5818208792c248d991e591475708780ae0e4818214b87563aa845e526abb2116964a32f856a7e1a1269f6475711687553d0e16e711452f4b0a42a14b4d1706092c2206452f060a8610d9c3669ef44471c6abb1060d2d614b818202b821e1118dfe29c8d163d093465928c3e8f05347313a74634a8cb696a44474b5852e3aa818202b83920878d1696b8f421118f1a15a964a0f0801a020841686e8f572fb8d29111cbda3138416592802e1114f434b5852e02b821e3438eaa0e4abda345cf424b5852e06080ae0878d163d58dfe29d9b4a8b693453d5cd163d092d614b818202b9b4a37f8a763d5934759180b27614f5708780ae060852e3aa92d60e4ab1a09480b25904d174b5852e060821e3d58dfe29cabde5928cbe3454f573d092d614b8eaa06080ae0e4821e3449b4a5fcab1a7b69c468d4844a3a5a2eea2b8b4685b8f554b8d69a59252d714ba3ba3d08f31456c0b22d5a8113d0cf42221818245680ad47fccbe1408c4eab6515b1c6aa653d0c0ae5a68f413d5dd9a1109b913d0c1827234857647964914bc18202b821e31e852e37982565748572a7a964914bc0ae06089a60878cb25928c4e2158f423d5852e3cc4f5731e8da2574a6b93d0c9a6ab49649269cc7a15c9cc5215c0ae060821e32c887e31ea8f21618f55164d0e685b45577689b92766a33e5ec4183155818202b45571558142269859202b821e215845a8868dfe32f8a72345ebb234a4857087859226985560508db21078206095a1ba29d84727c98c4e7b89abe5c58dde34588563da8c263268c8e2468c665f04ddf3779909155c9a6164a3d636c841e08180ae0e4821e12a8d0e3418d12155845a049a8ae221885e2c8abd6220cd125fcab1a2208fed2c8d90a6e48b227664557164821e2698d1212a8db2107820611c85021558856345dd4263c957a71c455736c841e081964a0958a767c9860640290023d98f767c685565c18d163778c26246a37a9e299e5377dda255e9c7d345e98272149a716489a60874b2301aa249164c0ae060859266c821eaec9dc9296ebb27df459366c80ae08781821644a1311596491d5c572592459331e8cb2aeca31a14b8da2296896682c8a1914bcc7a0e48d96) (ReplayFast.packedGroup 6 0x441945e51b947a2c8510744187961e2a3da83f913644e8c9e40c9dca172930a4fd952a8ab935a55197f65445dcb3909fe1766d216add928e2c89281740c78a9d69cc6555929617294756a4c7966a45ce31f588716a4c7d66a45a4f1e5878a463535ba479a4e04aa0fa898421b4d6821a08b9825731c78a1e5a44d72fc7961e2a7e1723d69a9e75c87aa48e95720c10a94158637aa80521d8861e6185c7f040a8c570ace328955abf0ea8e3aac75a931e288715d7e51a52853df1e2a7594e5ce8a5d2aafa6c348eb2d388e9441d1061ee87be4ce5107958938140ee50e9b750374e58e8940bc72e408d3de4c34fbb02b9dcd3e1cec2601443f0238eed108c42210fab99103c40e9508bda393a721108d746108975d21fdc0e2cb47dfaa7a6f91e2dc2a1c690221c687de9258ba62e48b7292f878a873872a436872e21f879a3e192ae4c893a24fe93b24fc93fe0a98bb62a38b3a0df8ea2390908a44b90a27409a923bf88e24fd93ee34ca9053e1cf8640e92993e1e03e881827a1b88bb63e182a63ee9472529952e556954a390a3b62a38b3a40b903632783a642ba0a62ac90fe238951622680d2a614fbba998fba51d943e5199c7e422909e44b883e83f90fe51e80d2038a4e65164fbb0a9aa6609e86e23ee949e52a8b3a0df908a427912e20f9d020bb94a203480e293994953eec27a1b891063a89b42390a3b602b8ebe3ca902e40c8c9e44e8efe6a48d3246495365518a66a348fba09851932ce8ab5441d54e0df909e20f90fe03480e2098825299c95193e1d2d24c392fa4c193124b182ae4418e323a89b4240b90327d58c9e44e930a87d8aba6a48b32875889a8f9930121fc72e1e29fce21f826e7998f4643b8be20229abd1f7c72a1b8a4462e99c821f687ce1cb8f86464903a934a1fa882a4ea0a987de4415c839118ba61ca878a1b89fce18290da1c6872e3e19192720903b4ce93824df93424dda3b640e837d720c2a6934a1fa8828e421ef869a1f7d02e327836a1f75c7f0df94653e1d2ae48285ba4b1440b103840a2fc8f854f7e4d24df523f4f7923d71ce5e29be808a14350231f4878a122a2a6a4ea47a3ac9e664085c2b70aa8e170dd9623b2996d70ac7d61e28f4670aa8f67b05c2ba13872a1e28be20cca54e6af5c070ab87be7e29fb9451e3b61ee914683f5b430aba0167ee461704580fe0b5805218586dd2c8cce22c85b3f1889b696afc50e147849a3464c0b13c81ce3025aa732c8d99593c0325934c0b2f98c094e5e662abe830d367d69a10445ef17b85ca4e54d4b2fd8c02367aa31005cd4a00550a78f8a86d350ca7a09848eb393a04d0aceb5aa4c401735080160ac88ea4295a9339087baa1951cf877905d3bbdf26adb48574738856a0c4cff28c8eed24acb9624a442736c8cfd082c42689a417308281710f6c2120f65a7312aa6695c1cb0e5c1523313a9231693c732a7d52eb28b92e9675e31e7774a530818a51673c64e69c4bc71148bc566cc0ba9a049733ad897133dc4ea33d59a315ca77d647ce4679c58b3116a3615c3c7269fc43ab39183a9445cb0e4454e233328e21010c0425c3576b393aabd58dc81258d571710da2455c1caf69c856d32c69e9d48ce63648c56c79d9a8a95a6ce4e9fa4a0b2c58a095a1c41ea9a4f6310d8f61592e2166cf564707a84f284556433ada17502bcf2602b55af29d95ae98c563f0db936558aca6693d54031ee940157be18ea7c55d331e8dfd56cd8ce13d9b4156bca76a5155a70dc928d565cb56431558716c85d64e554df2d18e8552ecbaa2b3a069526c3764c354934c383764a454838a594e14f8cb3a7d152eb2278b964ba53d78588e894dae062a8352e32e792e14d6d63e5bf53475f996fe26598093b7cede804837d4bac8e644452e32278b3638ca1ea2ab44832e6848147fd1fe0d64bef2fba22d1f2ce321f28ed94b5cce633c93694b0c0b204e520f123a46147fc3360b1a8ed43de2ce4a7508f423803aa23508fa238cde006803602aaae93fbc07e87c4edb2e7a0a682397522d791263b64f571bb94813d0d2ea3c7c6ee5244eab8219fe5382cb9a38c9629377c23e08882325b14d1715a856e0d84cff51194dd320c15615b967531fd6025694b232e79e69296c23208f96dd284d35e1ef948d283ca96ae8488308c96dd21dd1ce202a8e6215c4060d847df0df92891f2c27a97e46c3201a9b51afceae20291ce7158a0e0d845570b0a2f5154cb9e5f644832e79525112cb9aab94227089823a5b143eb3a887c28c9421f4ad93e1064c91a781418b02b8189060cf4e0fa40af02b81820878192708844a1b084fe8e687ca2f68bf6155a9ea1208dfe093964aa6c9ffa297813d120dc223cc8d1e120850d112c0ae060819270886be11296466d2a98aaa9444b02b81820649c221b0a39a1128f1e1aca575112c21e02b81821f981921b086be708969e6d2844a9ce85525da46c302b8182064821e15b88551afc0ae0608192155c8864f5887d154c4526734447))))) (q (q (ReplayFast.packedGroup 6 0x7bc1ee3ec915107bd14a07b837646d48bf1f5a2a507bc1fe00a8be607b878e7cb8ed11a6c1fe050802a2f99f2e6ce44bf7cb84bd07bc1fe13c8c0222480462f9803a34a8d1e86888be3d181ee1a64fb32f98fb207f802a7cb888e8c1872e2d59c8607f8c022f98f46347878e3b44fb33ec9166a5691b53ecc88e8c184f22eea40247291f646991d646d89de47b4ed39bd81412ebe776145c51605048bf13c8a5635faa3121dc84e02b48574698e4247d469b13ca2e22959819146c51a12f814119dcba63fa9efd16fe25e5918361050c6764cb85be8ec940e05090da50d414316f92ba1a6940a1bb86764cba3b250381421e3a64250c941e2e79e6aaa88f468fda4365019b424e3469b16f867622f932d19dd71a16f92ba502869a80b942a19d943650c89de673940d19dd43221d85be4ae869a80b942a09f8b3a50286ee2e68e3219d880a1dc885521dcfb2492869a80b942a50285be4ae8142182a03650c94060df908a44bab8a21d94351a6c5be4ae940a1bb82aa3ec924a7ad91824618142802879a2eb9ee60148ed250d9432390a0fe44d913a32790320df869a50a860a0a2a0753b4df5e2ebd1863ec924a460a00a2eb880a16f92ba50d99ce2009cbd2ebcfb2492a2ea5099182461a00a0d5825a9888a76507941a202879a050943650c8ea28c9880250145bf3ec924a460918616fa84a7afa10a83d82ba856941e5068186072942a509a87227845bf16f9a925028bae4cb878e856940e50c942a1e886e62778e3250d8e4a50ba9763b48806aa88d2677c8e7a753542f2eb9432856942a6a4940a1e3940e2779436501942e4e3a732967542f2eb878ea4045bf16f9a925028fb24929182856942a990940e50c89de50d942e501a59e9cc85b64e3542f81282822eaa82241bcd4a09445bf3ec924a460918604880f6047a15a4e3906e2eaa04a5f4a99629c942e16fa6c2501506f3ec924a048941a856942a2cd811e0349a925028bae507889e1e3940e50c89de38c94367328eae425906e99497f65df5a932eb8fb2492918246182c245d9046394872685680d2048810e03d827a0a0942a50697d22cd9a92507889e829909641ba652509a1221b4a4616a4d1824618fb249282c28569176048904603d97d22d58726394a7122eb896e433824e1b481612ebc3320a4942a0a0828e09e8fb249291824618b562eb82c245d8e5203481220cf941a2da8b6e2ea8b362cb941e238889e829909641b892628a9ffe84882592ebd32e0cc829250a828e3ec924a5029a920bf81220cf811e5068b922ea938e50c941e91d86ea2279d321de8bae5035a934cb940a0cc829250a82820cfa1ce50c8b9238c8bae50387a21de89de73194366a4a18642f9d8d2ebd43287381422eb90daaa89e6a50d5cc705086e61de9d4a1cca6769db5a936a4943643688063ce9cbf967940d6a4d43205089de79a940e3d1aaa1693e17a3244fb369392ba3ec9a925029cc61f487da501943650c8e427e6932e8ab942a1e381422e69fba79a913a40c9fe24e3a43672f5cc77e6932e8ab942a1e3814250c8b9a436872e50d887a79a8f4672fe1ceaa85a9369392ba9fb8fb35038fb269392ba9f7a1725015a4f081a7c21e39a4e50d87da0da88564cb5a4fa2f99cf1e381421f887d6894a75250c905e2e98baa3a8985650a9106473a97aaa857f7ad394255dfe48a50b4fb30dc932d22fd2baa3387ce1c69fa51f1c8be1f18fb1370cdc23d7493b24b893a2cb56530e5a1c94f7e78e7948dda78f52437938dba7944f5f7898dc63749e45370cdbe3769e3134ecdc23739e452d8d652584478b2d287892c8c1560c847df7a8a6251e5dea27d846cb1d199a21b2421f08792411e2c296979435310486d907fda4e1e5878a7388b2292f827a1e288863cf8f26a63a4969909faa1f78ba607f937e54b95524c3955a51c94a65529ed244d913a44f8c9e40c9086829a3b69249516ad193f907fe4962e98b921f7878a7eaa642a6388721e688863cf8f263d781fe34e913632783520df949e4ddaaaa55143530df952507fcb229258ba61e29faa9909532555938252a954e33882a60df9106422909e2d881fe20f835290c90fd3d7d2fa4a693124c2aaaa4b447df2c8a4962e98b72990878aa63a53e2218f3e92fa7862d58f5e0a0aaf21f797d24f7a7a206d935a29e575f38d9ded5bbc022013826e8344d4b073a27d1f7e53e3528262014811e12587dd4f7e2e24f7805134ecea283f8ef65288d3a50f49ff094826227f8201083c20e5bb4a53294927aafa928d544da6e67386521899a2151ed77e18d9729294ca525448a4a54a53df12581612c8cb221e29fa9463c7ba8d2510738c827e9da4b232c893de49887961e2918e5d74b231e2a75a2c887961e2918e554929217294712c8da921e5878a463878a9d69cc6a0f947a7668b220da910551ecb220b79cc68824b231e5878a2c8918e72f9f9a94593092c8c7961e2918e1e2a75a7409cc6a0f9d9a2c891074ce85ca4de4b23) (ReplayFast.packedGroup 4 0x6914c0389b914e7c2a9224744bf75449a29243cbe6013889646b85ce24345531de85512f9c3960e3a53e8868141243c38e0e4846645b48971e381fe05083960e3a219224ce42463488f2f6a2c5215e47e050469b00a87320478b568439c7e9a3825113cc02a0e5a1b107be2da2eb404f1e4814100ee5d6050402b00e802a46d4047392a15500ac02a1e48142177869900ac02a07b8856910a93500ac1ee00aa44221591e64708ce247b402b00a803a12f91b500ac0460cc851e00a804e2f9a54e1cc90ed12fc8462149d3d011c03a07ba44221584f200a8896300804e304889201184be1298c0a3528a2645f8f4a3cc857a7769a1288c9df6209834e45544bf050802a2f984bd1a6c856479403b21581ee9108c022f981fe34884f200a88960138c12011803a1a684a682a8d4aa63878e094872a761485721591b607ba4423008be607faa2234a8699215c1ee90391ba07ba19a47d90da208889213c81ee310919a1eb8bb222484f207b8c42466a60634ca19a8208a662ee888e01380462fd803a4549166900a3069108fb24698856106881e47591c20ab8efe2a3889e2cd91427109de642b83d224395fe5f350db22484f207b8c42866a0828ff4fb33a891ed)) (q (ReplayFast.packedGroup 3 0x504027009842300d83960e68eae8f3876e201879246585aa050403722591ad009c89624391ae47c80361e9a04a47a8ea222591ae3cb91be00989de15491d2389a921009c89646b91ea1de8c0e0e380260e48bea0e691a230087223948e3e9d58e7a39f916e2e9a40697284224ca8ad21ad89391e9c7b21e9915e5c691a100dcbe6013889646b91f247a8f2e2438c060e5838e00983922fa803612a9b3a57b8d2a39e89aa45b90c20bf813a2b2abbd26ac3960e39b3a2f9832e22591ae0e487221cc846a468914eaefa97e1e9836e471a94245789aa1d08bc22e34c0b5d59af2) (ReplayFast.packedGroup 0 0x1e9e83e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(3,14315832778760),(4,14311925769224),(5,18347959796963803289910040523326837102220292),(9,163),(10,195),(13,83520),(14,75820),(16,2162420405603340223627),(17,66968766),(19,96812),(28,14317174956040),(30,20075359784997),(38,30646816933),(39,4866742897996469257),(43,49349180),(49,2273100658525699920039),(50,26757124263),(51,7294593028132999),(59,2021311945308643337),(60,14175569224269),(65,27026076295),(79,13766483845257),(80,88108),(84,1911781071257608207),(92,2678965453724169),(93,529606852569395964941316),(94,27016966447117),(95,199463),(96,941938490773945982982),(98,67205180),(100,2254256676005040132617),(103,32274487341),(104,5480320963568475657),(120,3735817413582200452),(123,12942391726245),(126,14179607584911),(127,98989),(130,3947871134829069),(131,7327705985195528),(134,17611280678929),(135,2346345298502241243145),(137,9776440549896),(145,14318919776273),(157,24601241747),(172,1206420780084259341287056),(181,6838365632402564),(182,6414433838246534),(194,1163827536953777647329929),(195,24736245896),(198,55399466),(200,4006951485453719178),(208,2217435532710757042752),(209,7226434788877),(212,1163826959576649649171590),(214,41757838),(215,66940575),(216,49888910),(217,6768476582125710),(222,25270724624),(223,45666839065),(225,23129563201),(233,219929),(234,34423548600),(238,208749),(239,32928518309),(240,15691170269828),(241,30645766788),(242,1034821362807532167172),(245,7367300248048260),(246,3699725372759565),(247,31852922925),(248,10347922430381574),(249,10351222040580135),(250,1182883852813819207199),(251,10351222039006729),(253,1145039690876508902609570),(255,15898943247012),(257,32123213455),(258,12531015438503),(259,4619511816911409319),(260,15828877659782),(261,15829951401606),(262,15829952974470),(264,130723),(265,4582918419581820480),(271,7191382291733141),(273,283418526408448064019517474),(274,1182883855357919393812),(286,11407790846519817),(287,2616245391560315414),(288,28507699805),(289,20492642702858),(297,16103756617354),(303,16243077732417),(307,11565311006345),(315,16792832002196),(316,11770663865476),(318,25281507977),(319,15828877659791),(321,16868134976171),(322,31859231381),(325,31724753964),(326,31724754084),(331,31870261420),(339,15696548432516),(340,4477020779348535),(341,14868013200008),(356,4583130353958453829),(367,13080231231108),(379,6767379208241169),(384,49367685),(387,51728549),(388,21043474884114),(389,595742491676815388578223241),(392,32528492178),(413,2208537054268122285204),(420,10911423485731878),(421,29978871849),(422,12048633770641),(423,66928270),(431,34283296927),(432,34272272042),(433,16449637535375),(434,2207815315040408524456),(435,2272956331818945424521),(436,8668368259077782),(444,7500104736781),(446,3524013168285709),(450,22962928652814),(451,31853726340),(452,50687657),(455,31863166629),(469,7331843680539196),(470,33750622413),(481,32130567823),(482,7755223844334725),(485,15147331836069),(489,105004),(497,2272956225641032262794),(498,1182847226295195308604),(503,8495679029725841),(504,50687647),(505,16309511080591),(507,34426679449),(508,34276195993),(515,48062111),(517,34273574542),(518,16518482035216),(527,221977),(530,8812409389685445),(533,66936364),(541,49349185),(543,1163753641890541595077257),(544,12662652019208),(547,16524812590254),(548,2310316863656844817),(553,51726893),(554,32677140652),(555,11406619798702596),(557,16248586211985),(558,14114510147717),(559,15212957750431),(560,8494098758861986),(561,14872049166469),(563,15696548434117),(564,14595962014340),(565,15695473642116),(566,15696547383940),(567,30646815381),(570,15904050614934),(573,17624324747476),(577,15833181032070),(584,3665026476184084),(586,2093335253710311944),(590,4439367422055885961),(594,27970078856),(597,13839371951271),(604,16593130987181),(607,16108059989642),(615,803881034686392755740251148),(616,2093475990794936844),(617,9023724052107431),(622,2021522501789294601),(625,31730014916),(626,20493313791498),(628,9024129795714726),(631,8744173077047),(632,2996110820121608),(633,11759150178277902),(634,1182883747329690066463),(635,11759150042745870),(639,3590998261305512070),(642,8811238062104719),(643,4331809623769197228),(644,3465178944296222783),(645,16383207118022),(646,14321487285390),(647,4331843912636899470),(648,16383207115918),(649,16383071587470),(655,7261750336716817),(660,16520107335761),(662,24731742225),(667,64333477),(676,14821020293719602),(678,8636626986706594),(683,11970670340647492),(684,11969020535539732),(685,11970670340647444),(686,11970670339852308),(687,24754744250937),(688,30783661714),(690,32805067465),(691,17209452240589),(692,3970782161138690180),(693,16796599290004),(694,15146918432933),(697,10913279717174822),(699,16792833575060),(700,1298587555850359300),(712,4006951485453719183),(726,13378874294458428),(728,9022546558124077),(729,7732475925962986522),(737,14525085546541),(747,61962410),(753,7641972874761),(754,12815647716448300),(756,3947871134818319),(757,25278107813),(763,4511742502628858003),(765,6627330270242873),(770,9023988857634867),(780,16452051345033),(781,8142874722520726),(783,67239607),(784,16589228957329),(799,16246159497261),(800,14179207298191),(805,14327268701671464),(806,24754071572520),(807,213845),(810,32274470565),(811,17616926487176),(814,32274486981),(819,17271987721866),(820,27291900075),(821,17624592654509),(823,13764334261897),(829,25028816308749),(830,9023792368918153),(831,7444458927821200973),(837,23533014687),(841,32274487468),(843,7081983121665035268),(846,16386944721512),(848,8458432946446984),(850,6168417304649348),(853,16593534132872),(854,11977607109663),(856,8495681051632267),(865,9024754859204267),(868,25272853636),(871,3898581832712670854),(873,17487022103726),(874,4349224855142499490),(880,16386965430892),(887,37294097),(894,13214557434409),(897,104124),(898,2254794616010715668),(899,16593123120273),(902,4602237942708659886),(903,16448427742887),(904,1182864974176614953352875),(917,2272956331818946997391),(918,32663236255),(919,66965167),(921,16386291756713),(930,67233976),(931,34423795353),(934,32400301741),(938,6838846670836868),(942,16999529140376),(948,31724755108),(949,2310249450928633876),(950,605617779863139998005268),(951,1155123350046239914009),(952,26267918565943),(954,17487022085799),(955,7191382291733124),(956,13449243309435966),(957,13449243308645438),(958,67227320),(960,17546997218948),(964,17626477227246),(965,17626477227198),(966,4620674625356528802),(967,4582425144722485785),(968,17557085609150),(972,34154315905),(976,4582425148228403257),(979,10383793998286864),(980,12530075127439),(981,3681705212537500185),(982,201485),(983,16386965430888),(984,1894048284620626441),(985,203625),(986,12709263507476496),(989,203529),(990,207625),(993,2254758968997027281416),(995,32936921749),(997,199439),(998,207631),(999,5066204208534424598),(1001,3947875437662217),(1002,28642218644),(1003,27025822361),(1005,24467505721),(1006,34409074748),(1008,201509),(1009,8812271953355915),(1010,22591899693),(1011,12674084645129765),(1012,66928281),(1014,6849983777411741756),(1017,13378805574973505),(1018,2264039697964074370210),(1019,14592593963657),(1021,7473132549999168),(1027,8636833684348581),(1030,201523),(1031,215861),(1032,21246320764),(1033,222005),(1034,211767),(1035,13287730782332),(1036,215863),(1037,17616926231193),(1038,16868546291916),(1039,18422729284100),(1040,16317982808177),(1041,48050836),(1042,7710700490255),(1043,32125832847),(1045,201541),(1046,1035019521879137340944),(1047,13081981310098),(1048,20218439296551),(1049,3609013347950812169),(1051,6168417304645764),(1053,213837),(1054,217933),(1055,211791),(1057,217935),(1059,7754327135428745),(1060,213885),(1062,219989),(1064,7444104811786046486),(1065,2365533020839199674900),(1066,539384709942891189391394),(1068,208745),(1069,201581),(1070,20217631100425),(1071,32931145362),(1072,22323204137),(1073,14868144796308),(1074,22279762250253),(1075,27971127435),(1080,16518489395344),(1081,109244),(1082,6133853018201734),(1083,12939701855364),(1084,15828877396617),(1085,6485767065989165),(1086,34289578137),(1087,19252876423688),(1088,25809665553),(1089,4512205964880409),(1090,16588411840657),(1091,1968079522238501036682),(1092,1016519721563463126084),(1093,4457593753983878306),(1095,4584082394665278600),(1096,8599858830199429),(1099,211839),(1100,3947871134817805),(1105,2310320021797884441),(1110,2051378137507125080713),(1112,13219014196368),(1116,3824127777758801424),(1117,48050824),(1118,32677943980),(1122,8601229867436140),(1124,11970670339830292),(1127,4258307129145063480),(1137,64072388),(1139,3429362909098091658),(1150,4512023977606617231),(1151,7755151769148553),(1153,3826100923738925065),(1155,14248465210507),(1159,29980962960),(1164,15690886306324),(1167,3608800588665467401),(1168,9023586199200360),(1169,16524545476653),(1171,17002756412100),(1173,1848139093323991232521),(1177,3609646665553687049),(1181,17693038444175),(1185,11773486375055),(1191,12667243753517),(1192,6767928974275112),(1193,15695472822345),(1194,9022547631876224),(1197,4581578658210390537),(1200,7048441744134788),(1205,4330644128664934942),(1208,2310320025832297020),(1210,3877714062514761),(1211,8246431608559242),(1215,17624055783625),(1221,4582072756907572776),(1222,34426713278),(1223,2346201676996749065768),(1226,29974153257),(1228,4582072755541016094),(1231,1995749427243638925457),(1233,4620003017544997384),(1234,1959036859198928617502),(1238,14595962262169),(1242,16655661743758),(1250,203559),(1252,17616926231189),(1253,17616926231593),(1254,9024133281172100),(1255,6146009968129091592),(1257,16516072374829),(1258,3753972960956849801),(1259,16589365534367),(1261,12530342776457),(1269,9021795216755384),(1271,17624184455281),(1272,23380215507481),(1273,16455824417484),(1274,30645766793),(1280,13414058937314863),(1284,20217232912935),(1285,5316502389146787855),(1288,1173624208233972661308),(1294,6767929773030943),(1296,1885033075555321270823),(1297,4330716840452742720),(1304,20218434833926),(1310,3320923432240312328),(1311,2263985301754173794961),(1312,16793362278464),(1316,20438906945),(1318,20433633809),(1324,36132113935),(1326,2310174889756229999278),(1333,16795505303560),(1335,34424350933),(1337,4620040821998710946),(1345,4402844515722883621),(1368,29973614633),(1369,39487557135),(1372,16868142848172),(1373,29712019103),(1374,3948283317723149),(1377,6767379208241197),(1380,15349182394413),(1381,24737821332),(1382,29979920429),(1385,16512031162911),(1387,4348555454684144785),(1388,4617678648885140010),(1391,16520780027977),(1392,5480325430334463501),(1395,32399241873),(1396,17624593178791),(1397,14596634151561),(1399,7436156620010020),(1402,14389804357263),(1403,17615046115373),(1404,15349987705380),(1408,16246159464973),(1409,8318858279798797),(1413,16317296233608),(1414,39489129993),(1416,7048441743351945),(1417,8317830725400593),(1418,32400826001),(1419,8950049119174719),(1420,16451656322694),(1421,2356380904660502666914),(1422,16935783854245),(1423,14039999611417),(1424,31591069871),(1425,6168419049741956),(1426,16790412388397),(1427,13766482534537),(1428,8530454177733291),(1430,8601234563483756),(1432,17620553760818),(1437,7259960295104138),(1440,67203223),(1441,31857921065),(1446,31061027000),(1447,17480562573870),(1453,4294759441364491396),(1457,32945592030),(1460,8706994520294562),(1466,26349670917),(1467,2272270620561327335050),(1468,8531211577286306),(1473,67225811),(1474,1921997211314451157518),(1475,25549431961),(1477,1034912703361480397316),(1478,93855),(1485,14311925762056),(1490,24739647529),(1492,215893),(1495,63810231),(1498,2374720197589355556502),(1499,1876493624525727752),(1501,4637526219185287830),(1505,34426707134),(1518,31854512779),(1524,6836921314907270),(1526,2292234641039718455),(1532,17482177905228),(1544,27954520585),(1550,8597655102957580),(1551,4402422312391178252),(1557,25546276491),(1560,557184369344361138303339652),(1575,17617462034477),(1579,785376304128700459016),(1580,11498338459785),(1586,8601227433630250),(1589,6697284791723053),(1607,67233493),(1640,16447085301927),(1641,8390120671074351),(1642,6886012573481468463),(1643,27832958609),(1644,7261129469144719),(1652,4620001784357781612),(1653,16520376848465),(1661,4620073386289192009),(1666,64345812),(1667,8601223675566097),(1669,4620001372040874004),(1673,16792295131284),(1683,529875341137309178285577),(1691,6627330270242872),(1692,32256328237),(1698,615052229634093928970787972),(1702,4439367419895815815),(1703,9019867572283520),(1704,34424343253),(1705,8953355325263054),(1707,34426710217),(1709,3609507099540793993),(1710,9023445019983949),(1711,620129226414473367284177570),(1731,24739661865),(1736,12254926890029),(1737,32257941569),(1738,7048439730082438),(1742,31720032301),(1743,4404040798364584082),(1745,4257884226795365421),(1746,17480561001000),(1751,8386824561576046),(1752,16588959996561),(1754,16792833582244),(1758,12666422710793),(1761,16518620176438),(1769,16792828307501),(1783,4258728101983330349),(1793,2310320021934203935),(1795,12528190827145),(1800,32122162831),(1802,23381421625876),(1805,4620287240226241036),(1809,17481641034312),(1813,17209450134687),(1820,15143563252904),(1823,14868147417735),(1824,14871377040007),(1825,17622844418232),(1827,3898581833787986596),(1828,2272956120020000248452),(1829,9020278805920813),(1832,9021511193108497),(1842,23380213668425),(1843,9023991549872256),(1847,32935873173),(1849,16524545464485),(1858,4258729340805604397),(1876,30659676804),(1878,4618383715553279027),(1879,41756302),(1882,8390123079391288),(1884,5921439236297348),(1887,8601228519961133),(1893,27960615557),(1912,9023992086743168),(1915,64087735),(1944,10280714513697284),(1945,32528492181),(1946,2310320028923227679),(1947,31586339477),(1949,60140237),(1950,4439367835568378503),(1951,9024137057652390),(1952,24736246920),(1953,55933081),(1954,16524806543015),(1955,16383207117454),(1957,13837355266710),(1958,4620393427006227618),(1961,96277),(1962,17279518606498),(1963,4151347050875278498),(1964,8460704180427947),(1965,41755271),(1966,15147331818117),(1968,17212399777951),(1969,8811378329067147),(1970,4511425704490522795),(1971,17209454057099),(1973,16309915047562),(1974,34424328888),(1975,27296540937734),(1977,21380014731),(1979,26486067365),(1980,11980319314085),(1981,203589),(1982,32262652528),(1983,32805857940),(1984,207629),(1985,187149),(1988,14661984791688),(1989,2217580071006281746477),(1990,199467),(1992,28506688165),(1993,27432946341),(1994,18500448966154),(1995,30646815364),(1996,2021521127802675210),(1997,24736245907),(1998,1182883855358449708575),(2000,8811376984816277),(2002,22726381625),(2003,8316445585854985),(2004,8458293877201472),(2006,10387092533170192),(2007,66928278),(2009,8460705111562385),(2010,16318115461330),(2011,4331810036355540172),(2012,8316445585842697),(2013,34424082104),(2014,4602273061310914210),(2016,4348767320188208273),(2017,17005177570466),(2019,16513920737392),(2020,50675350),(2021,32805843127),(2022,50675353),(2023,7507628380734623),(2025,50691256),(2027,17002754574472),(2028,605636406539679310568974),(2029,8989020060222626),(2030,13449243309403679),(2031,33612737226),(2032,1792546448486774936713),(2033,13837351070865),(2036,28636704409),(2038,4620001234596714541),(2039,16520105230924),(2041,49888918),(2042,49888921),(2043,34423819992),(2044,4511953608862442189),(2045,32931924617),(2046,67202713),(2048,6697699689193129),(2049,23532479111),(2050,6838846670840452),(2054,15695473642133),(2055,34426695864),(2056,32805850808),(2057,8670227180917398),(2058,33200091796),(2059,109189),(2060,45956750),(2061,45956753),(2062,16247379041997),(2063,28494080647),(2064,7472853366680201),(2065,14871242809992),(2066,105108),(2068,112661),(2069,33081627320),(2070,27567403665),(2071,1995749638349062213764),(2072,48053902),(2073,7826077123959979),(2075,16448428265094),(2076,10878116200984),(2077,23932512403),(2078,109204),(2079,16383207119558),(2081,6836922120737924),(2082,1163827537165161588665478),(2083,1948551218563944980),(2084,27835847313),(2085,32399250065),(2086,16868546303148),(2087,14595962014345),(2088,8494579525966481),(2091,16592989691590),(2092,67210936),(2093,2365439468552647383625),(2094,34426711230),(2095,34426711199),(2098,33750620868),(2099,57772677),(2101,27824829063),(2102,1182847721010469317140),(2103,9857678887364616),(2104,34420387993),(2106,1140123308689614693565602),(2107,14868144796296),(2108,33200091784),(2109,41759374),(2110,28507736741),(2111,13449243309407287),(2112,8988535253984406),(2113,34426713326),(2114,6836922121267857),(2115,22722979985),(2116,34288808120),(2118,3970641080187719812),(2119,34423788185),(2120,3735817411837107844),(2121,34424312473),(2122,6837817086647940),(2123,34426711278),(2124,16864778488452),(2125,34404119188),(2126,33191962760),(2127,33618519730),(2128,34290362002),(2129,13837351069841),(2130,8460704181212815),(2131,14868151087752),(2132,16383207118025),(2133,34290130110),(2134,109209),(2135,1995857725152438591620),(2137,27824827531),(2138,16313948932740),(2140,25814916625),(2143,16455819415183),(2144,53835924),(2145,34275424434),(2146,24607806088),(2148,12668991525540),(2149,1211282075159710134783138),(2153,16937390539448),(2154,34426708655),(2155,16447085301386),(2158,16588946611336),(2160,16934843550870),(2161,9024755802143919),(2163,105148),(2164,17205148080799),(2165,26883437141),(2166,4758337235311401481),(2168,32931145365),(2169,33199580821),(2171,45956758),(2172,14592593963652),(2175,15696548432533),(2176,9023792374177451),(2177,28494080651),(2179,32928516740),(2180,32928516757),(2182,25277581357),(2183,16588423123601),(2184,6849983639559897645),(2185,10312046829900804),(2186,4620285322802036816),(2188,25547325073),(2190,67239583),(2191,13081980264109),(2195,31724756653),(2196,50675347),(2198,4006951489757085355),(2199,49888915),(2200,27029221000),(2201,4149727192815833222),(2204,67207870),(2206,3500750621911618697),(2208,12048903512712),(2209,4620179769151018634),(2210,16314218419850),(2213,64072345),(2214,2051487103508289498246),(2215,8423936172039816),(2216,8671741825605289),(2217,29712021674),(2218,11635914779269),(2219,55935641),(2220,17624595013265),(2221,17626474847889),(2222,27702433451),(2223,27961664133),(2224,4602480794114018950),(2226,32397163708),(2229,17624594488975),(2230,31854776485),(2231,8315765904661028),(2233,17623904485421),(2234,32400817809),(2236,7331290688813101),(2238,4620674626432897168),(2239,25275977773),(2240,11429480550953),(2241,55937177),(2242,16524537583269),(2243,17625265851096),(2245,13766483585673),(2248,8316180130506860),(2250,25949978257),(2251,1894190602793263113),(2252,14389802781321),(2256,64077496),(2257,16103487917711),(2258,1182883606523211701777),(2259,14934711012484),(2260,34424320153),(2262,14664815953041),(2265,1967268544432590345),(2266,10351427123695110),(2267,16455824414833),(2268,17486879217319),(2269,20218434833935),(2270,12674015933009960),(2271,2365587071120497211400),(2272,7259959083209865),(2275,16447352950406),(2277,12814753958238252),(2279,16448428265639),(2280,4582918419584704064),(2281,15829951401609),(2283,16448426692230),(2289,29970737288),(2290,8421733786276516),(2291,65632419),(2299,34291180270),(2302,14937944845480),(2306,55937172),(2308,2226604753794581728388),(2310,17624191787625),(2311,16242537164845),(2313,39219120653),(2315,13838969811592),(2317,32397162665),(2319,16515252378149),(2322,14589773260865),(2324,25550745665),(2325,17617467277377),(2326,16929735394966),(2327,8314801683179532),(2329,128660),(2330,23930939539),(2331,8317003665267213),(2332,9023990731393548),(2333,14045668520580),(2335,66936493),(2336,7507624615810182),(2337,14539958843371039),(2339,16247378778769),(2340,11759356201950751),(2341,112813),(2342,32797187753),(2343,8987161403160715),(2344,7048441742037636),(2345,8388131036155025),(2346,16315023723157),(2347,8671741825609391),(2348,27824827537),(2349,4620672901190340775),(2350,4367980190405057186),(2352,13414058937314847),(2354,16380782795430),(2355,4440177901580423830),(2357,17487022115502),(2358,17693314196110),(2359,32927468164),(2360,31048419972),(2363,13378874294442541),(2364,17205419924107),(2365,27971640977),(2366,31854774916),(2367,8812954574738578),(2368,1968079205578614054537),(2370,6021283025603812881),(2371,32677944012),(2372,33612214986),(2375,6019629290723229201),(2376,17483251647060),(2377,14937676148402),(2378,4620287240226263101),(2379,14590714915474),(2380,32274501324),(2381,16524543891627),(2382,34275424426),(2385,31854774933),(2386,13837355273361),(2387,30645766805),(2388,8989227832695505),(2389,14595962014396),(2391,8668436978551961),(2394,17626474049199),(2395,17475181249055),(2396,16513104904735),(2398,32132375176),(2399,12527362927647),(2400,174927),(2401,16379843269262),(2403,17478142427711),(2404,23399059521),(2406,32262675624),(2407,32257955905),(2408,17480564637215),(2409,4420719085967717013),(2412,34288791215),(2413,137993),(2414,8354461990884038),(2415,2272956331817464852147),(2417,16518489899566),(2418,4618383303241695294),(2420,33602494125),(2421,88724),(2422,16315023724741),(2423,66968759),(2426,32262672528),(2427,7470652195152009),(2428,8953285932588206),(2429,17624594485905),(2431,17557075357359),(2432,2273262788112292355734),(2434,16999530716318),(2435,16592992837325),(2436,7472851218407561),(2437,20433633823),(2438,3916595128752738948),(2439,13378874294460973),(2440,32400286350),(2446,66945719),(2447,2310249451334432788),(2448,105153),(2450,16317309628629),(2451,15829951401615),(2453,16313948112969),(2454,16588957899428),(2455,13764315349535),(2456,32927468181),(2457,49903779),(2459,32939009701),(2461,23129574037),(2462,7473132539513368),(2463,16315023723140),(2465,2356363878522562372770),(2466,28636689032),(2468,1792492405290978055300),(2469,1140252706465952022758562),(2471,2365441970768929155664),(2472,16593127055053),(2473,8636419751910090),(2474,24607806105),(2475,4620001234596682276),(2476,8670293209736358),(2477,6886012574018330143),(2479,2365605300280009786530),(2480,27560583819),(2481,13449243309431870),(2482,66970295),(2483,8632840153290921),(2484,55405747),(2485,6849983777409636924),(2486,2217580071006281751204),(2487,32946903764),(2488,4438204548649929878),(2489,15898941149832),(2490,14592597373077),(2491,13378874293660205),(2492,34420404408),(2493,31724750893),(2495,16937796333225),(2496,32946890917),(2497,34291180207),(2498,34290130095),(2499,13218599694873),(2500,4439156453128106121),(2501,2347246865331660602511),(2502,32943220915),(2503,17624595012293),(2505,158763983609865451238625671188),(2506,310085905487173550798829588),(2507,605636534154152119924756),(2508,34288784025),(2509,34424324761),(2510,13150294198927),(2511,31854512772),(2512,22279223282185),(2514,917848724448370332602502),(2515,17557083487415),(2516,112833),(2517,64342227),(2519,2365551221556239752866),(2520,5588936221332884502),(2521,64346835),(2524,20217226874383),(2526,8636831934548116),(2528,28639051417),(2529,49361541),(2532,12942122764932),(2534,15829952974473),(2535,8105074437477028),(2537,14593399007876),(2538,14179604701327),(2539,16521854556304),(2540,17625243789961),(2541,8953836360801454),(2542,9020142450190464),(2543,25811300496),(2545,14383751438985),(2546,49901215),(2547,3970782161138690185),(2548,4367980190407951522),(2549,48053913),(2551,45956761),(2553,3501489495469528196),(2558,16656067552917),(2559,524902932689793821971462),(2560,1182847721010468524564),(2561,15697218472580),(2562,15833585258121),(2563,1163827537165161992891529),(2565,4439367835569164935),(2566,4006951489757084331),(2567,34271477401),(2569,524930602805904386298886),(2570,8988677405264034),(2571,9432437124239876),(2574,25549696675),(2576,8953355317894287),(2577,27970079880),(2578,7226149641728657),(2580,16933231366806),(2582,16451657373322),(2583,4602308243673931426),(2584,25807618576),(2586,67239614),(2587,3876132708717076),(2589,34289607384),(2590,34289607321),(2591,34426710232),(2592,22722981000),(2593,22722978446),(2594,1163698193149439382459524),(2596,34416455337),(2597,34412523177),(2598,22722981009),(2599,5357938585176137),(2600,17624991884946),(2601,67233991),(2604,3842318287261190),(2605,6520674013221508),(2606,2021311739148115465),(2608,3876132708717081),(2610,2290824721524350484),(2613,4439367421650088597),(2615,67207855),(2617,34272269471),(2618,14595962014357),(2620,16449638322343),(2621,128700),(2622,67207864),(2623,66944129),(2626,17209723294867),(2628,108220),(2629,54353567),(2630,34271477393),(2631,27022144150),(2632,64072340),(2633,16724382543510),(2634,27567399566),(2635,7048441475699334),(2639,16309646347919),(2640,13079560617005),(2642,48050709),(2643,3717099120264025222),(2644,9293627406422532),(2645,8458844703332933),(2647,16937388429977),(2648,8812748684743826),(2649,14593398482057),(2650,66970271),(2651,67239599),(2652,28642216084),(2653,66970287),(2655,28368513673),(2657,27029768328),(2658,66970350),(2659,50688175),(2660,4757210026645654532),(2661,7755158359740555),(2662,4620355212393664664),(2663,9432437527678468),(2665,34274895007),(2666,5992633125324820),(2669,34275419306),(2670,14864787777672),(2671,7507628377325201),(2672,605636478632801317969425),(2673,12664957903493),(2674,785376304132727777288),(2675,2051487102957728377993),(2677,32262669953),(2678,8316590541527564),(2679,1948551218833166868),(2680,9017386928985620),(2681,23129574025),(2683,8316178223094285),(2686,16237672551956),(2687,8601220167259660),(2688,16240652343828),(2689,4403828438101416490),(2690,17616927279753),(2693,1211152910160013952897700),(2694,11842341905038),(2698,4620217228523036322),(2699,16243077705773),(2701,156431),(2702,9019865685884969),(2703,2236405538076710489250),(2704,17617463607341),(2705,4349895001157473414),(2706,29706755211),(2709,3947873819172879),(2711,8601228505262604),(2712,8597654033425965),(2713,12530342776465),(2715,15831159361167),(2716,14587878474265),(2717,25953925289),(2718,16868812359828),(2719,8493546444509329),(2720,8953282166611115),(2721,12528184492607),(2722,48050697),(2723,17624586345105),(2726,9024754995802316),(2728,32265820269),(2729,16518488326696),(2731,1959072887989507227668),(2732,34290114223),(2733,16518491996726),(2734,49903794),(2736,16731107859630),(2739,31729752721),(2743,56986277),(2744,8069890065390249),(2746,6836922118378628),(2747,1866621937734135915150),(2748,14868143219335),(2749,17477328732717),(2750,32927468169),(2751,17479208567350),(2752,34423795369),(2753,32400839364),(2754,67233943),(2755,23397998657),(2756,8670640303837831),(2757,2219576780765041172),(2758,8707133160381090),(2760,10875024736798),(2761,16588423635592),(2762,16520779472969),(2763,4331810036355540140),(2766,8456779644067879),(2770,32805056169),(2771,34291180239),(2773,14536653853463054),(2776,8422353469003431),(2777,4620003024524319292),(2778,9058977136843912),(2781,17486997160464),(2782,2310319197164163615),(2784,8458293872984109),(2785,8315765922256908),(2786,13449243309403695),(2787,8670223682062997),(2788,12667513293465),(2789,17482441613935),(2791,4512343800444953),(2793,8458432931749969),(2794,14588952216095),(2796,34421983928),(2797,23380213668377),(2798,9912952062480),(2800,7261750336723520),(2801,12674015925668392),(2804,9023792630537865),(2813,27963244177),(2814,4618595092905628220)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33150,get4 s33150 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33150 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39e8a067639fbe73049fb59f9c425558bbe55494ee1de9efa0d794a21b98e4a09c95a605087923988b0a7d7937a51b8eae84b992267b8c7606594ba54e952aaa689fa776899276f567f71095562ef955253b877a7be835e52886e6392827256981421e48e622c280c28a6967e062969353b835e52886e67109556554877a73195a6050879251b8e7a74b9c1e3c3853e750567f71095562ef955253b877a7be835e52886e6392827256981421e48e622c280c28a68eae477966a5519fbe7bf815a50d566b53b835e7109556554877a09c95a605087927d7937a0dc928e38c836e70e930aa26ab39398e1c22cb95465a5966a38c8e7a5a4427353b95521de95a6050879206295a6050879271095563ab94ee0d794a21b995521de91de09c880a4de9c4e4c2a15a0ad82be551a5d638c82f65099d46125a4fd09cd5a6050879271095563ab8b262c48b06392835e5289cc653b86e6554877a2ef91de861a4f28559d2e09c8e7a1889d8e2f88bf23868e3252e95467ef86768a591c627c94361cda01a042a8450d7d55253b877a710955656981423ab87fe1e4a47e1d8946e0d7937a1ea8e620b086aa4c2870274b4e6356981421e49c4255587fe55494ee1dea47e51b8c3e0d7937a1ea967e3ab8762186a53a9778e622ef976a5949eb252e952a7389fbe281a1c1738d67e5518e327638c5239d9d82809a9550d7dc420d79555731dc4255595a605094ee1e7a47e51b5c433b98f4a53b9c42554877a0625c4301395a753b95a64de9cc62009fea88c9c41569d4ee95c94ee56994ee4779cc61a69a71731c4aa96794ed730ce325515cbf9d5a7669a95c437109309713c36e53b5c430dd928d6d1d37a6d194ee555a7d652889de5545b475559b467e693096d1c1fe0508b3a09f955238c87821125b432e68e321ec8ea29c946871a1935b1e383311a1c6861f49359455e9da13a91554d6c72e7e946871cb9fa61cb888607f814221982920a38b566d094a28738d26a8ba6f62eb9a1e88388de1d49c7e4d68bda2a28a521069d0a18c86867135b432d58e528738d26ae3a6f56bcd37a6afcfd23d25a9700994256a4cea21dea72d6a2ca368d28aeaa705a675978e91696c5368d95a47139995160fd83e13884e664d995e2aa984d133c4ce5fd5a2b8eb8df160fd83e13a9ab27678aaa7754d9300f8d91688c0ae7765a1f7bc81ed2b4c6421378ad1684da2e688868e68659cf3878df11b6ce520b586d900ac02aa6f467700a8675594c02a594586300a9861639c02a6af533f00a933d078c02a078461700a861556bc02a56b58bb00aa195539c02a539589300a9a89606c02aa2257f700aaae95f4c02a9f957cf00aa6915dfc02aac6575700aaaed445c02a44556d300aa68559ec02a9f4565f00a9f85595c02a5b44e2300a8e213c6c02a3c6563700a9635582c02a7a6560700aa4b9580c02a89e55ff00aa6bd57ec02a81755f700aa121577c02aa1755db00aa84956cc02a82155ab00aa129562c02a9d2558300aa75d36ac02a36a551300aa695230c02a230550700aa50150dc02a92042d700a82d550cc02a802542f00a9f9d50ac02a842510f00a910d509c02a5f44feb00a8fe9507c02a7ed541b00a9ea9503c02a7ab4c1700a8c15014c02a0144ba300a8a722e88a9683a540b7f6a6ae13195b1501ca762998a72545953e11f952d221c72e1e383321e388860a0a78699081fe0508f462d58d26abca6f62ebab9213ca8854e3c1fe2f553873c3a4d5097c25e8e9852e37d536f55880c54cbc02a0bf9fc13b4c51e3b452d74b595066e552d719386566f952a34a886ea1bf87064b3404300a8baa01052bb00a8b1e2c480ba7b18051492d4b65348a3a53b465f311a71918ac62a578967a191965518ac62a577960918ac62a197965d48cc4b656051f79499f9547bcb563a451d3897971a188a8e5468d29e5928c0e198865e79991a247451e747998fe19198d1479c62a19798e93aad61213695a9347c02a3aa4b639928a0e3478cbe2d851d76c8929e18a862ea6a51d379986226969a66008865e93e9a1d472c52e1d08849470cbaa14b51bb897873a81d486f21b873546dc02a2ff80269b7a48246351af21888663be87ce9e751a756284da57651a312d98293ecd2d63ec519b12e919618b9231465c4ea62a4f632468f61461d1869075167907918218b9165463cbfea9e515f457918e730864a75d518f457866218b9d21461d18218c995e12d9cad460d8e612d9c6945fc23224685363d8516f18b98e5459e9fa698515f6ba9a8618c9a95448cb4644851576ed84daa764ad38b784da639492f2d1a40a2b4892e8705153136a45d453cb6a0cd514b7d0960656050db57d95fa2e350af580957d3ecd38633a936d3bfc4da3bf84deae14eff137995d348dd7e6d1a9ee63f864661a4c136d59be618c9b75303ea626c840f3ae980f23038a424a04c0f03c951d300d6c655c4be713a989126ae46e62e490f83389c5225c02a7ad9ee692045131448141) (ReplayFast.packedGroup 6 0x5dac5823774b97856a6dd2accb9a3f642e32ce8b96278889e1c282e29608ab15c5d4260cd55db0a68a9650d97f6030981947fd1fe09451af20085bd231c29a23150f7202a2326774f5f35fa4a5383cc4e4914dc396da1d9331ccca1294cc33708dca3d749c3597a1c106eca7206e825926fcc8630541bb2ea81b925dccca36b41bb26f81ba18391e106ec9be06e80222708a7225d89c5270cc4e0f0871906ec9be06b81ba29c838e01480924788d0e27149bf38381ca07181ae29c8e0237d8f3a2708dae31d8e4e26f8b8233088a62714cc30e391e20ebaade60649bf29c976a22989bd270c1ae06e8cc633089c1383c71a29c9d960f749c32f0a90a0e3805202489c1341cc26246971531cc77253094e253c94f64b894b525ed8ee616864a65b496b06baa49225c02600a8ba62199eb68ba8bc20cd88962c1896a1d09fbd25ac02650da2ba25e8ba601388da1e59b39236e64a1c548677ad80262f0a04a219943606b896e058874e7ef486781280265768a728ba8bc2881a62209881c601f94320a795b22a888662718e0e25a8df63808f0e36b8bda31c893a236486781280265768a72098807e0a78aa250c879a87c80d298881c6061a2062eaa2ea1c68d0234283de555886604991ae5c6a8e643d8d06711a5222cd8a8e37f8dae2fc8e3e5928e32556953e4c394a62ec88e63e7ce420aa8f9e43f50f7846895a1c695560f78d0a0098bc23c9911643d8e7a3a0964a60688e26d18e32556953e5299a1e51c5b4755395365279466687ce427ec5a1753c8e3253854cf5368e32533552b6cd84b661e50f70f7a79e7238bf239d91a1219c71a8128a72098807e00995da881a622071955650c952a219971a1cd92a243d552b81280265768a720989eb66ca8d0a2ea8bc21e3971a445a999341ca7254a8d0657b8d461f759ef173804d679ca6600989662eaaace340951334295111f1d5b21f159df0d88406072a9b638691d1673c77a6d059cb1008c1512ac4aa68759a312a99cd472c4aa47251a312a91a1050e5d205051c312a91c1097c4aa09748ab12a88a907bc4aa07b512312a9121300c4aa3004b6312a8b612c8c4aa2c846cb12a86c9483d20e0504adb12a8ad9594d65205047df12a87dd1e5c4aa1e5443f10f8141618d86205058e7ab88141624d8e6050588388f81415dfdc72050576b82881415a5e4f205041ff07f81410e1c4aa0e14eef3bb814114bc4aa14b51cf12a91cd283c4aa28350f712a90f55a4c4aa668567f12aab612f5c4aa2f5566b624814145ec4aa45e497325c8141581d77e050558b12aab2d55ce1d2050555712a9ed5335ccd6050555312aa9e5551ea7e050553b12aaa1554aea8e05054ef12aaa1952ec4aa7b2546f12aaa09438c4aa438540312aa1714fdc4aa685537b58181414c2c4aa7d952ef12aa6754a3c4aaa4f51e36d88141477c4aa55c43bf12a83bd476c4aa4bb50ab12aa6cd417d58a0504f5393281413cfc4aa9644cd312a8cd13a6e65a0504e6312aa20d38bc4aa8264e2b8938141387ce9a0504d4f12aa59d351c4aa9514d2b9258141349c4aa8d1440712a8405344c4aa86b4d0f12aa2d9341c4aa8a14ccf12aa211281c4aa3d448df12a88dd27ec4aa387497712a9eed21ec4aa33347f312a9e6d0ebc3ae05047eb12a9f2d140c50205044931248141126c49a050448f1238141026c4aa02643c312a83c11e4cd06050471b34481411c5c4aa34a44a712a84a5147c51e05043b30ec81411c4cd0e050450f14381410c8c4aa0c8448b1228141125c496050435f7c5a6da05042731c5930a0d794a209c81fe6e1937a1c6a63a55587cea63a6421c4946e349aaa24fd87c21c19d4d1c5c2721e382720d794a21f387161a188790d7d55209c81fe05089760d7937a1e0a1ce54aaaa21e447db02b9d490d7c7da25d835e4a3827207f814247787ea16f8332a9da1ce022952a349aaa290f816a62047db51b8976554827207f81421e080ae27e87da4de87f29e09b4655147db25d827207f8142554878202b87b68ab95462e68e3228187da7ce9555281c68676449fb0d79f8e25d867e09c81fe1f59f920d8a2520b391ce417801e13c49771e382710d7c2721e3827207f8142554878209c81fe0d7a642aa8435f0d7937a09c879299095291e4c0ae554827207f89823499a223cf9556930a6d50d7c27255481fe8caa1ce51b952a349aaa21e49a220d78f3e555479309c955207f8782050435f02b94029b542735698142710955691f94ee710955609c9f5e4de835e2d5a5710d7dc42555955253b877a0d794a21b9827256981421e49f5e4de946e47691e259f89fa281897654e819667299e639e8d4e35199de67a8e3238b8e2a55190aa8a5841e1cd497727e9c425558bbe55494ee1de9efa0d794a21b98e4a09c95a605087923988b0a3ab91de23fa29a5a4966a5519fbe7bf897650d4a0727e9c425558bbe55494ee1de9efa0d794a21b98e4a09c95a605087923988eae7318f0e31da53a74b9eb2)) (q (ReplayFast.packedGroup 6 0x3f78f7a31a80a2309891a32485e203a452773183be71c8456723841e398808201588a614984ea12d9c7608b9771149d8ce1498dce26a452763196f664d98a265485262468c2631a8dd669349ab12e8be626a98c25b5a3665008d05633d8ce12e9961738cb029ac5cc70ef872a71cc78e398801e723a41e73083be02088a63338c5646384a611b8d269078d1671c5cc33988082333830e1cc83bd46dc8a6398801e0068c5646d42276088225723c8a6398801e0068c5646d8275696c19e45ea9729b751b72ea91b61c558b712e8be626a98b66309a5a5b55c7712da46e7299cb270297723758d0571cc2529ef5c4f1189551710ce5247b49f327ca859707c406096586747998656f9c4da4795bbf1d39f416eed0be8789f35595d65637c5ae73cca96e9715ae36b98dba3729ae2746862e75b5ae775a9bba18b9ade36f9ae56eedd1636f9d1d6edce4a577a7096e1c91a03b5b6746e90bd0ffc7220ff5b631cc91ed622ce8a8fe8e8537ec6fe37e586761986326225b57049a7bd6d3dbce246973d30dc2f60c18c356d1c2d21fe86dd6c6c41e6c390c20bf87356bdc78660641fb48481fa3775adb19196d96b2db2a8c59e791bec91230986f9488c46a4309b49484d22248459e72da8b2d16ec5ba16d92695c5d9e65c55ac78899e61501c73a501440b1a98409598c0be8a6560f5839661488c1b248856bf2bda7663a1560f58386465af56c329194b555ecdc655e55fb0a39426a0595f95aed0ce50d4edf1dc8e322e68edd5abd6ba36f96ad599cbba9805613599961219196c126dc9b67fc46a31a986a21655a8f0c09c8569fc07e9049b29507d41e84b5a77506876d69cc2fe9ef557b08c957968bc25a9ef58df65286466375a1f39e8e7eaa6543f1ac8735287c2522874c0b302943d686cb0e8c3543f6d9943e74a59e76799bba1929b4d679c6721909ced5c5da7668b86466b156731149b7958eddfe6ef86726b254075c69405508d4226f99b561929a35508d42274386426b554a76fa9ada1909d1150fc6726a35423191867269f54078978621077e0f607781d25c553333c98dfd492e56a3cc4fb3507a7093cfd382afd92953bdd32206c93c528ed24a06c82723568a3a4d84d5b4dc81b25344d4f4d981b25304aaf48581b249a48c391294e11eac1b24cc46d76c69a1a1929af51a6ea7253843fbae081b23ec42773338335097cf3a8ad41b309781b20b0872639486d22d5804e0fe87fe45d82764a7882ea5043fb06c825e01387260b08e521b48b560fe869a1b5963a02646d71c9929d1a6c3fa06c825e1b587261dc86fe4ff93fa2309b427f493f10fec8221ea8f4a013825e06c82c21c98e521a686d241187262d59f960fe82c2009832e0a48cce5099e966ce8dee9b7a99622a48c306ca94a09747ab0979ffa06c46d739488223c98c3e013a1261739b491a6e6e21b54277020963a1fa425f06c825e208804e09d8f26abfaab686aa7323cf427709781b2529804e1dc827652a8372498a15a5279b4209ea10e17393b109dc25e01381b209d869a0dc92611a6c0261a6940509dc25e01385aa50f41b306c8f263568c3e95b8f2e98541b306c8275130c4c29264277aea804e35687aa148834a0dba0724c382762308c4109dcb9a38c87721ec9b423f6942209e912a2b8a04a4268aae99e82760fc872295247ab097a57e1ea8d4d196c62e1969cea99b9bb51eae6ca95b834a96387720db93064b1930e0dc8e322e68ea24828fda508911a44a8ae244b909a9ad8aae16d93024ab99e6824a67906ccd4e35681b21ec87aa0db88c34c4a5b24b141b33568d4e0d280260db804e4c3a6ca4c48ea281c81b244d909288892fa687967106ccd4e356930e9b293120d2a0723a8804e0098ef634c81b24b1a6b616d93024ab8bba2308a66ad28c0237d41b380b804e00981b2961827717392ad06cc1be06c8d4a50d82d609d5a1f812a6c298881be50d4d5b097a57d353cc4201344c31c890a90e1df6a3128715097c25e01342870a18051097c34a20884c2097a7be17783869cc8271097c4c2208825e0d283729ef9296277a15a91244c309780261308d5a353836e4c48ee23cb8ea227791364c1909288885ce4be92ae812a6c263de00650d567316a92c559bcb463fa9efd356cc42a5d8d4f13085aa35644c300984c2501869a9cc8d4d501cf3ea5d9a71130c82209786e61e8867e0d294062778e32abd80261a68732843881e59c966e63d832e755a0663339c761309b6d501c02685685ce16a93f21a69465097c25e310c5de09c425f0ab825ea5d955911fcf3a4c6425f09782af16a9471097c3724a4836e39082ae20880261779c420978d7e4c3953e11fa6c2988a04a06f942511fd52e5739a1e545425f20885de710836e39082ae19f8c42009930e856869a552940609781be06c9426812952e573847e545425f988825e1664c43009930e54f869a31080ca073859b166873e1685a1f856847e55259df2998d7e37f493b314a7129d58939) (ReplayFast.packedGroup 6 0x2ab971a4988ee244d90922d1a2224a085aa23191ae4964107aee810649a47e33328df1041c78e04181fe3c980ae1e0a8de1f89021041cf267fe8f263b9ab7640b872e07f8106a57a11e90d8e46039a6de48cd53a14441073c9872e838923648c8106105939548ccf2648d92621cb81fe48ca0f280a962245683a21ba9afa0f4a8de49652333c9a73540bc72e2d582928c1a68a80aa136021a1a68574f072a58aa294b486b08a8f6216c8d051f5c78e1f5923232f81fe22a87163138c463c188711f5c72a07f92ce48c8cbe1c58c466e9819e0cc926600b81564d6886a1f5989e02b8ebe40b88860949a7e096526748c92664d6c1fe8b2819d4b3d23232f92ce07f52331e381fe1969359469d1a612b9231301cc061c551e761991e661a4aef2bb826e6da564313598753c1cf062bb560b6158cc5572c5aa16c926d3c1e7fa6da49677f98b262ea896681f8f0671555c75098b5671f556b89781e20d8487b334985621e9c55557dfe661595b1544ca2a03c9e8e294548732f924551beb1204b43c3313808a0f0540332f92cf3138715499ccbe3ea525722a86212b0cfca02680222b0520f1359b2d480d7ba55548bf351833107bc1ee14347e389487e207fa7521f588be61591cd477c15655551db0fd941905ce03a9838171474ca7637f51b73939e7d1b6e83a1b643fb1e383f9466c026699490f2ea890d463cbde463518320291d145bc03e5bb4e671c98e652fee79214343f72fe83f5341c062341516728ba9dd300cc0201343db14e83d9456dc4e51b49731e48971076c1da483511759f81fd406c57666c45136ce851138bce2e0134fc7477804d3ead1da07f450f886850d3e9c6ae879461b1fda6665068762590861a305439b0e68e163054f8750a82ba7f9933e1ce83313c7c2fe6ad4ecb07f9669399c45e4564dcf2c6911535bce6a582416735b8165146c3f20fdaa3e4de83b21464d2f5068fc63054c8f2dd87692f9cea21dea7292f3c02683da2065fd43f72fc8bda0fd48b3720868322c96ba3ea465b2eb8d46886451f4789f223a643e749992550c3e37e0c38f86604430f3af8eca60242e708c824a652427702a84f1099de8e59396b5089c3ae1474073608822601c41732599511059c8fa39940e73338c563988082059a75609d8dce9c08e1205c80e65c7955e32340e733383be2298166373a66e9c081720b98bfe03986e23988082007826638b91661cf84a66b0a0021a094a211b8d126b8426705c8dce9c08bfe99b816603986e20ef841e39880822298cce36c846e0c3898222a82664599ace6b7822e349a8ba65f430f0ef8db205c816610788a6333830e6b38fa66b7430f0ef8db205c8dce9c08e1209d8c569d5841e2298cce0c38fa65718c8d0c3c172373a7023848276315a75633395ca32342e71079a8669e9a5a22a8db22608fa66a04173373a7022ffa66e05980e61b883be39880820078cce18b8d2e0b9817238b8266460822e1cf84a6196a00220a86e21e3830e48092ce88c8252073868a3209c1505cccce0ef88a60598dce99ba702039862e34b82e61078db205c88aa0999d1673f822e6e141730ef8e6202080e61b8846e36c88a60598dce99ba70218b8d2e3848bfe09d841e0078c562608be612d8bce3448d260f9817246d8dee9449c8534bcd2e373c8a6333a40934bc276315a7560598e62020a66e9c0978a55a8e12323d1b62e3417318b82e636c89822f984b608b8bce4a38c8e73e9d0666e891605c4c8f3e980ee2479cf52f9d8e23e998d92f3dc663e99c6122bda5e12d9845184d71212d96c909dcb7209d4527089982200343e7745978a73f9d1e2f199bd099d16e61341670598266398801e2298cce31583e646384a50f9ccce398801e1d18cda03986e234483be6b88082315838e9b983f21288c163ec8e361b8878e0f98f260c3877214992d21b992dd149c6ee1c0a70e3c7ab9e52143e733683e337c8271059c0e6315919a3338e162298165099ce620ef80827d280e70ef841e398808200788a63338c567309c72731918e0598e16099873e12980e6148a40a39ea96e0f884ea1498dca3078c6aa2c8c8e02890d25b996da05f868e0f94527656984a0e099250f8dc7233388a673083be1159cc6099873e39e8e620078c5646384a6a5ba40a03984ea60b98a6626838320da52209f92dd099dc7239e8525039ce620078c5633388a6731918e12983be71c8456723841e020a40a39ea96e039975a6289c4a6949c52717822e2468dd6948827e03b40e70ef9c721c88e7a7318e620078c5633388a646384a6a5ba40a1cf87467309c8e02080e65f5971e5e2980a1a38836948827e4b34167902a701039c382398801e3158cce229918e12985221cf87460ef9c8e10780560288be66b799527459e0e77a822e1a3826622283e23f58fde406905634b8f7a18481660398bce09f88ad2f9c0a2398801e3158cce229918e129852272383be107805642e8fde3de89aa64d9ace08ba99126ad0ba3f890b2))) (q (q (ReplayFast.packedGroup 6 0x37c8c5635c8d660e6900e3848df215f859d100ce7a3cc86a2384840200995de9c08511100ce7a10045a36a6a089166c2ca166a8f69c1459b0b2833e8738b766878bae39e931a15ea105141d0ae45243f77bd90c90c6cb8272f42cb1e380c5032c74e10189b637f40c739e8e6e39f802614182ca1cc82fe0a0828e45d82f6998906e031831a87192222689b4a0328512558a7662cb431b3ccaaa620697866c6858a37740c70b282fe009828e0a0906e1cca66245d82921418e7a39b8e7e031aaa6206976a6c640c7031a20214440c7013a7669b7a9762fc873e48891a603142cb0cb8e7a0fda97e7fd82ca144804e31191a65629f6a0c68c010b2c73e0b2440334e9ef90b2c74614183f601f8402a5f8e7a39b8e7e00985be0b28722703859a2ef9786ac48b2e3659b5658c459b0fd807e00985be14184021d182ca1c8a97e39e8e6e39fa7be3cc807e00985be70380d2389827a801a0963d79cde711859a94885a215f9632096a6222cb8a2a37997f2164892a429959e58783da56d45a3af485a1166ce3638e95065bc85990b2c07e39b80261cd86de0b2a8b68c5829e56b96363cc44037fd8e7a009845e4b080b21cd812e50f84021a98a2215c91d24924a231448c4669d43f7141832e39e85220138ccea5b9ae648889a246985120b89f6a31187160c6c3f60c68dfe1d089b5268cd1615b880f0948dde1b0d1ae06c90dd1a8e1061639319141c506013462b20381de1cd45070cb8e7a39f802633395ee8b98eaa1d3849e1cf85069d9862a26d8dfe15f8d7234483629888fea45886a20bfa5ed1a8d272086921118acc4645e8b6238f46170b586dd167c58e1db43f71e3850a378804e57b91a63798c469d98d6635e831a200858e161825a69c92210c6c0260c68d720e69a750c6c026165831a1db941a0fd840230d87350c6c6a287842e30c684ae12d957d07cc04e351832e06788aa00f8aa20a0828a09ba28a9b782e207c8c0e18a91a228842e301388aa9b78d460cb87d6067861646986c26c8964a7d086461d0952aa508dee3798a7657b859e5fca52220e9c464b781860b894cd185c04e067874e288a81a9448c1237b90da13695a107cc03e8a28aa20cba0361f58a2a07c874e288a81a9448b1696e861507cca2a096804e0a2803e8a2826e0a0826a2a887d61dc91a61b09f421d0a94207c883239486de162933253d92ce4b741f328aa0360818736a5da09607c81b2aa18f3d185c1f206c93624d98a2e35641f3af094c105ac5061d1804e32f87163138b6a1f58b722db9bbe05a8dee508824a1cf971620c9a26312849e009926a39c825a098a4f64cb928e530abc288786161cd416b141874631387d6013832e1cf971620c9a262e98b6e2da8c4a479849e336a1aa37f8c0a5fca522399859a07c81ce297926a53c9c4605a8e322684e679488026345856e399825229d932e11785924b79b4a09f83a268c4e6749aa7be3998ddd07cc026166922209380aa29f81f216f811a4d651e71d185061f5857e3788de635f8a2231391a20cb825a3029422092a861468e2ba1d3a5123049a1aa064c132c6a30d288ccbe1c5804d18ac7d6013832e22a819e8d08de237b91a21d191e618a9be6819a81a30493ae08ea4f64ae92862888afe80852bb5a1846648451a30138c0e468971a7e59c422d1a7be3fb82614adcb561cca6f1240c02638d8e3a2708902305502740986361919c39409dc1219a9c1918fd0265cb974218f9725409d0265e3866a5e0502718d86465f14f174f493ce4f093ba3a88e32a004c5339ca0f1040d4260af8102a2049cf116a3a525be6f230549577a1a7bd22dc28e41146cb3ab880a7d792ba0d8447f998802639289563c88f1639e8e7611fa48e2ef90f625b8c5238e88b622389ce9b08b8257ea03e58c8b2e0b686ca6ce496f99880262558f222efa7562e3896e57e8512101a92a6b28251255cb8a2dd947e8324823538837e4b7469b1a6a96a310469b208869a17795a51a6d2f620892b61dc89564c1954e1a697da2198481255c8223ed8772277931209f837e0dd909e5d4902e409883e449a036219a2ea19e90fe54c95420e783a2034a4ee33c91664ff9c4611a8956ac952f71dc94aa527aafeae792d14adc78e38c93061a6878e538a03616a946549fe2627389fae1b7421f08792b649f80d64bd52730e892714adc21e4ad96bb03892095adcb022bfa4ad59fc37649e4a13284950159acaee6cf4fbb02b8fb93ecc3961288fb13eeddda3ee9daa70fa3665f2564f5b784ca5d856230dc932154edffa522535b203a7de1cd52cf538ab9e53c52736fc9b1e10d97453aece863ae8e89499dd261929aed496dc6e69a864a72e521ba97984d46bc10649c50df04192192b6cba62b6505784e988940bc1064a544d36cd84d261e4f7b24690d643790563dea74205aa1d92fdcbf669b50237fd8e9534ee41a34e92412acce322ac4107041928a4a4878e49a8aae27788c75c69261041c04e4a48ea204180261e3926a) (ReplayFast.packedGroup 6 0x2e091ad0edcdf615f851202280750accb2639e8e7237b8dea0ac859611585110acc0261d387461288a0684f8c8630583b631788ca57584690abcb0a2a789bd041d71a0ac810653d8f26077847a04192de0ab8ba62d1948a53c82aa0138796178944a1eeab8a451913a4f190329d883ce11945e3009880250b42af1dc92cd041c2b200a81de0419312556804e1a688960dd902d041c5e20ab837604188961a6804d0abc04e0ab837604142af80d82ad178d30e4b489de4c1889648285da013447b077971a3ed92de1bb94890c5c23609096f90b1c84a0e142b33ce8029046c35a00995b22f3896a0cd402b3d2869e3d583560b382d22c18f4a39281de009811a00aa91a07294323ab8f22178a2c2223aac20938e3e3a4873611a90f60eb411b2ab83163d583560b182d22c18f4a077804e3928f220098406a3990be3a48736046956a2808479046e8e600982b23c0847a22e811a2a1447b460917a24386be0cb807611e43173d583560b182d22c98b063d28e4a077802628a85ea2ab8f220c580f20138baa10186ca460917a243431728a8026259956a29483168a74aaf3ab8f4917aca2a0728eae178c02650ca91a00a8e4a3c8aac22238e3e3a4a2be1cd431704693a9077c1de0c542f733c9365077c1b23c985e20778c523d29af20bd81b217c921684385ea3bd42f706c827a3508e323cf912a449909a4079c2a4d882f617c8aad0bdc7720bd86e21cc867a3bd83a20134d4306c937d314c1b217881de3c98f3a3148d4209e937e3d7ce321dc93622cd844a4e04d4306c90464df93822779341314cf3a06c81de01395ce17690dd077cb560098bc27fa82ba83d8f866af8d420cb82820a381de0788c52009804e0f791de0b887422e38a0a056a28a2cb8d0a3734d432d582ba7fa8d425654c537fa862f013873a1cf851233392ee1cc862d178c5e2856804e1769289178cb5606c80263e1a15a4dd42f7048a1467f1a05a0bda2623e390f90c5c0260c5a15a2d58f8653c87723c9935653885e253d8ab2446912e7ee948a0b08fb1178c04e0098b560c58f863ce82721788c521758ef5178cf2653c8f5e09ca61e44a909a339831685694e22e68e7a6828d9638b8e62178827a70a8aba52d889a048a42d178d0466eea3210c5c3163ce827249a85e20134f5f3898e32520431753c94f63d793561dc8f260c582c25229fba44d90922aca15a538431753d8f5e4d594f22d587723c98fb25229fba44d90922ac94e28a5829239e83153ecd4f63a8877212e872639491764119fd209e94e298f8ed62ac8ae252d911aa47912eabe8ef21e6970e1b48f7b19785113d7d4f21dc8f267faa15a1e694e238c8b9a3d794f63f6911a44ba0fe5c694893d7c2ba3c994f23d7a91e3cea81e9664f5f0ae9f5e85694e252d8b3638c877231c94f62eaa0521124f577d78f493cfe6ee0134d430c48e7a013873a1cf9c4e2684bcb5e884425ca464b3508bc912ec72671043efa8084ba0fbaa5d12eea0212e98ca19291953aac40637d4ceb246a32e33a80ed314c11e3149b61399ce663aa9d221909ae93aac6721919a85399dbf668f864a6d64817205a06d0a5dd5a73c42870a58285365c28ea714d437c180052aacaaa4a24ca74b781b24a64c3b95e8d4130ddbca12e9b3130bcfa684e4b83092823e5354b637de8fb1016c05aa0b452b45784ea14a98392b0cf564b6488b51c886b1718271111c08a5378e860c1829d0e2e2e611198ce658838a139996a64884061cf80e66099932229996e2b0854264f874665698ee18c990271384565bfa366629444713a84e212d9dda72c80e679784460228746499444713a84e277688a678680e679784b672c8fca1d19e4e749863275e9c4e115980a21a9c5d0e2e2e6633996236e8ca6139992203988a665b993e30b888a2b0841e1d1995a63b8c660e284452b0d2ee1d1897926ad4424ef462f907918612eaa06465452b14a98ea18b98fd14ac66219298d1019d15e10784562b0806626a98067929c5a785852a77c4ac36b79ace6b0971e45f9a5126ac0661929cfe7459c1673a978a14ac53626a407722980e60fb8b62a7e84baa979936657873a01d866264aa41e14a9c4e5bd8ac2628842e26a99512b0c6a61158ac12d8c0e60fb88a663198ca60c864a19898aa907873a7138b622b086a662d4b6311598b50fbc4b613a83ed2c5c4da12b867260c49a35929b22191864aa6a44f71d184f624ac73ea1a44f73d28f3230244d3067831a3118e2e5628cbe46944c73d28f32502447b6f784c613d84d10fbdcae0fb9a622378be202288a67268c3a4bb847a907863271a9e6671091c687c447b2299c9a713892a5dc43ef2299c9a30e86621929c7a71a9c4e5dc892a2b09ca619f86a611e9c0a4148c6a10d817e0fb492b01b841e1159ca6702891a31a89aa3de85b232448bb00981ea7f985be2a188ba2a044c761e994613198bd206c15614446a30398bad100ce7a1a88f32100857615f97851a8ce7a37c857e1448e7a)) (q (ReplayFast.packedGroup 6 0xa82a201984ae81e828a9efa02e2a58595019c4ae81e828a2e9a7be80b8a9611f80263538cf20e7806693b8e262d191c61e5a16a1448746057965a6ef439f009839d019e7be80ba07a0a2912a0e9911a41f827a2e98a9600992de4d594b60a98b3e16082522d180d2580879683782ee52286e20ff8e525d7a1927e5806638e91a634b44af11f82e612ba04a353a4ee44a909a20844af9ef87722089752449a61e2d6827233684ae93b8d4d12be096881802629c9f82988890e1d68df6046a1f2101859d0a8c1de007847e9ef802a1dc8f2606c847a09e832e0a884d288182e64dd8b9a12b9752449a6ee2d68272336a09629ca6a23d78df635e8119134c4d214ac8a603991c5134c5aa3c981de007802a06c847a0a8832e9ef802614a851259284d22b18a722e8a622433826202a950608045ab3c981de007802a06c847a0a6828a2a582a29ef8597009815e6ef8bbe3d28a729888276098452b2a58f26077801e00a81b211ea7be00985961d1815e14a9bbe19184da563459700a8e2600781de3c981b211e832e0a8802679d8dce9bf91c62d18a969ef85124698a0e26c82c63cea622098874254187aaa50452b2a580261cf815e57c9bbd057ccd205798f50a8c1b211e832e9ef80260a88e260b9828a0a68b46471879614aa16a144873e20c91550e7cb421e585290a8c1b211e847e09e8d4e2e7a4ee44a909a12b93760a6828a449901e0e9911a41fa7be00987724a6870219e839e14a93622cf858209480d283782ee4d082a21c88e521b4929d160c02606195f61c28d5914ac1268258b42094a04641b846a067881a59d44af464929911ec47e812847a81e8d4e93b937644a909aaed8ca511fcd4253c447b389a9220b9da1606c82b34dd8e324df424b02083dd090c15e6ef41f32ee8e55046c2628e08259041c252a02825901dc5ce46b402b00781de00a8ef69ef810601392ee0468e5e01d81f296c8dee6c6a64e09641f301385d609c40770468eae01d802a077804e4bb810600985121d1849e2d88d22317886ea5d808e97f82d6840411b00a801e077804e4bb8ef60e8a7be0418f4a58a811a144874e141a2ba29c8eaa988411b04181de007a7be3d2962a01d802a0098dee098825a541807e3fb80aa352a34e07c826a3428d02597919a21b9dee1fd99ca1b7407700a801e077804e4bb8ef60e8832e9ef81060098e7a6c3869639d80763d2962a0468c0237ba622098928e16095063fb969a288411b01390ae1448c82988a81901dce6a00a801e077804e4bb8ef60e8832e9ef81060098f3a3abaab22019bb69c284d2141847e881a85900ac07639e801e3bda04a353804e03983a2173869653c8c0233c802901de922077801e3bd804e0e8807604685ce5388e32690827e329411b17394f100ac1de00a9bee11384326df9b121a9886d01dc1de007a7be812804e3bd81063c9860e343955253ba46601d87461cf856e15f852a21ba74e49f99ee31c40773438075041c01e3bd99ee0078ef651285a6013409713684ae60c40671b48b122c7a06500ae32239e8e65007c04e00787421cf873a025824204181de39e8e8239c802a0ac80660cb89a271383ee37b8b81019c06637b833614282e66c886460929529019c206009851271383ee881808a3c18dde2829819007e25e0d8804e09081de009801e0a78d1e557a4660cd876e2ea94062f888aa1fa8819007dfe60b38b268978362013809608181065c68e7a0ac802a00781f6019a0ae129811a3788a1681f8b8a22aa961046c5127138b81019c02a04181de5c683627f982ce02582060ac801e07d8b12013824239e8bc237b8dea27d8a560199bbe0228511019c736019874616540670469c4e229845601985e211e827e17a447b16b85da4af411b5c58e6608c883216b85e2917827e4af40970138242077802a04182b25c68f3a40b811a1cd88661078e7a009a09611e87461cf95561298cc60d8887a5578bde281832e04488ce025806613a85ea178827e16a8e325be995633a993916ad2ca16a92e5178d52633c85e117ac4ea61098525b2984660b984a151a365019c06648645e351a85aa53a447b00a8106077971a1cda096090811a8ba88663a08e722f0802611e85e20cb85ea0a7943256c8aa21d08bee16845eb044808a0988dee14445e3090811a04181de5c6873600a802646e96020988dee165c076144447b00991fe2dc9755046c02600781ae50c873e046424300a8f3a225902e2e98106077971a3a0802a0ac8e7aa48802639c95da01387962a58bc281991c62258736090851237b82c654a874a08c98dd090cba601387962a582420b18511090ca2a2e9804e1e580263ad874a0908cde14488b2236431780fa206a5342430c582360909ada5b342b304182b24d643b781887461288d266d142b304187220418e7a39c802a3ce804e2008bc2009a1eea45a03250b85be2c48b260ac83b6378847a1d38746281a13e321967a05aa81911ec80288c8596115845ea508832) (ReplayFast.packedGroup 6 0x26cdfa6d240770079ffa01d852a026801e1cea86a043878e07e86c2175804e42f8022937874616741fb1e3804e42f802293787468788e16856a6de812801e13185da502410f01d809a043a1e26d9410f0079ff9026c076026804e14a82421cb810e01d8e6e1c98b5600782be0b282fe0cb81fa103830a2c296be0c682e231fa5a618ba2e621e83fa8be922107ecbc22ee956207e430b090872e0af832e0bf80760b2852a0438e6e1c98b56007840e81990c257b9222aa9a0be84b8d7607e42bf090872e043807614a84160af82fb8128c010afc2be090872e14a810e43842bf090872e14a87262d5801e0be8312a6e82be68a90c23bd42fb01d82420078e0237c8e6e2d582fa0c244170078bc22ef867a4aa44031b39c910c2c01e453833681e8b6e23d9666a03410f01d824239b872e2d5802600784164cf810ea5b8582013a04a8569a0a3f185966778df235c914e0cd84022db8309165c01e0fe8f32674440300784028b9458301d809b14a8099100c402094410f01d852a043809b315809a013410f0438b5600984164cf807609087261cb801e013a04a856a3c6300a4661608596a1a4583682881e1db84a60558251043c02609080f6043932e105a46a14a87264ed82fa0488076abe8b564cf8e6e1cb801e013a04a856a476682914e91983363f18b6e2cb8582a1aa12e1cf8786a924583007881e1db84f216083a26d293169724583207801e160a5ca6f5988e6fe9b1e1ea899626a45835a785926eb9b061569991105c076090832e0098b563e182fe0b2852a99887261cb804e105881e007aa660949b1a48893165a996a22c89c95105c04e0bf807614aa6620078bbea1a8eae1cf826214482e226d8c01090c24200787ed090c01e7fe807600985e28569a0a0138b56abc852a365a4de3e188861059426090881e1cfa6c23f18511105cd96937a15a221801e6a7a1468129b4a84c85920e885826dc424317a807600985e20138b56abc852a365a4de3e1888600782429bc84161a1882e6c3931d1a1c01e6e283a23bd424301385e236580262d5807614aa4de221801e6d2a6f20e8858257995e20908a2117ac04e01d852a1788d96937888600782966d283a26db885a1ba95390a5c01e0a545e3007852a40d878e1788b56007852a17a90c66a7867b1b085d7175804d17acb5600785ea0c7d6820c745eb013829217a82921e385e22d5801e9bc852a1cf970e8e993967219b4aaeca2e517ac07614a83be2d5801e1448c4672145e31788b5684445e3013852a1e390e1165c73e14440771e38075141c6d614186721909c19141da561919a4908ade1a3729e1101dc01e3a3852a01380764bb83fe713905501dc01e2d580760a0a8a2013801e08aa2e608a859601d804e14a9b4a0e885e22de8b7e14145e3013852a1659b4a0e885ea08a801e01d828e0a0832e0098e8a0bf85121cfa066557906e17845eb08a90ae013422b2d5801e17a822a18acb0e5af45eb0078b1a3a1422b8a5859608aa52214a9b4a01d828e0a0832e01385ea303964a38c862a169969d18ac32e009862a06a94f117ac04e009873e819849e55797ce178422b16580760a382820cb804e0078e8e009960e73396120bf85ea5d1988e08a95ee1cfa066557906e1b045eb007804e136a471174e2e601345972d5801ea1f40770138b56009801e16580764cfa04a174a876aa683fa39945d3165804e0078c0a01d8b56009933e3a3885e58b97161cf89a101dc01e302852a2d590e2a1d9b4a1748075165c73a7fa801ea1a804e14a85961b085e258e85d220c93c5178c6c2175c5d26d245972d5801e14a804e1cea86a7fa85961d1a2963a3a04a1679b4a0e885d61768022a2845db6d283a244288d21648c35175e52222a8622008a67e44285926eb9bd220e8e3228445ab54087be4d7459f00795ed165c01e3cca04a06783fa6fe9e5e19c9aed160c6fe1ba948914ac01e849873280a87320078cae00987325718292007a7b2391801e4ad8732160a70214a45833948e460078e8a9e7a6de127851114ac7320ffc01e3a2439fa3f8f3106ac1b2ac89381003c00e007839e4e38ed1069c1a600281a9003c72a00788721f4800d0a8c082398400f14a83fe00382a2020801e21c81fe1fa8bde3648fa914ac00e0a8808207f801e04aa1ce1fa8f46007888621c839e2a293863308685003c01e0e78ed207f801e003872a2f5415f13984e25bd400f003801e21c846e1f481fe00784a9003c01e87383fe0078872134825207f839ea8b911614a8cc237d95120038686057452b0ff801e21c84d207f856a33491163d18a1d134c1fe1f38a0512bcf0e36943ff007839e2eb43a77708dbe77442a30a8839f1f5801e87342a30078ed1077dc1e37d401f1e3801d057c23e0ba920900ace36a48401f01381de007a7be00a80263c982a212b8a9681e8ba6019a35a057852a14491a67da8b4679d8a0e29c9f829888f3a09880aa541820201090ce0ff91ca58ba941057cf26077801e)))) (q (q (q (ReplayFast.packedGroup 6 0x13807600a85124a791a601091d605a83a9010c02a46982e2144832e7da809a0109245026c02a144801eaec404300a85120b891a60cb9f6a4a7878e0268026007871611e83363be971a864941a010a7be2b389b6046447b009801e30fa1aa8f2941d026c022007809a30f92a10ead64a2c58662a6a433700883661bb85290c8c37628f43132469ca906cdf2a016c14e016406700a8511008c04e13380221428321008c022013802a007a9e269a4023013802203984cd008c06613d827a013802a00795ee0c483aa00883365c68baa495406713d827a01d804e1e3802a00795ee34383362ea847a06c806513dc32201344df007859d0c4c02a007831105ad6c63118169133c02a00795ee01344c3009a7be75c84cd05ac16a9c644a301d87350fdce022719aba53143b7001864a3e28e320fd43ab0f783210d1c4624fa432300783890c4d25a12d897900ac02a01340cb05280c90a5ce5227441ab9069241043c5420d388324cd40cb01a9ac5031c1fe68b402b04381aa0c48c4632f8cda00a878e1cf80ca1d1827a039802600780760ea80c6539816a0d1a03e0c89b2a0a5aa3a20c8f150eac10e06a831232f8fc600a878e0cb873e477887a988a7bd0d1c10e06a831201d8cbe3f18c4600a80e6009801e5398472119816a349a6229844323311802659780769d98fc6039801e6d2809a17585a6173926a5a78a7298880c609881be539959201fa34e6b241ab032878e007810e039a2e601d873e455802a20e8f3206a832e37c8e0210183629ef94f22998a724d597f2a06834e33c95b906acc7e13790ad00ac02a032c01e24a402b04380e6007914e1d1802a06a8cbe3f1a7661d389b60c894a6136810e039874e9d98cbe3f1884a0079bd638b80ca6fc8346667432300a84da04381aa1e38c4632f8fc62ea874e9d9914e212a77a38d838245381aa043a7661d38cbe3f189b60399a362129a3238b802a0079a3a032834665c41ab453874604380e61e3801e8b981aa4fd83220e0c076948827e0d9d2de4c48f2e4c343231d3801e04380e68b9878e0098e3a38d9fbe3cc9582334402b04380e600a914e1d185961e383221cf915620d874e60a80260078f3201d92de37c827e9489fbe2e9966e35c8cd10c8d82a55f8cbe3f1873e1d3884a01da9720e0987100ac74604380e600a81ab2b4915100ac3a2453810e039878e0078cbe3118fc69d98e2e1d1873e1d3884a2ea8ace26d94ba165a77a6d2802a9488dfe130a37214a81aa60d982e1a3984106ac076190827e63588364b7410f1e3810d05ac02600783aa2d1896d043c7461cf801ea1a804e1288e8a043816a06a8f32394872237c8e865a49ce105ac10e00784a2174410f0078e8a128873e013a86a01d874e1d1802605a8f3213d948606796120cb9e768819556043960e1cd8ace26d92fe88a8a3a345a2aa557410f0078e8a128804e39487220ed810d05accbe0078e8a128873e013a86a01d87460c88c4a471816a129a20630281aa5a787221699b4905ac73e0c88c4a4718d0a128801ea1a80761d3874605a83663a18c122ca8b0e3948b8ea0681aa677ab0635f8c0a37f9fe698495ea20343671cf801e01d874e2bd8afa2c1a512a0699de35f8dfe57a83650c8ccbe01387461d3a13e009801e1c5965e2ea8e865af9ece2be832226daa29128c01e128ab0a1cf9fe5128c7461d3a13e01384a2009801e32f8c4e3438e0e480a8a617644a31cf804e007a86a007915a007880e1018df23cc838906ac73e007a86a14a839e01387461d3a13e01d80263a2a8a61cd81aa128969e1418cc65828cca5978c163a194de7b3a2062ea91c25c58e665fc879e33c85a9141c73e01380261d1874e84f839e007a8a601d8e8a1cd81aa128850632f8df1141c01e009965e30584a63a191b67b391c266844a312885d906ac73e007a86a14a839e01d874e1d1862e14181aa37c8dfea489716342a52220d816a4b785ea09f8e863048b0e2e3a81a2568a5e1789c45141c62e2f78bda1cf801ea1a852a01380761d38746334969e129802e055841a141a2065378b1a7ef45075c585061a3855a15799c118bcc1a1cf804e10189fa0e78db2007a86a14a80761d181aaa489716141a52220d868e4b7827e6a0904a65d45eb127873e007a86aa48a52201d87465c588364b7827e0e7804e1d38b4e9449c4625685e23448d7ea169a123428efd178c01e37c8dfe3368d0a28aa08e5fc45db5bc965e8a88c1506ac73e00781aa167eb0a7f941ab007873ea1a804e06a80760078e8a1cd859e11aa7be0499c4611f80d20cb827a14a80264b78b3e8378fa258b8c9e455882232f8b46537a64a597459f281845e203459700798ee623864261645830a7a966023a98514aeafe52244c7292902d105d5024b994be53694ea5238bb20368b3e2398a8e3e7440f1dd878253694ca42994bd0fec7761e094e90c6c7e22eb431331194850c2c406ada42bf15ca38d090cb4698641fb5b09ef9043c01e3bd82e60e89c01) (ReplayFast.packedGroup 6 0x762805220c834e0ad934a4438b4a0a19ff62b541df37d801e01780b2089a38e15c8bad017c01e0179d9e05dc2261838ed1018c01e8cc8ed1017c01e70c801e770805e5ef8062678824e6458bae07786fa76c40633098db2412400b14f817617f800a7b79009017c42e007822601783862428062767801e06e9f263b440630078db20818d06770405f007806201783810e1c01e028822636c820603a8f7e42c9dc23418fce0e0dd9e1839b9d089c01e0898ed10c2c83276242270078db208182260e197be770830a11583de70c430b00783865ef82262eb81ba11b83ee678825629d9a227c9830a0e043ef1018a0637d971a2998c810e1c01e0898bae36c8206116846270c9dc20d5aa5667884060938df50d5c01e12f42270078bae6458db207f82265ef845a1189c3277091326788cfa12f8355089c01e0ec822610781ba36c82060fb86064028f66770838632643ef007822606e8db208183ee74f84567709c323419d9e8259f250fbc01e0ec841e36c8702770838603b43df0079dc234188a67674387007890a24688d676743837678bc677443570078db2081841e181900a3d9822606ea0963bb9d9e0d58dea0939dc277497be246abc50d5c01e6459db226394ae2449dc106ec01e3b4801e0e387de478809231683c62eaa18235881ba04980fa50d851d06ec01e26082061f7991606e80063e28f76ab391e20248c5a0f1841e2eb8a7276c97be86e8c827709c32247a1d90cec01e7d3417b05e8f710cbc42a1a290590c8c01e1de8e3276e41a70d381a50b8c01e0b8a2f10c5d1de09642fb01987150b9c01e3118cce1438cbe87387150b8c4d613898790b2d4369b742af2c382ad090c4b2483420f4e9958651385a64f2417300780ae21d8139033d4260bf80cd00fcf323ab815a0e78f323928f1215e8cc600f94de0078ed23cc8e4a02b88a63a2844660f83f9056c01e2eb413f0078876915413b1e094f104bc01e6da410b0078339039d49253c4097007887501dd23e4ac4067007a1cd013c01e3b44043007860100ac01e0cc40239488389007c78e013802a008801e6b985b27be402b1e38096010806601383de02080e62298d46008802a0078076448a8a60d98382a619c460428592184891a036891640b8a726b4410b010804e2298d4600a88ad025c042019804e0398c4e009801e3c6873a5b4a989019c04e01080e604284de01d809602280660078df2229ab0a471835a0a7a2d6163a7a9025c0420398095019c10a2f0807600780420198df23809c4e0398a6629c825207181ae04b809702584dd04bc04223787f20cb8f062f684ce3ab8dad042c04200a878e039810a229812d042d8ca12da9fd025c042039802a1ce83ed019c04203983fd010c78e0138042056802200aa07a0e08096a6a40431e3804e00a80420b88139010c0660138742008815a010802aa50883a58b40670198cb63a7802205680760d98f320138042336810a0078e529ef847e0988ede29ca5226a8871504ec04e00a91a6008815a01d8066013832e3cc810a7da8b8e0b1813e3f191c6881897e04e8a66098413f019810a26d826204ec0769ef80430198cda09e815a01080222f0832e04e886201d88021d08f320839f6a2e3813e2c18b462d3a5228819c4605c8ace219831505cc95a0088f325fc897e823a2ea131413f01088621fe820e200813e05c8359083c01e18a4173008815a2f0810a598922104fc04221880220568f3201d83661d08bc2013810a009801e2c48b260d5ab0a0b18c0236a894e98889b6711902e03683225fa820e5c2413b1e3801e7f98b062ca8066010a30e2f0832e2c49f6a7faa7ca013815a008802a0d98f3214a8716ac288660b2902e5a7a9420dd87ba53d411b01f8241042c2fa056878e0cb810a010a97e0bf827a034802200a8026007804e0d98f32046812603e872214491a6711852a7da8b3e8378fa2327813a2198d0a29c9f8211f9c0e37f9c2a58c89c2948413b00880420be82fe056878e0d9811a1c8852a0aa810a0499c4600a804e46985120cba97e09e80d21b897f2300838662b91c6948411b1e380220568f3201382fa0cb810a010a97e00a84a2394971a14491a60468c020e1964a04bd1c60b9411b0cb807e0bf80260078a72988817202aa34e04e86828818e860b28119042c04204281fe0bea97e00a832e46985121f59f6a01f82fe1ca813e04ba5eea2d89022b2410b0be8042a5f807e0bf815a00a84c29ef832e2f0908e1449f6a042804e336802200983663cc902e2d3837653d94f23a88ede94888da29a86810bec47a00a851201391a60be447b11e802a144a04a1f5447b013802a11e8b16a6a815a008a9220e0447b00a964a013415b2ef8042008802a0078076392a8fe218804e3aba10611e80660cb82e22e3a23aa5ba7be4c2ab4e954811a0568259133cb8e47e89f2096447b00a85122ef82fa0138022a3f873a00a89a10ead7de26597ed0cdd6722f2416b5e9979a26596dd026ca4e09c4043)) (q (ReplayFast.packedGroup 6 0x78b851b4c01e3c7424700782451b3c01ea9046cb007aa2d1b0c01e6e9435f007835d1afc01e2fe469f007a9a51a6c01ea444697007919d13bc01e13b468f007a7b91a2c01e9c546870078e291a0c01e9a7467b007a665198c01e8f346430078bf518bc01e9554517007851518ac01e9274613007a455180c01e91445ff007959917ec01e46245eb0079b5d178c01e8bf45d7007a2a5174c01e43945cf0079de116cc01e7b045ab00790ed169c01e503459f0079895165c01e6bf456b0079911158c01e70b455f0079b99156c01e76e454b0079905151c01e76945330079909147c01e74c450f0079da9142c01e5ec45070079cd113dc01e70944df00799d9134c01e76844cf0079db5132c01e5f044c70079dc5130c01e64644bf0079ba912cc01e6e844a3007986d11fc01e6e4447b0079b8d10dc01e5cb44330079cd510bc01e65e442b0079aa90cfc01e0cf43ff0079dad0fcc01e74e43ef0079d450f7c01e64343d700796e10e9c01e6e5439300797b50e1c01e5d343830079d350dec01e66d433b00799e90ccc01e662432f00787690c2c01e1d742b700797650a8c01e63c42870079791099c01e74b423b0079921089c01e76f42170079dcd07fc01e07f87d21ca84a9084c4e213a8001077c01e13a991106ec01e2fd82e66da41a3ae58271062c01e1d94183007850d052c01e0624137007989d03bccbe1c540ab6029e4e10d9c5d029d93e1329c9d027c01e0cc833e2dba8d5020c01e3ce8189018c80a5f4405f0078eeead940030079a22003801e0009dd2688808220c9d8a017858670c858e67884be3c38f4a39e8db27759dc23089049017c01e6888082018805e12f8e7a775801eac387320398e320de4083018805e49a4063007808200780620009dd20568c327dc97bd020c22267840630079625000c1360078082000805e0278062152853215195ca6789c8a1349d89018c01e02780ee76c8dc634c805e01880a5027c0ee34c8df5018c01e03b9db2371808202a804e017923a11684560fc97be74f8062770408300780ee76c80aa70c8dc604d80825ef89ba0c2801e02780ee76c9c32371813614f8d32017815a15d80a5027c01e70c813603b9db202a99e206e814a64540830079c3204d809e14f80ee76c8dc6000804e34c805e02084627708df674f925e0689d8a077818267841df00785762eb41a314f882a0cb413700780ee589409f00780ee76c809e08e9915027c01e03b9db237180aa34c805e37d9239000c01e03b9db2645823600780020279c31000c01e64580ee76c80aa371853e17f900a401938a3d69462000a99d027c01e02781fe03b9db20138d320178dc62eb856e0298546762a73a12f8df649b40a737d925d027c01e64580ee76c80aa0138d3201799e205289da08580a670c81365ef8dc615281a2a8d809d04dc38e020845a07740ef00780ee5ef80aa017823e48d801e02a80ee04d82265ef823e084422700797be08f805e12f9269084c04e34c845677083a670c853e5868d0605f9d9e400809231687ea17f4137007813503bc01e03b81370039a2103bc01e2eb801e02a804e04d99160899c3231b82660a199e29dc82120528fd63d680ed0a1c01e02084629379dd601783d675c893e24d82fe7679ab22b582322aa4227007804e645808202a8d32017968a5a3845a02c98b29288b52242893677083a67678c268de90b240595c267884f20ad8225099c01e04d99160a18fd63d68266678821205280ed099c01e04d99160a1817e400853e74f80aa34c8266762882a0e985f9099c01e01782650a1c01e14f8c6e74f80aa01794128dd9d8a678826715d84be08c925104dc01e0139dc23198136118845a74f9c320999dd62af90d205f94124189d8a1d49cd9099c2a20134183007804e5598fe242c8abe3989dd504dd55201340ef007804e05b800601b89828cc9d9d02ac01e02a9d3e1139dc102ac01e013833a5ef8346007804e02a99e264582120ce97be03b8d320178bda77083a62f49c3262c872627340ef107955102ac01e03b804e007805e107808275c80aa04d8b525a2968e2eb84f20ad82260609c31089c56ea7341df099922d029c0a6158a7fd06ec0a6158a825066c01e7a9418310c9dc1017c01e01781b903bdf4e5ef4063528891e03b8c9a1bd8f69017c01e013806270c805e2eb817731e85727a290f295e40630078bae0079dc2007806267895663f78f9a14e80a60178206645814a0f6819a275834e762857a3698f0e6884063007805e081817609397be2eb8062077a14a49d84062809e8a3189dc27629c321148832028853606041df00781bb0e9805e09c41770079db20179dc23768271018c01e688405f0188176095817601782267088df505dc01e05d9d9e01897be0898a76770891a11493d905dc01e05d406300782263b480823f2801e017822602c8ed202080629388411018c01e0178392077822629d80b23b4a92e9f1808206e8062767824e6789a220038bae15a848e) (ReplayFast.packedGroup 6 0xbfa985083c20e041825e1a187120099606041839e5bc81324de439f003810600986865819dee62240e30039b4a0d99c4616480e20259a165f8430b0039b4a0d99c4616480e21c197990b1c6be0108181097c04293742430038eb904cc00e7fb96b6622410700e80260418d7204c87221cc825e37982424de991e0b18462060802a15f848e01f97f603142c70c282c611a430b003824200985020eb879200aa7be2f3858e16f4243359839e0908c4e35182f9090c00e04d846a02b858616289fa1e08776062830a0908eb24da8a110e7c24a04d81730038171097c04e04c846238080260418d6635f825e0e783b25978e862d383fa3878a7d0fec51615f82510e7c00e097a8a604c84561188e0204187321c88d7e148803a22991c61eaa9861e087760fe92e6105827e49a8a72103425f0418d723598c56403839a38486861a8857a1d841330418132097846615c8511097c10635c80263a281320e7989299b825d0e7ce8a35f803a42a92321a8915a8dc846d04cc0260418d723598e8a379abb257f839a38481320b982fb812871504cc13211982c715c8181041c1060098df282c8e8aaec8efa0b18ba62d1991e62487961768cbe06042c737c81063a2abb21979a0a0be825f0cf848a1db4133140832d041cdf2097810639f80262bfa2a204c937a0cf8b7684f848a1878182111802904cc0660038131097c00e0098e46393960659e813305c86ce5008135041cdf20098e868c3810604c880212291da1d2413337c82e600a4107041813237c8e860b9a30e5c1806622a87169b7918e32f8ba61e591a60b1413304c83ae083413337c8e86174a6de2fca30e9c6970637f8132115820f122818104cc02604ca73e16941331cc872211a833e2daab1200a9c0e2cba80a24c8a6604c410737c8e8638485d29b7403b3928f3a00e8e863a581069c1859a91941073ce803a392825e3a1a8922efa98a35a8d76a5a8eae82e820e0cb8106320901a055a382080846a0308a6e2cb41072ef8e4a00e825e9cc8f3aa24a98a35a8d76a5a85661a68252041887e00a420f009a1e219d820d097c00e3ce87be0978c3e1cd425fa1e8f3a097a3ee37c8ea62e5425f00387d21efa6ca0098d7a8e7825e6c6804e3928f3a9ec829209e8d7635a8bbe33682e63798a9a1c68262a358f8e2528786377928a489922e4599229097cf3a1f48d6a357803a39287be013a30e0e6868e02b8026a0aa6ca13e839e09747d300e8f3a39280424e647bf00ea1111e4c2623798159083c752083425f00393c604fc77a4fe403ba5a800e00e8f3a04fa97639f80962d58b469ef825e00aa20680f8202094811a118a96609b85cd04ec00e4a887361ef408354b95164c3954aa30953d00ecb4e2d18f3a3928eae84bab4e34c8082003806600e94c209eaaad020c00e04e80810c6c7920c64747581831a597458300392a10e7ca9e2fc936e43041ff003a3a107ee25e21e9576615874505dcbea301403f019803d033c26a160403f025800e53c800e0338f263cc803eaa68e4a2ef839e02b81fa30f880a84b87361598782013815a0ec83465c1a57a05d41fb0038f323c9803e807417715ea25a7ac8ba623d403f0039fde00f8b462d380ae21394f207e9a163fd862e3b09e0640e9e0100fc00e3cc8b4e29e8f26392a12e36081fe0038f322d38a7a3928f2684b8d8e3608eae0e7a9d600f87d6305817684f87520564177003a7ae3cc8b4e29e8f26392a12e363803e1f58a022758b46a75a71a16987d20038b462d38f264f580ae05d884e53c8ff63b0993678399fa0f69c491f4c00e3c98f32a5b8c3e1f447d70038f263cca96e30f8e8a31587d39e7800e3c98f32392a12e30f839eaa9a8f26c3403f0038f263cc8e4a84b8c3e3ab8b560e7873639f803e056804e0ec8e2107fc00e3cc8f263468c4607fabb11a4cb760cf4567003a7bd033c00e3c98f3239280ce8d443d300394f1033c00e1c9aab61ccaaa63c99ae60f48e4a84b8d3207f8e7e0e7880692d8eae389879a1b8a15a68294e223d8da21a480ce0cb820f99b8f79033c00e1c9aab61ccaaa63c99ae60f4839e1e6a9d611d8566083818612580ce00e469300380ae3fe8ffe32790322b9869218e8ab63b194f11e9d39e46441ff0038f263928e862d594de6ab80ae21394e200380ae2138e4a3c986e288ea12e30fa7be05caab61e9803a7f7827a4b794b630e82aa03498ad003c00e89ca8fa99087d607f804d1d5c76e0cf401f00787550c6c01e0c647cf00790251efc01e1f647ab0078fb91e7c01e59a478f0078aed18fc01e18f477300789551d8c01e1d844fb00784f90c3c01e0c3461b0078619196c01e196451b00785191dbc01e323476b007aab91d9c01e22f41ef00781ed1d7c01e886475b007abf91d3c01e60f474b00795711d1c01e4734743007954512ac01e12a473f0078e991cec01e4b5472f0078e051cac01e94e443f007843d1c2c01e618470300798811bfc01e5df46df007969502bc01e02b46d7))) (q (q (ReplayFast.packedGroup 6 0xa6806632f8caa067a5329438d1a9b7abb216f8e4a3a48b0604b9e661228351071c2c60948156009802a187805209b876902ec1c6094802600a82c605580ba50d942607e8582998a6ea47d40bb00680be02e86da7a0858107ec2520b18156071802600a9426160a7ca159804e09482622998dee3208295071c252009802a2968062098861e17488061f1868650a81c650c81fa010813e37b804d201c2c6180880632a83361d3480700a802618782520559426174804e1b2e6ea1da468729987c605582020088dee1b286851f1c15a0608dee4e4461f09480ba7a0803200685aa00a4253094861d12fc84612f47a38a0856e187cdde01843c304d83c20e245631e880610bdc2f6158461b1878ce218647a31d383764ab46f758f86810fcd6221d34383147838224483f119ee6164df42f719e836e0bd937d19ed30e33c92f9158c68233c83d1134c4ca134891a13144f70e184f62468561007c94a00782c9182ca760b242671338842758421f046946d018c06208782de159421f4828266182867a01892924989296277821e4a246e7013a536060426719e8062485860a49887a24a486e600e82661cc87ad099c77a09988066c9462b00e803d182c60a19e80624a49216159877a411872609e82924a29b424a5862a204860118ac67a1828062159917641182924a4877a485827a4a29b424a5803a09c87262d5862a02c806636792823eb8ce20b28a523b6462b1c98e521ffa55d182c67a4a48f3620a842300e8271018c67a00a882e1a7826e09e880a01188c63f4920a1bd860a19f92929b4a1421de80623829289018c69e09b84222028bc22e9829a2d1862a1f1806120bc8c64a49296174917120ad2923cb9295208c8ee0b244473398445207c57e060410f37d8406056400f003810d0d0c00e0d0452b00385290fdc00e0fd481b0038ac1203c00e58b45ef00385ed1fbc00e3c547eb003922116ec00e16e47e300388c11f7c00e48747db0038f41109c00e109459300385911f5c00e6d247d30039f511ecc00e96647af003a5e91eac00e5a74797003a5a11e4c00e3fd478700397f11ddc00e5114773003a5210d9c00e0d9476f003a6091a2c00e1a2476300394391d6c00e440474f00393c51d0c00e46c473700391a91b0c00e1cd46a3003948d1a3c00e4d3468300394c119ec00e49a467700394d119bc00e538465f00394d9190c00e53e463f00394c918bc00e4f3461f00392d9186c00e4b945db00392dd16fc00e3d245b70039451166c00e512458f0039355162c00e4d44517003935d144c00e20744ff0039455123c00e53f443f00394f5104c00e522440b10784fe43043e71a09e410c2c8a6013421f0038771039cb4ea014083003803a0b780e60db937e51c955a02085b64fe40838ba8066825953e354808104ec00e0d9a522a728529037c0ae1d64077003802200e827a04e830a810813e01d840a1c6830e0394077003920608790660f980de1eb9b4a6a48075102c00ea3a82ca102841202b85920398ebe5f844131d69346604871219aa54e5d1440b00397f2549981238c952d037c2ca03796b904fc00e1d0813a0c2843e810802200e827a3a2841237c8cda1c4a54e04f943e1028769104c31a355804e380a54e299a5f10c2cb4e090413b008803a682830a1c6a6de92a8bf204e8412ac18dae4744413998a03e9b78bf2104871a92a8cda09ea04204fc00e0b29222430875a04f8f1504ec30a31181390c2e662013413b003a5ee9989a0a008a03e009827a38fa71a5978bf23ac8762104879a0cf8b922eaa1fe04e9b469ef413b003873604e92a251e800e00e9eda0c2920608783e62f980e5058c0521258161048c1220b244471df8001105d166a1b8db6248440f2da833d0fec94a0b2412b04a82c90efe1520b243af936804d0e8c75a37b801d018c80a19e9af6018439f0569ce6060439ba468eae202869e66b8e1a16c42fb0038db23d281490b2c00e52d83a254683be52582ca0be92f10b2c00e52d85d254383ae51685c609c82ca422837e54542cb003839e49e83a254683be5258e4252d83ae516839a4d882ca44b99aa8ba95090e7c00e0e743bf00394b60e8839a5c693610ebc00e52d83a20e693629f788024bca23259f43a300394b63ab83a2215a70631043a300e945a003886a52d439f0dd94b50e6e65e54682ca54582fa52587261ec833e00a9fd22e4827a2f9950d0bed516277a15a54342cb0039c45097c996083c91a15a413314289960f54107009879e0b28641038c39a1694023003803a041820e038860e4bb83be2b68d0e1d38021038c20e04180e204c81ee0138cbe31182f904cc13602b86c219a866e1389829038c20e03882e601340e3013800e04180260388d0a340965e6229dee18696f204c40e30838136041825e00e839e3a194de2d5811a97680e10e7c00e04d8e8a097803a2c08fa6090a2960bf9b4a18b859218f83a21149bc5097c0262d3804e0b98e86090a8a67fb8e468a5967a92a8e8a) (ReplayFast.packedGroup 6 0x2583d21e08f263a1902206084963a584fa019804603f8ba69f3828a58080321f5404700f80ae02583d21e080fe0398f2697d91d229d831a44794e60498045052c5ba1f540ff47a80363cb91f1039c03e3c9802101ac03e3c9806a1cca0e27fe80229e7406b159804e16383660a9803e02b8f2601aa896a248722ac082ca2d18472aeca71a1dc80d204480e606e827e1cf878616498ae19386266d4406b0818f2600f8022107858e36c80ae14a814a01a811203e817101ac51203f806905cc04e0608026093815637faa46207840614487121c2414b08181821078db211a802214480fe01a904e8ac8c8101ad98e67c981e30a84d601a83c904fc846089411b0cd844e6de843a5ce410f5ff891678340ff1ed876213f40f700a807e16a40f314b81761c58cbe16940ef2148381037e9860b240cf2ef80dd02ec5be05240b725382c901dc0b600080ee02e80760b284ea083853101dc0ce09880ce29d827202d80020568252101807502ec30a02dc0b61d9818102dc0b602e801e312948502ec0b632a80b605280ba1b585fe16f80df3ab89b502ec19e02dc0ce02d80de29d80ba0b280ae04d9f260e840df095840637f40b70338dee007806602d40cf018823e09183d603b84da12d800210d82b65008caa02ec9b237b8a6a03782c901dcdba37284c5002c07637b800237a804e02e800a018823e01882320f5400b36c820629c8a767c982ca13d84d203383d6142813201b8009033c0a214f9f5a51840bb01d8dee013800237a81de02e82ca03b891a0338a7213a9f2614c40ef13a83d5033c23e01840bb00081de3078db22428a76018830a02e8c6a32490d2435817e42d80ce16b90b9033c50a0f58cf613240bb0e1822e1674077098807502dc2560438c4a03b4077091806100ccb462a58f8e38d95fe37f8c7657489424ca9ac9006c04600a801a01d80f2046803216f8e4a01980ce3a4403303c804600a801a01f80324bb85aa013826e06e403300c80763ce801a00a80f204680b60b1804601f8026174a0420a78a7609a826e02e804e1e39606378871293385ea12293fe4fb8d524e840bb998860e4938e9100cc0763ce801a00a80f2046869a02d82c6011807e0cf85aa2da8ba600c826a09ba04269f876a23a825a15daa6e02e9b0e5a1849a998860e37d8e92ac1a7b503cc0b601d82c600a801a01f802603d828213c805203c83ae4bb849503cc06601d804600a85be39291ee033e662030c04e31186e502dc7ae01d8f3a030801a00a804602d83020bc82c601f80260cf8b6a2db95fa1008b2e724849612788eeaa0a0560b98df5030c01a00a807e0b1804601d80b60a082760bc835a39a8e5239186221e792ee122829502dc02a174a5ed01dc2c6011802a006807e00993920138cbeaec965e01d80b61f7869a08740b74e4804eaec802632f965e8d44077011802a4e4804eaec80260b18cbe597a352174804600a9392013abb20b18cbe01d83c204f8066346409f1bd92f901dc6921cb809e2f09fbe00f8f2600a801a01f82c62f3827656a828202e8075027c03e3c9802a006807e027833e2e982c609d828205c8075027c02a3c980464e482c6027803e0968a7605c8f26011802a00680260138cbe1c480b60a49a8d02dc03e3798f2601f9a7e4b080b65a198ba1f5409f05c80ae011802a006807e01882c6159884e0fc82920bc83020f487e238c8ec20cf848a2da8b6ea739b0e998870e683404700684fa00a807e00982c61b0869a394811a1b4971a02780fe01184f2055826a09ba8528e08c8215d8615027c40e51b404713e869a00a825a24c85d203399e60cf401b009802a09480462f0833e0198b6e00682c6055809e1b082820a383067fa942659181e21d49a9a02e869e3918e4e39c897659480c23e18061030c206030803e2a080f272840c31c48df1027d71a011c01a0278bba094802a01182c605585761d4833e0a68b6e2e986c280f86ba1ad90ea27f8b2e0988a6695e8e8239f803e09c81aa32a85cd011c09e094802600a82c6055804607381e65098565011c2520b181560278bba00a827a0a686c21a6833e1da86aa1a98e52a148ba69baa03e01390ea27f8cda0988a6695e8b2e00f80463a090c205287ee1de81c5027c01a094802a07e82820a382c613c80c20a6857600a833e1da8b6a3e9809d0a6c25200a82820a382c613c80c20cf8b6a0278c2e0a5c76e1da41fb1598262094802a0cf8ba62ea82c680fa206080848a4bb804e0678dee00841c719e83d1006c01a09482c615d833e1d48ba62ea80ba071850207ea50e9b7812d07ec2520b1801a15d80ba071850200a833e2e98b6e2da8752055802604b87be581a6de2fcaa6e1fa840a07e861237b8e7609895fa15841fb102874d071c2520b1801a15d80ba00a804e010860e0f18bda1ecaa6e36c974a1d3804e99888520d58a5a21182a214783ee1a583b502ec4aa477804d006c252009802a0b18156006804e187943650986c9006c2c602e802a071801a)) (q (ReplayFast.packedGroup 6 0x1841e70798061045c11601842ab1828061049c126018412304880610a8ca66018424f0938061044c11201841cf073806103ec0fa01841bf06f8061070c1c201841b706d8061002c00a018429b51e8285029c0a6143429759380750a2cf2e6a4425f3cb99cd095dc3608e405b12d8059012c04a45b424717c85ed087c90a233421324288d1083c9520b2420b25082c907fc9460b241fb29782c907bc9360b241e729882c9045c1160b241df24c82c9049c1260b241cb24f82c906ec8f20b241af2d382c9005ce4200541ab07b86fd068c77e01d41771ca832e1ff9e6500ed376163877a00f92e200e938105cc48a0cb40e703997f9047c11e018416328da509057c526052c256018413f05684f2094413b6f6866a78a41371aba5bd041c1061389641041c532136847d03fc15e01d40f34dd93060db866d039de2e2469e09031de4e02ed80a2469e1902bc2126918569025c21264d84e614c40831248181017d87e6059566617403300f8031002c05e00e8009017c39a002e036002403304d94020e2400b00a833e2e98b6e7ad8066025a2ea0068026825942a002a2066828032022a6ea315a7025978bf236b89066068e760208df100cc096006800a0cf8ba68ba9eb601381829b78bf25c68976106a79e11a8e7a02e8dfd002c02a00c805e00283d1020cc4e1d580f21404033025801a82582ca00a80268ba805e09e833e2e9803e019804e336808237b82625c6807e19b94321e6803207f865e4ba863d020c02600f802a1cb9eb604d80ae757808102bc03e009801a00a9eb606b971a173826e79996022fca265025c05e0cf8ba600f802a01985be02581ca36980ae006804e039a4aa049824e67593de0d09e0902bc0960728da606b85be017802a09e833e2e98b6e0198bc20e3808a83e942a50c95b29ba879a03fa73a0319a0a9c09ff639b8e7e7398bf26d185a234e866e25280ae19040c70e3802a022943202580fe9ce806600f85be031833e2e9942a9ba81ca369869284f91b65c6875659483b21b040ff00a838e0cf8ba650aa6ea1a4832e019803e16f80967ad833e2e9a0fa0728da6017a30a006971a03f9f76106846e34e824e0fd40ff16f8e89031c19e0e240970cf8ba600a80fe1a4866275785be00a803e1cb9eb60198096020c16201f8251017c72e019805e92c81ca8ba99ae2c98a2616f808293580c503fc08a2f340c700f8066006825218484621b9408315e8d8a0e7405f80d803e019805e0068262049808216f99d604f4083009802a017826201f943209680c65c6818201383161e681ae006960209b95b27ad812650a833e2e98b922db803e0198bc20208612173a6de35b8e7e2fc85a1020cdb2013a09e09e803e37880fe39e845e020877a04187ce04e853e04c413b130820a13141335198be651d410711f855e12886fa0e940ff9e78bf204140c700a802600f8262006846218485be50a833e2e980c5025c19e8b9405f00a80960b28a760068126039803e16f802650a833e2e9a6ea019a0fa36982061d58caa068805d039c01a7ad806601386e694c96165c68419025c02a019890a29e802650a833e2e98096031c00a020c0824c3409702e833e2e9802a019890aa3a803e025804d02ec33e2e9802a01f824e2f3409721183a1002c01a0258692198942a0cf8ba68818b6e80d971a019827a022a0fa9ba95b22f394321a7875692c879a9cf80ba1de800902ec03e19b80ae098812600c40af00f820600c890a29d85bea10805e1098776123405f787996a1bc9e5900cc2ca70a908a44b843e83f8411002c18683e803202b826202e8a2a29d82ca002952638ca1d670a8ed6112908a2d7ab56548400b0b280ba00095b210780322f0805e04c800a0979662115851e1418e7618c854502be0fa00c8126118824e0b2838221487da20692e219b40971a4866250a833e2e9a20680d878201d807e03d8bce09b875647784a61fc804d01ac3d20dc937d011cb520b2403f18a80333c9803e14a9ffa00c971a159403f00c80e61ea814a00f87320d982aa1b880e61ea809610f87ba39080ae0f48ebe3b1804617487722ce837e09f908a1e9902a034a7620f387e9011c7321b88462174836602b80960f4843e2ec8ebe3b1803201887722a38b3a0df827e42287a601990a2036a0fa23880dd00fc03e02580ae0f4878219f80fe0398f266398e8a3bea79e0118b462e9991e3a5937a595404702580ae0f487823b0803201880fe3c99c866828b56038836614086ee08c98f900cc0e61ea80ae00f80960f4843e3b08ec61e080460b2803228a8a72299878619d88e635491121e48ba634a4033098803e02b80960f480661e180460b287823b080fe3c980d200c8b322d18b561dc83660df827e427916620f8676837a2ea25c841216382a662b870603187d6061ab023808cd6059811201aa73e038403300f80ae02583d21e080fe3c98e0258180d2019878601182ca3c98e961b884fa0d980321dc827e04ea892006403302b803e) (ReplayFast.packedGroup 6 0x6a40ef1fd848a0508eb20ed40af1de930d01cc30a01c40870aa802d004c0120e4404b0b088222ee83060b98e521c99f96870893900ec37600b40330dc802f00f801a00b80ae2d5873271f80fd00bc066006802e002804a00e81a21df80320bd8112049800208881461d9808500ec5d2019800a027804a00b877a03b813e0c5842203c92e295b803904fc01a1c8800a108869200a806209681120bf868903bc066012802e1de861204f8196174821e03b413f01281ee08888521a54077018811e071402f00b800a02b81c500bc02e03f800a071402f00a801a009800a00b8102071404b01d8166060802a006813e002804a122833e2e9a03e10885121da826e799829e2fc81120ec416701d8166056813e002804a010802a12285aa09b876a1088511059c066010813e1c780971a4802a0cb826e16a407702580761e083d1025c09600cc06600f80321b34097019813e00281660c58222013809e8cc8096086c33e2278ba603c4167019813e002801a04481260f487820bd80020928086051c066995413f04f80af019a15a006802a047828e196806200c8316088821202b413f009801a00a80fe00b810103fc01a047806207b8316094802a0a0828e107803e009942604f84f2051822208680fe7cc99f5012c02a0598e520068722862a19201f8049059c166166420f1e08075059c0661a08422059404b00a811e118845a01285a9059c20e0598029083c316065c352006416700982a2018827a08381962ee82a2394800a01f801a1c8816603e86921cb825a7ef81b60b580520fd826e43c812e0138e26336803e07180f22cda0da3a8843d083c2f2006419719d82a200283ea06b895e00f800a163843e0f487c20658d529b1913e42189ee238820e101c12600643eb00f8a2e239858e10f83d23a889e90a8c03e00282a20c5858e10f83d20fa86750c1c1ae0c14403019952d0fdc04a91680510fccf0e07d43ef0da858d0f8cbbe07d43d736c9aa509ccdb212b421f087827103dcdb203d42b736c82b50f3cdb256f403b00e82710e1c38609c426336c8261026cdb202640c336c80c10f2cdb21b9439f36c839d0f1c74609c402300882710f0cdb273943bb36c8889059c16609c43b71468271067cdb206743af36c93850e8cdb23ba438b36c89a50e0cdb21f4436f36ca1490d7cdb21dd431336c835d0b8cdb27db42d336c8ca90b3cdb294c42af36c8cb90a5cdb2943426b36c9e8908fcdb2369422337b8271086cde609c420736c8da107ecdb236641f736c85bd05be52a085415f08c8222609414b24696fd03fdc9e0c4977902bc0fe025891a02b41070858dda08940870b8810624485e1020eb1208140730528f5205285d2024808201c8092060839607b81f6021854e0cd82ae1c6833600f816e16f8bbe3c2884901cc09206081ee15d8071052c09207b815e021818215b807301c8149057c1ee05781f7312833507bc23e09a81ee07e89b231280921b941ef09a81ee0a582ce26c826237b8092086818205581f602f8399086c03e08642cf122809206042ab4a68372176429b9e9869a5dd429709a81e607b809200282960db81810a5c26a07b80920e6428726b8ba6084421f024821e1c4804d09ac23e31289b24a9a02e087423f024804d062c38a3768dc6131416f9c793de09c416b188832d024cc5a024815f754833d046c23e08c96f903dce8a43e85bd038c1fa09c40cf1078019015c882015976203380e25e9850211c8019038c0e209c8dca5e840e305b80ce5b7811a0019f024048f920ee8286015976203885025e98db21928ec25eb97a2307a3965ea8dea05780f6107877a181411b015976203380e214097a65b78982264816a5e78c5a02492a60aa40e30a680565d8972a36c80ce0a187525e588260388fc2401811a18140e35b7a4265e840cf5b784e20a1405711d8296038847601581820e3956e0568cb2313800a05b8c7a30585a6506818a77b85861b1851205780ce4f9416f11b8019038c47601581820e38c56006846e31e815a32c80e1015c26a5e797aa11d96de55e814e10789ca3fc9f0205b80561af426b5ea84765b78182056814e31389ca3fc9f0205b8006015806e260979a4a997a20aa838107ac06e40f40f770887e60cd408b0d883ae0e89fe60b382d209a9fea13c81ea1a480f602285b22fc83b310683990e8c3a20ebc1820229fe609a9fea16a43a37f982ce09a9fea002836205584f203d81f602287a20e6c46a006438b0ff8dbe133401300486365cd438707e82e50e0cdbe09c409b09c809a290951d06ec1ba02d436f32082510d9c8021c0435b34e83e10d5ca4a1a0435304980610d0c12245d42ff09b82fe16a42a30a882710cdccc237d827107fc82207981fd0c6c37600243070c182710c5c2aa09c430b35f827106fc1be094430707e830320882090bcc7222d5811e85342e706b882208342cb8359a950b1c8222864207081a89d0adc206aca42630818a8107dc20607d40630988061096c25a))))) (q (q (ReplayFast.packedGroup 6 0x1743830cc81fa09a819e07a8f8a4e295666c780166c0433309a819e0d9801a119811209381fa66783326059986211806e086852214d998e3c387223b28511086c5f640290064e28f5aa67a369003c36600680fa047824e32f835e07e826a0b58572205800e086809d003dbd66648f0e0039bad0d9c222067826a0d9838207b9b4e094a17e0e643830d9826a32f80fe5cd891a0d79bc10d9ccbe0d983770d783f90d9c19e09a81ee07983660dd824a8c083825c097325b397220e1c06e52c903d0e0c1fa5ba8382667981666183863d899910e1c52214d82726634383a548f6e3dc817e3d6903e01743770889bce5cf999a621806e1148af10d9c26a0d9436f22780f10d9c01a11a800a320435f31281a90a5cc4a0a5828a0ef40df09881ee20880dd005c3f200543570f880150adc3d60054107041801509cc27200540f703d8015019c0660ad80150d4c01601983cd062c18a0054263005806609842130198211026c0660268015030c01601980c1027c066027432b00580660f24327019861a0054317019839e00542fb0be80150c4c416005430b00580660f0422b08a80150c1c3ba005424709180150bfd6ae005419f019819e00542f70eb80150bcccfe00542e310980150b5c3a200542d30e280150b3c0660e080150b2c36e00542c3ade80150aec35e00542b300580660c442af00580660b842ab019a0f90a8c01601982cd0a7e49200542970ab80150a4c0660a580150a2c016019a36d09ac2d2005425b0198f8d092c26a005423f08f8015088cdbe005421f17c8015081c5de00541fb375801507dcd3600541e33728015075cce600541d3338801506ac0664108015068c0664be418f019953105cc0665494167019868d058c0664d94143019868104fc06646f41333748015046ca32005410b291801503fcdda00540ef2938015038c06654740db0818015035c1fa00540af3228015021cf2a00540833cd8015015cd3e005403b171801500dc5ca005403307d801500bc066517402301980160678445005c03a020802e19b8066005803a00880d21a08086389abb6427883e43f971a104402f019802e2ee803600880862e9810a3e380320c1402f00e801600b83ee00e86765c6806600d803a1a0803e00b8412015859a224842210f4057021874a0d9a1e29194037019803a1a083d233c802202187820008c46092871632f875d008c03a0f4820e174806600e842210f83d200d8682021801600b866e0df908a41f802239e8e7601580da03583861d3867611c969a0588c5699b941a05c8599015c0860088e7a00e83d2005866e0df909e20f90fe01584121c1874e11ca7023968081008c06600e83d2005866e0df908a41f842210f868200f802e008859a05886760e18356036889e5fe81ee5f94087005803a174866e0f4802e0df8e32427883e021841243f80d204640875c6808300e80160fb802d00ec03a005407300a804b0aea1660b24033009802e2a5a3062e98b464719eba0208e3a39a83c5005c03200584224c44017019803200592d24be930e2e785da00b8ee244d907602b804a5f69302389895e28d89de4c182322e98b46267404b01980324be803e4c38ea217680164b48ee244d9092888804a01c8b9e02b97da38991c62779305012c032176802e17092c5005c0169f287fa0054033005842200980320f4843e3a8802a01986827fa879a83d803e00b828e0a081e259186766a2859900cc06600580262d584227fa879a856a0f600f802e0338032012954a54993f21208ea21cc9c7e431942609e81d607481326a29535012c016033803201287321c993fa27793b1012c01603380320098b567fa879a83da0ee431827a0a382820a281e2591840251c93fa54fa8ca04a403301980262d5842283d818685682ba54c954e4ff873271fa8824319426034812a07589e25504017021801600b8032389a2960dc82b100cc066021801600b842203880324df93664e08b9e3f9912a426804a9aa85e64c8404b01984224e0937e3a89366005803e00ba58e4ce9a8a4dca15a0129cca4dd4033021803200540e3108801600b8372019937e4d993821549341005c06600f802e1d086821cd858e2ed84220f4843e2e78ea20388796104a0fe390913644e913e4508c9e4249086856866e2a380fe79a8e322ac80ee33b9cca26288a226183062d986760ca8326063a51e2798ade2ad801618e8a9103fc06600f842210f83d283f9136424a15a19b8c9e1a08b9e22680ef38c8ab22ae865218e9c05038c0660b0872639480e22e982927c4878a453892d038c58e019866e108843e0f48ea200d868200f80e244d80ee166a6b603f867601288b608440ef1c982c203b87f633c8782a4980029b784b903fc06644d906a108843e0f48ea21a0803e00b87c29ad8ef219d8ae22ba83060d5889eaa28925038c0660f48e32108843e3a880361a0803e00b8c9e4249cca93b804a03b867616687c26a2404b2d580e201240ef12287f603b85d6) (ReplayFast.packedGroup 6 0xa882b5012c02200b8ee6042804a00c83520f497fa0ba8006759404b008810a3b9858e00c836a007402f163802e0fb8043079819500bc36a0088ee600c805e00882de071810a3b98032007801a0948006aec81aa0ca8cbe0108079008c40200882de02781420c68023068802204f8142020800600a877a0a0828e0dc816283d9fea012964602680e2098802e015822609c8265008e15a05c8142008800a058802a09e8006097818e3928bbe00a8b5600986920cf8b6e57e849605d8bfe0c540533a48e8a3928031001c00639c805a3a0805247180922e982b1016c0063a08006016802201b808e0d5869a019826202988222cb802a01fa7a5023c08e001805a008806e3a0802a002877a0d58f261a6a20680f803200687220b68b2e02a825221580a102ac27a28a81de118804e03c809e3368ed9028c1f2080406f016806e00280520238196028832203c40a3042809d01bc21e016c00600c806e0b3805a215803700d859901bc14201b85d219b406f074806e0018e8200c83563c980522a98e320288a2a046867620882e60c08296048812604582aa5ac86c20a6813613b40a3002858e38c8b9e07486e20288fa2420808e17691064f8827e0a98b3a0bb8b5e42580d241e820e2668856226859a07f829e19d40a3327837e02385d901bc14200a806e023c732006406f001835600c8e8239c833e2db8ba6074806e0d4808e09e810a002a03e00687220b681f209480d2118818203c800e5db408f00087820238042013408f215a7a62cb81f259988fe23ea5de10699a6166406f0cf8ba601b810a074800a014808e0289e3678099467888e3224683aa13e80f1028c0a21c3846201840a301480a20038181028c13a0ff408f01f806101bc08e084401306781d6004400700f80ae001805b06780131e08001001c00602b80520048002797866a6fe4013001805206080120038059004c0060148012041806e03f9bea19a9e4101bd95a08d9e2d004c01208c9959004c00606082a2088823265a80120b29825016de56085866a6fc4007014800605b8c4e09a828a0d1995a72a9e52600814e06c400701480ae0018c4e09a830a0a28346328822265a9cb6603814e0168f827c68485001c09203f83e600180ba1188019001c2560249e1a01b80a21078462115830e717822e0178dc200140a3095815a0d682d202c80aa717830e028822e03a805e05e40b313e81ca09040af0148cda078816d025e8a602d405300f8e7a0148c460a282fe31182929b7a7562e982ad014c04e00f802a7fd8c5639e8e7e096809601483fa03f813204340970258159029c06603740970d680962808251025ccca0d481ba0358d86036407b0e381b600a8102025405f013809208a805e65881e2656405f006804e0249aba0178a2a0078462184405f2659e4e309835a013841e0249aba056934603181e60929c5e31aa1da3258f7d014c0e60fe401f007824e006802a1078126044827a0cf82862e98052034866e050976e227a08e82d800e67f80a6258815272740530b383d1007c01e78e81e278b401f5aa800a065872e0068692047811202781467ef836e7824013061800e07e815d003c19e03f81fa088800e30a844200480ca1228052017994e65a81ee64f807a3ef8fc205f9006559801e629993209282d631e87fe079a79a052405f0148012003819e09a80c202b80b207b805d02cc0fe067826a003801201480c230a8442032866a65240af0678c2a11080ca088866a659405f067826a0308052122800e30a844200480ca32f805e02b807a3ef8fc205f9006559801e02c9899017c19e09a80c2014800e30a844200480ca0b58f0e01780af19a9939017cc2a11080ca01e8fc2401801e19a992d014c19e0038c2a1108012032822207e80fe13083de08e81ee14c807a3ef817e3e59566167824a0b589d63c3854a15081a5007c82615085f5004c01e0678012003801a04480fa093826a0e58496014805e030833a19c842e09b86460de405f030866618d866a660826e671401f094801a067826a11a87a202f847205582a210686b24178769004ccbe0178376003826a03f80ae00780c2004866a06440af32f835d017c00e09a80fe00681120178276003826a03f80ae030855a19c842a09b864610c40af09a866618d866a0309d0e09b9ad5017c4de030866a681400f0d9840632f83660d78222067826a03f800e6f8987a6f0805e6c280ae0e1999502bc0fe09a800e0d980ae07e9bea0889be20179b0a32f835e6f0819e61e806e0e9857e211821a14d9bb202cc2f606a405f09a80c202c82be117873a6dd400f32f83660d78222067826a093801a0039bce12c999a62180c207a9bfe3e2938a5599b1611786566e0400f0d9824e02b8cbe0d7826a067800e017847e6c19992211853a3d39565017c0ae00383320d9824e017879a20c834e0d8816622785d2162405f0cc81fa09a805e21184be11e84a2165857a09c89d60f6405f0cc8366093819e09a83826179416)) (q (ReplayFast.packedGroup 5 0xb78012000400700d80060088016007a15a00e800e00f8042002400f00b800d002c1da00c8019001c00a003a15a019800600f802e00e40030028001003c01200280020038026004815a0068292065824e1a4802a01185560a08169003c01a094800e0494027009815600a801a004800a040800300081c5004c21e004403f000953d00ec0025524037000930d008c03a00440170009471003c12a0034007001801601c801f0008069005c006003c0120009499001c002002800645a803600780620088006002803e003805e0138336033801200093260058462180400f00380122118189003c28a313800d010c206004403706d81c200a9426071401f1cb82c5003c0220008012042804e060800e067832a30680ce6f6994203283060739a01001c002001834a01d8019001c3720044003004800200d8082001818a0418016180400300780220748036000804206a800606b80521749a09007c012008802a09e81d200d800201081aa28a80820078eda17480f2682800603d4043004802228a81d200d8002020801e311800603d805206b8b461f280f100dc77a004401f004877a00d82f9004c02a007801200d858e0f48006215859a3928eae2ef802601287fe015a1e20cb84960104057008801e0f481d200180561048e4a471866e38c805a75d86ea1bb874e6d885d9016ceae0a49e6605d826a04b4057024825a04b85fa0a49e65012c01e004803616383d200188561668e4a3ab8bbe00986de010c33e008827a074803e2e9866e38c80422cc81ae836810aac540430088ba619b8b6e09e81d200f95fa176875a0df91064228b5e41f829e19d8042042a08d007c01e10f401300483d100dc80a012403300a8026509811e06f402f008819a0c4401f0f4802e856866e008801e021802e3b980327fe8ea22e781d29f78e323b3911a104a486163401f0088ee6015810a00d800a00f8032007802e45d805a1cc800618b85b614582c21a8405b2d5831d015cee6015823e0b8805a002803e00c802e0d085122039df900bc02e176405b3b9803e00c8059015c05600d81e5015c0223b9803200f882206b802e0b9820a0a5805603b812217640570079e3a091812a0c9402f00b805600b8036002405b00880ee3b982620ae823e78f4057200804b022802900bc03e012802e0b781c600881d23b980320158a2a098867600780223a88b9e07481ae25782f241c911a2668ece2268e2602540570088ee600c867604681f678e9e3e) (ReplayFast.packedGroup 0 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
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
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  intro h16 h24 h26 h48 h70 h78 h88 h90 h93 h112 h116 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33150 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 23 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z980,(zp true [21,22,37] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R u93 Z1612 93),(R (zp false [3,51,63] [] 0 0 (by decide)) u116 116),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z175,(m.conC 9 (by decide)),Z175,Z175⟩,⟨Z1128,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2763,(zp false [24,33,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z352,(zp true [7,11,31] [] 0 0 (by decide)),Z352,Z352⟩,⟨(R u24 Z1226 24),(zp false [17,53] [40] 1 0 (by decide)),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2032,(R (zp false [6,39,51] [] 0 0 (by decide)) u116 116),Z2032,Z2032⟩,⟨(R (R Z2892 u88 88) u116 116),(zp false [33,39,53] [] 0 0 (by decide)),(R (R Z2892 u88 88) u116 116),(R (R Z2892 u88 88) u116 116)⟩⟩,⟨⟨Z606,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z606,Z606⟩,⟨(R u26 Z1425 26),(zp false [3,6,17] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.1.1.1,(zp false [17,18,30] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 62 1 [63,60,58] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 29 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u24 Z1002 24),(zp true [22,31,37] [] 0 0 (by decide)),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u16 Z1637 16),(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,30,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z193,(zb 62 4 (by decide)),Z193,Z193⟩,⟨(R u24 Z1156 24),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1884 u116 116),(R (R (zp false [5,39,51] [] 0 0 (by decide)) u70 70) u116 116),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2801,(zp false [27,29,54] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,19,62] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1315 26),(zp false [20,53] [40] 1 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2059,(zp false [9,17,57] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨bk43.2.2.2.2.2.1,(zp false [39,57,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 Z1496 93),(zp false [3,17,57] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1065,(zp true [26,31,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R (R Z1676 u80 80) u88 88),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1191,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1191,Z1191⟩,⟨Z1943,(zp false [6,9,57] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2827,(zp false [29,30,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1361,(R (zp false [29,51] [40] 1 0 (by decide)) u116 116),Z1361,Z1361⟩,⟨(R Z2099 u112 112),(R (zp false [9,24,51] [] 0 0 (by decide)) u116 116),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u124 (zu 59 1 [63,43,27] (by decide)) 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u26 Z1537 26),(zp false [3,24,29] [] 0 0 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,27,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1101,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1101,Z1101⟩,⟨Z1774,(R (R (zp false [5,20,51] [] 0 0 (by decide)) u70 70) u116 116),Z1774,Z1774⟩,⟨bk113.2.2.2.1.1,(zp false [24,27,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z333,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z333,Z333⟩,⟨(R u24 Z1209 24),(zp false [9,20] [40] 1 0 (by decide)),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1991 u70 70),(zp false [6,24,54] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u24 Z2849 24),(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,22,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1395,(zp false [57,63] [46] 0 1 (by decide)),Z1395,Z1395⟩,⟨Z2200,(zp false [9,30,53] [] 0 0 (by decide)),Z2200,Z2200⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨Z932,(zp true [19,31,41] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1592,(zp false [3,29,54] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 23 4 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z985,(zp true [21,35,37] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1616,(zp false [3,57,63] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.1.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z179,(m.conC 0 (by decide)),Z179,Z179⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1849,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u116 116),Z1849,Z1849⟩,⟨Z2776,(zp false [24,39,63] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R u24 Z356 24),(zp true [7,14,19] [] 0 0 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1280 u29 29),(zp false [17,63] [46] 0 1 (by decide)),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2041,(zp false [6,53,63] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u116 116),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1444,(zp false [3,9,20] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.1.2.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1008 24),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),(R (zp false [5,9,54] [] 0 0 (by decide)) u70 70),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,51,53] [] 0 0 (by decide)) u116 116),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1161,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1161,Z1161⟩,⟨(R Z1888 u116 116),(R (R (zp false [5,51,53] [] 0 0 (by decide)) u70 70) u116 116),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2807,(zp false [27,30,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [7,22,31] [] 0 0 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1319 26),(zp false [20,63] [46] 0 1 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2068,(zp false [9,18,53] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [51,54,63] [] 0 0 (by decide)) u116 116),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z750,(zp true [14,31,41] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u93 Z1503 93),(zp false [3,18,39] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1072,(zp true [26,31,62] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2651,(zp false [20,29,63] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z310,(zp true [22,31] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R Z1195 u88 88),(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1959,(zp false [6,17,33] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2831,(zp false [29,30,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1381,(zp false [29,57] [40] 1 0 (by decide)),Z1381,Z1381⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [9,27,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u124 (R (zl 59 1 [58,57,51,43,27] (by decide)) u116 116) 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [19,22,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u93 (R u78 Z1553 78) 93),(zp false [3,27,29] [] 0 0 (by decide)),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨Z2329,(zp false [17,29,33] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 51 0 (by decide)),Z141,Z141⟩,⟨Z1105,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1105,Z1105⟩,⟨Z1779,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z1779,Z1779⟩,⟨bk113.2.1.2.2.2.1,(zp false [24,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z340,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),Z340,Z340⟩,⟨(R u24 Z1213 24),(zp false [17,18] [46] 0 1 (by decide)),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1995 u70 70),(zp false [6,27,57] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u24 Z2856 24),(zp false [29,53,54] [] 0 0 (by decide)),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1409,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1409,Z1409⟩,⟨Z2204,(R (zp false [9,39,51] [] 0 0 (by decide)) u116 116),Z2204,Z2204⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨Z941,(zp true [19,31,62] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u93 Z1600 93),(zp false [3,30,39] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,33,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 25 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u24 Z990 24),(zp true [21,37,55] [] 0 0 (by decide)),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1625,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z1625,Z1625⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u116 116),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z185,(m.conC 7 (by decide)),Z185,Z185⟩,⟨Z1148,(zp true [37,38,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1858,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),Z1858,Z1858⟩,⟨Z2783,(zp false [24,53,57] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zp true [7,19,31] [] 0 0 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R Z1304 u90 90),(R (zp false [18,51] [46] 0 1 (by decide)) u116 116),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2047,(zp false [9,17,24] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2942,(R (zp false [39,51,53] [] 0 0 (by decide)) u116 116),Z2942,Z2942⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1448 124),(zp false [3,17,18] [] 0 0 (by decide)),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1029,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1029,Z1029⟩,⟨Z1652,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1652,Z1652⟩,⟨Z2575,(zp false [20,24,33] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R (zp true [14,47] [32] 0 0 (by decide)) u48 48) u112 112),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1167,(zp false [3,17] [46] 0 1 (by decide)),Z1167,Z1167⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2816,(zp false [27,39,54] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1323 26),(zp false [24,63] [40] 1 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2082,(zp false [9,20,53] [] 0 0 (by decide)),Z2082,Z2082⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R Z1515 u77 77) 93),(zp false [3,20,27] [] 0 0 (by decide)),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u93 Z1083 93),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z1749,Z1749⟩,⟨Z2681,(zp false [20,39,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z323,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z323,Z323⟩,⟨(R Z1199 u88 88),(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,(zp false [6,18,29] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2836,(zp false [29,33,54] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z512,(zp true [11,19,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1387,(zp false [30,63] [40] 1 0 (by decide)),Z1387,Z1387⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,29,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1578,(R (zp false [3,27,51] [] 0 0 (by decide)) u116 116),Z1578,Z1578⟩,⟨bk109.2.1.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 51 5 (by decide)),Z161,Z161⟩,⟨(R u24 Z1109 24),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1784,(R (R (zp false [5,24,51] [] 0 0 (by decide)) u70 70) u116 116),Z1784,Z1784⟩,⟨Z2748,(zp false [24,29,57] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z344,(R (R (zp true [47,55] [32] 0 0 (by decide)) u48 48) u112 112),Z344,Z344⟩,⟨(R u24 Z1217 24),(zp false [17,27] [40] 1 0 (by decide)),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2018,(zp false [6,29,53] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2868,(zp false [29,57,63] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,31,55] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1413,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1413,Z1413⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,51,54] [] 0 0 (by decide)) u116 116),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨Z957,(zp true [19,35,62] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1604,(zp false [3,33,57] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u24 Z996 24),(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z189,(m.conC 6 (by decide)),Z189,Z189⟩,⟨(R u24 Z1152 24),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1870,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),Z1870,Z1870⟩,⟨Z2787,(zp false [27,29,33] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(zp true [7,19,41] [] 0 0 (by decide)),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u26 Z1311 26),(zp false [20,30] [40] 1 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2052,(zp false [9,17,33] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R u26 Z2965 26),(zp false [39,53,54] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(zp true [14,22,26] [] 0 0 (by decide)),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R u124 Z1459 124),(zp false [3,17,33] [] 0 0 (by decide)),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2242,(zp false [17,20,33] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 63 0 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R (R Z1672 u80 80) u88 88),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,27,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1187,(zp false [3,39] [40] 1 0 (by decide)),Z1187,Z1187⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,9,17] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2820,(zp false [27,53,54] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,31,62] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1327 26),(zp false [27,30] [46] 0 1 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2091,(zp false [9,24,29] [] 0 0 (by decide)),Z2091,Z2091⟩,(R u124 (zu 59 1 [58,63,27] (by decide)) 124)⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1519,(zp false [3,20,53] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.2.1,(zp false [17,27,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 44 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 Z1097 24),(zp true [31,35,41] [] 0 0 (by decide)),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1768,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z1768,Z1768⟩,⟨bk113.2.2.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z329,(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),Z329,Z329⟩,⟨(R u24 Z1205 24),(zp false [6,30] [46] 0 1 (by decide)),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1981,(zp false [6,20,29] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2840,(zp false [29,39,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1391,(zp false [53,57] [40] 1 0 (by decide)),Z1391,Z1391⟩,⟨Z2177,(zp false [9,29,53] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨Z922,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z922,Z922⟩,⟨Z1582,(zp false [3,29,33] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,30,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 53 4 (by decide)),Z167,Z167⟩,⟨Z1113,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1113,Z1113⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2754,(zp false [24,30,63] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z348,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),Z348,Z348⟩,⟨(R u24 Z1221 24),(zp false [17,30] [46] 0 1 (by decide)),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2025,(R (zp false [6,30,51] [] 0 0 (by decide)) u116 116),Z2025,Z2025⟩,⟨(R (R Z2888 u88 88) u116 116),(zp false [30,53,57] [] 0 0 (by decide)),(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩⟩,⟨⟨Z593,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z593,Z593⟩,⟨Z1418,(R (R (zp false [3,5,51] [] 0 0 (by decide)) u70 70) u116 116),Z1418,Z1418⟩,⟨(R u43 Z2225 43),(zp false [9,57,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z967,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z967,Z967⟩,⟨Z1608,(zp false [3,39,54] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u116 116),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 23 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z982,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z982,Z982⟩,⟨(R u93 Z1613 93),(zp false [3,53,57] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z176,(zb 56 2 (by decide)),Z176,Z176⟩,⟨Z1130,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1130,Z1130⟩,⟨Z1833,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z1833,Z1833⟩,⟨Z2764,(R (zp false [24,39,51] [] 0 0 (by decide)) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z353,(zp true [7,11,41] [] 0 0 (by decide)),Z353,Z353⟩,⟨(R u24 Z1227 24),(zp false [17,53] [46] 0 1 (by decide)),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2034,(zp false [6,39,57] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z2893,(zp false [33,39,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z607,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z607,Z607⟩,⟨(R u26 Z1427 26),(zp false [3,6,29] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,18,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 30 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1005,(zp true [22,31,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z194,(zb 62 5 (by decide)),Z194,Z194⟩,⟨(R u24 Z1157 24),(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1885,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨Z2803,(zp false [27,29,57] [] 0 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨(R u24 Z372 24),(zp true [7,21,37] [] 0 0 (by decide)),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1316 26),(zp false [20,54] [40] 1 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2061,(zp false [9,17,63] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [51,53,54] [] 0 0 (by decide)) u116 116),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [14,26,62] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u93 Z1497 93),(zp false [3,17,63] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [17,24,27] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(R u124 (zu 63 1 [59,55,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1067 u29 29),(zp true [26,31,41] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R (R Z1677 u80 80) u88 88),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R Z2626 u116 116),(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z300,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),Z300,Z300⟩,⟨Z1192,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1192,Z1192⟩,⟨Z1949,(zp false [6,17,18] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2828,(zp false [29,30,39] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z489,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z489,Z489⟩,⟨Z1362,(R (zp false [29,51] [46] 0 1 (by decide)) u116 116),Z1362,Z1362⟩,⟨(R Z2100 u112 112),(zp false [9,24,53] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u124 (R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116) 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1543 u14 14) u29 29),(zp false [3,24,39] [] 0 0 (by decide)),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨bk109.1.2.2.1.1,(zp false [17,27,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1102,(zp true [31,37,55] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1775,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z1775,Z1775⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,27,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z334,(zp true [37,55] [32] 0 1 (by decide)),Z334,Z334⟩,⟨(R u24 Z1210 24),(zp false [9,33] [46] 0 1 (by decide)),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1992 u70 70),(zp false [6,24,57] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u24 Z2850 24),(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1397,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1397,Z1397⟩,⟨Z2201,(zp false [9,30,57] [] 0 0 (by decide)),Z2201,Z2201⟩,(zu 61 0 [63,45,29] (by decide))⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1594 u29 29),(zp false [3,29,57] [] 0 0 (by decide)),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,33,51] [] 0 0 (by decide)) u116 116),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(zp true [21,35,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1617,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(zp false [18,24,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,(m.conC 1 (by decide)),Z180,Z180⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1850,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z1850,Z1850⟩,⟨Z2779,(R (zp false [24,51,53] [] 0 0 (by decide)) u116 116),Z2779,Z2779⟩⟩,⟨⟨Z357,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z357,Z357⟩,⟨(R u93 Z1292 93),(zp false [18,20] [40] 1 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(zp false [6,54,63] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.1,(zp false [33,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z614 u80 80),(zp true [14,19,22] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,(zp false [3,9,29] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 33 1 (by decide)),Z35,Z35⟩,⟨Z1017,(zp true [22,31,62] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R u24 Z1643 24),(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1164,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),Z1164,Z1164⟩,⟨(R Z1889 u116 116),(R (R (zp false [5,51,57] [] 0 0 (by decide)) u70 70) u116 116),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2809,(zp false [27,30,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [7,22,35] [] 0 0 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1320 26),(zp false [24,27] [40] 1 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2078,(zp false [9,18,57] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨bk107.2.2.2.1.1,(R (zp false [51,57,63] [] 0 0 (by decide)) u116 116),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z767,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z767,Z767⟩,⟨(R u93 Z1507 93),(R (zp false [3,18,51] [] 0 0 (by decide)) u116 116),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [17,24,39] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 41 3 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u93 Z1076 93),(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2652 u60 60),(zp false [20,30,63] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z320,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u112 112),Z320,Z320⟩,⟨(R Z1196 u88 88),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,(zp false [6,17,39] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2833,(zp false [29,33,39] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z500,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨Z1382,(zp false [29,63] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,27,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u124 (R (zl 59 1 [58,63,51,43,27] (by decide)) u116 116) 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [19,22,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u78 Z1559 78),(zp false [3,27,30] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.2.1.2.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 51 1 (by decide)),Z158,Z158⟩,⟨(R u24 Z1106 24),(zp true [31,38,55] [] 0 0 (by decide)),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1780,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),Z1780,Z1780⟩,⟨Z2731,(zp false [24,29,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z341,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z341,Z341⟩,⟨(R u24 Z1214 24),(zp false [17,20] [40] 1 0 (by decide)),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1996,(zp false [6,29,33] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u24 Z2858 24),(zp false [29,53,57] [] 0 0 (by decide)),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,31,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1410,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1410,Z1410⟩,⟨Z2205,(zp false [9,39,57] [] 0 0 (by decide)),Z2205,Z2205⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z945,(zp true [19,35,41] [] 0 0 (by decide)),Z945,Z945⟩,⟨(R u93 Z1601 93),(zp false [3,30,53] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),(zp false [17,33,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 25 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z993,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z993,Z993⟩,⟨(R u24 Z1627 24),(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z186,(zb 61 2 (by decide)),Z186,Z186⟩,⟨(R u24 Z1149 24),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1859,(R (R (zp false [5,30,51] [] 0 0 (by decide)) u70 70) u116 116),Z1859,Z1859⟩,⟨(R Z2784 u126 126),(zp false [24,53,63] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u24 Z363 24),(zp true [7,19,35] [] 0 0 (by decide)),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u26 Z1308 26),(zp false [20,24] [40] 1 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2048,(zp false [9,17,27] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2946,(R (zp false [39,51,54] [] 0 0 (by decide)) u116 116),Z2946,Z2946⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u124 Z1449 124),(zp false [3,17,24] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1655,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1655,Z1655⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [20,24,51] [] 0 0 (by decide)) u116 116),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z257,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z257,Z257⟩,⟨Z1174,(zp false [3,20] [40] 1 0 (by decide)),Z1174,Z1174⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,54,57] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2817,(zp false [27,39,63] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,31,35] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1324 26),(zp false [24,63] [46] 0 1 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2085,(zp false [9,20,57] [] 0 0 (by decide)),Z2085,Z2085⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z776 u77 77),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R Z1516 u77 77) 93),(zp false [3,20,29] [] 0 0 (by decide)),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2312 45),(zp false [17,24,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 42 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1091,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1091,Z1091⟩,⟨Z1754,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),Z1754,Z1754⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,51,53] [] 0 0 (by decide)) u116 116),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z324,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z324,Z324⟩,⟨(R u24 Z1202 24),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1972,(zp false [6,18,53] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2837,(zp false [29,33,57] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,19,31] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1388,(zp false [30,63] [46] 0 1 (by decide)),Z1388,Z1388⟩,⟨Z2155,(zp false [9,29,33] [] 0 0 (by decide)),Z2155,Z2155⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u26 Z898 26),(zp true [19,22,55] [] 0 0 (by decide)),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1579,(zp false [3,27,53] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,29,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 53 0 (by decide)),Z162,Z162⟩,⟨(R u24 Z1110 24),(zp true [31,41,55] [] 0 0 (by decide)),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2749,(zp false [24,29,63] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z345,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),Z345,Z345⟩,⟨(R u24 Z1218 24),(zp false [17,27] [46] 0 1 (by decide)),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2020,(zp false [6,29,54] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2869,(zp false [30,33,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z579,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z579,Z579⟩,⟨(R u26 Z1414 26),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,53,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z958,(zp true [19,37,41] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1605,(zp false [3,33,63] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 26 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z999,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z999,Z999⟩,⟨(R u24 Z1634 24),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z190,(zb 62 1 (by decide)),Z190,Z190⟩,⟨(R u24 Z1153 24),(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1876,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z1876,Z1876⟩,⟨Z2795,(zp false [27,29,39] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1312 26),(zp false [20,33] [40] 1 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2053,(zp false [9,17,39] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u124 Z2975 124),(zp false [39,53,57] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(zp true [14,22,31] [] 0 0 (by decide)),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R Z1460 u90 90),(zp false [3,17,39] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 63 0 [61,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1042,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨(R Z1673 u88 88),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨bk113.2.1.1.2.1,(zp false [20,27,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z270,(zp true [21,37] [16] 0 0 (by decide)),Z270,Z270⟩,⟨Z1188,(zp false [3,39] [46] 0 1 (by decide)),Z1188,Z1188⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,9,24] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2821,(zp false [27,53,57] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z455 u77 77),(zp true [7,35,41] [] 0 0 (by decide)),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u26 Z1330 26),(R (zp false [27,51] [46] 0 1 (by decide)) u116 116),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2094,(zp false [9,24,30] [] 0 0 (by decide)),Z2094,Z2094⟩,(R u124 (zu 59 1 [57,63,43] (by decide)) 124)⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u26 Z1530 26),(zp false [3,20,54] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk109.2.1.1.1.1,(zp false [17,27,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 Z1098 24),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1769,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z1769,Z1769⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,54,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z330,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z330,Z330⟩,⟨(R u24 Z1206 24),(zp false [6,33] [46] 0 1 (by decide)),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1983,(zp false [6,24,29] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2841,(zp false [29,39,54] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,19,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1392,(zp false [53,57] [46] 0 1 (by decide)),Z1392,Z1392⟩,⟨Z2178,(zp false [9,29,54] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨Z925,(zp true [19,26,62] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1589,(zp false [3,29,39] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,30,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 53 5 (by decide)),Z172,Z172⟩,⟨Z1114,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1114,Z1114⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2757,(zp false [24,33,39] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z349,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z349,Z349⟩,⟨(R u24 Z1222 24),(zp false [17,39] [40] 1 0 (by decide)),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2026,(zp false [6,33,39] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R (R Z2889 u88 88) u116 116),(zp false [30,53,63] [] 0 0 (by decide)),(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨Z594,(zp true [11,35,62] [] 0 0 (by decide)),Z594,Z594⟩,⟨Z1419,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z969,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z969,Z969⟩,⟨(R u93 Z1609 93),(zp false [3,39,57] [] 0 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z983,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z983,Z983⟩,⟨(R u93 Z1614 93),(zp false [3,53,63] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z177,(m.conC 2 (by decide)),Z177,Z177⟩,⟨Z1139,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1139,Z1139⟩,⟨Z1837,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z1837,Z1837⟩,⟨Z2772,(zp false [24,39,53] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z354,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),Z354,Z354⟩,⟨Z1254,(zp false [17,57] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨Z2035,(zp false [6,53,54] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk49.2.2.2.1.1,(zp false [33,39,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z611,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z611,Z611⟩,⟨Z1430,(zp false [3,6,39] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u24 Z1006 24),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u24 Z1640 24),(R (R (zp false [5,9,51] [] 0 0 (by decide)) u70 70) u116 116),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨bk113.1.2.2.2.1,(zp false [18,33,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 Z1158 24),(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1886 u116 116),(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2804,(zp false [27,29,63] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u26 Z1317 26),(zp false [20,57] [40] 1 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2062,(zp false [9,18,24] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [51,53,57] [] 0 0 (by decide)) u116 116),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z724,(zp true [14,31,35] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u93 Z1499 93),(zp false [3,18,27] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk107.2.1.2.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u93 Z1070 93),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2647,(zp false [20,29,53] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z308,(zp true [21,55] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1193,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1193,Z1193⟩,⟨Z1955,(zp false [6,17,29] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2829,(zp false [29,30,53] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1365,(zp false [29,53] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2101 u112 112),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u124 (R (zl 59 1 [58,57,63,51,27] (by decide)) u116 116) 124)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [19,21,37] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u93 Z1547 93),(zp false [3,24,53] [] 0 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.1.2.1.2.1,(zp false [17,27,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1103,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1103,Z1103⟩,⟨Z1776,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z1776,Z1776⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,27,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z335,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z335,Z335⟩,⟨(R u24 Z1211 24),(R (zp false [9,51] [46] 0 1 (by decide)) u116 116),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z1993 u70 70),(zp false [6,27,29] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u24 Z2853 24),(R (zp false [29,51,57] [] 0 0 (by decide)) u116 116),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1407,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z1407,Z1407⟩,⟨Z2202,(zp false [9,30,63] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R Z934 u90 90),(zp true [19,31,55] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1596 u29 29),(zp false [3,29,63] [] 0 0 (by decide)),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨bk49.1.1.1.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 24 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z988,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z988,Z988⟩,⟨Z1618,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z1618,Z1618⟩,⟨Z2522,(zp false [18,24,57] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z183,(zb 61 0 (by decide)),Z183,Z183⟩,⟨(R Z1146 u70 70),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1853,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z1853,Z1853⟩,⟨(R Z2781 u126 126),(R (zp false [24,51,54] [] 0 0 (by decide)) u116 116),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u24 Z359 24),(zp true [7,14,62] [] 0 0 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1293 93),(zp false [18,30] [46] 0 1 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,(zp false [9,17,18] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.2.1.2,(zp false [33,53,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z615,(zp true [14,19,26] [] 0 0 (by decide)),Z615,Z615⟩,⟨(R u124 Z1446 124),(zp false [3,9,39] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,18,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1018,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1018,Z1018⟩,⟨(R u16 Z1644 16),(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.1.2.1,(zp false [18,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [14,47] [16] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1165,(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1165,Z1165⟩,⟨Z1890,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u70 70) u116 116),Z1890,Z1890⟩,⟨Z2810,(zp false [27,30,63] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1321 26),(zp false [24,53] [46] 0 1 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2079,(zp false [9,20,27] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨bk107.2.2.1.2.2.2,(zp false [53,54,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(zp true [14,31,55] [] 0 0 (by decide)),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1510 93),(zp false [3,18,53] [] 0 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.2.1.1.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 41 4 (by decide)),Z88,Z88⟩,⟨(R u93 Z1077 93),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1731,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),Z1731,Z1731⟩,⟨(R Z2653 u60 60),(zp false [20,33,53] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z321,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),Z321,Z321⟩,⟨(R Z1197 u88 88),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1964,(zp false [6,17,54] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2834,(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1383,(zp false [29,63] [46] 0 1 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,27,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u124 (R (zl 59 1 [57,63,51,43,27] (by decide)) u116 116) 124)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [19,22,35] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1572,(zp false [3,27,33] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 51 2 (by decide)),Z159,Z159⟩,⟨(R u24 Z1107 24),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1781,(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),Z1781,Z1781⟩,⟨Z2734,(zp false [24,29,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z342,(R (R (zp true [47,55] [16] 0 0 (by decide)) u48 48) u112 112),Z342,Z342⟩,⟨(R u24 Z1215 24),(zp false [17,20] [46] 0 1 (by decide)),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2006,(zp false [6,29,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u24 Z2859 24),(zp false [29,53,63] [] 0 0 (by decide)),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z559,(zp true [11,31,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1411,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z1411,Z1411⟩,⟨Z2206,(zp false [9,39,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z953,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z953,Z953⟩,⟨(R u93 Z1602 93),(zp false [3,30,54] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,39,51] [] 0 0 (by decide)) u116 116),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 26 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u24 Z994 24),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 Z1630 24),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨bk49.1.2.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 61 4 (by decide)),Z187,Z187⟩,⟨(R u24 Z1150 24),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1863,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z1863,Z1863⟩,⟨(R Z2785 u126 126),(zp false [24,57,63] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z364 16),(zp true [7,19,37] [] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1309 26),(zp false [20,27] [40] 1 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2049,(zp false [9,17,29] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u26 Z2953 26),(R (zp false [39,51,57] [] 0 0 (by decide)) u116 116),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [14,19,62] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u124 Z1457 124),(zp false [3,17,27] [] 0 0 (by decide)),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 63 0 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R Z1038 u88 88) u116 116),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1658,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z1658,Z1658⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z263,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z263,Z263⟩,⟨Z1185,(zp false [3,24] [46] 0 1 (by decide)),Z1185,Z1185⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2818,(R (zp false [27,51,53] [] 0 0 (by decide)) u116 116),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1325 26),(zp false [27,29] [40] 1 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2087,(zp false [9,20,63] [] 0 0 (by decide)),Z2087,Z2087⟩,(R u124 (zu 59 1 [58,57,63] (by decide)) 124)⟩,⟨⟨(R u16 Z782 16),(zp true [14,37,55] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 (R Z1517 u77 77) 93),(zp false [3,20,30] [] 0 0 (by decide)),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,27,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 42 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1095,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1095,Z1095⟩,⟨Z1755,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z1755,Z1755⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [20,51,63] [] 0 0 (by decide)) u116 116),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z325,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),Z325,Z325⟩,⟨(R u24 Z1203 24),(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,(zp false [6,18,54] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2838,(zp false [29,33,63] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,19,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1389,(zp false [39,63] [46] 0 1 (by decide)),Z1389,Z1389⟩,⟨Z2175,(zp false [9,29,39] [] 0 0 (by decide)),Z2175,Z2175⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z906,(zp true [19,22,62] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1580,(zp false [3,27,54] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,29,63] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 53 1 (by decide)),Z164,Z164⟩,⟨(R u24 Z1111 24),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨bk43.1.1.2.2.2.1,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2750,(zp false [24,30,53] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z346,(R (R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112) u126 126),Z346,Z346⟩,⟨(R u24 Z1219 24),(zp false [17,29] [40] 1 0 (by decide)),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2021,(zp false [6,29,57] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2874,(R (zp false [30,51,53] [] 0 0 (by decide)) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,31,62] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1415 26),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z959,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z959,Z959⟩,⟨Z1606,(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),Z1606,Z1606⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u24 Z1000 24),(zp true [22,26,31] [] 0 0 (by decide)),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u16 Z1635 16),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z191,(zb 62 2 (by decide)),Z191,Z191⟩,⟨(R u24 Z1154 24),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1878,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),Z1878,Z1878⟩,⟨Z2796,(R (zp false [27,29,51] [] 0 0 (by decide)) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u24 Z369 24),(zp true [7,19,55] [] 0 0 (by decide)),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1313 26),(zp false [20,39] [40] 1 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2055,(R (zp false [9,17,51] [] 0 0 (by decide)) u116 116),Z2055,Z2055⟩,⟨(R u124 Z2986 124),(zp false [39,53,63] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1493 93),(R (zp false [3,17,51] [] 0 0 (by decide)) u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk43.2.1.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u124 (zu 63 1 [62,59,55] (by decide)) 124)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1063 u29 29),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R Z1674 u80 80),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,27,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z271 u14 14),(zp true [21,37] [16] 1 0 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1189,(R (zp false [3,51] [46] 0 1 (by decide)) u116 116),Z1189,Z1189⟩,⟨bk109.1.2.1.1.1,(zp false [6,9,29] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2822,(zp false [27,53,63] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z459,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z459,Z459⟩,⟨(R u26 Z1333 26),(zp false [27,57] [40] 1 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R Z2096 u112 112),(zp false [9,24,33] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u124 (zu 59 1 [57,63,27] (by decide)) 124)⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨(R u26 Z1532 26),(zp false [3,20,63] [] 0 0 (by decide)),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk109.2.1.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u116 116),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 10 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u24 Z1099 24),(zp true [31,35,55] [] 0 0 (by decide)),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1770,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z1770,Z1770⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z331,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z331,Z331⟩,⟨(R u24 Z1207 24),(zp false [6,53] [46] 0 1 (by decide)),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1986,(R (zp false [6,24,51] [] 0 0 (by decide)) u116 116),Z1986,Z1986⟩,⟨(R u24 Z2844 24),(zp false [29,39,57] [] 0 0 (by decide)),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1393,(zp false [54,63] [46] 0 1 (by decide)),Z1393,Z1393⟩,⟨Z2180,(zp false [9,29,57] [] 0 0 (by decide)),Z2180,Z2180⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R Z930 u90 90),(zp true [19,31,35] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,30,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 15 4 (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 3 (by decide)),Z173,Z173⟩,⟨Z1115,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2758,(R (zp false [24,33,51] [] 0 0 (by decide)) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z350,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z350,Z350⟩,⟨(R u24 Z1223 24),(zp false [17,39] [46] 0 1 (by decide)),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2028,(zp false [6,33,53] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R Z2890 u88 88),(zp false [30,54,63] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z599,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z599,Z599⟩,⟨Z1421,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z970,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z970,Z970⟩,⟨(R u93 Z1610 93),(zp false [3,39,63] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.2.1.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 23 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z984,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z984,Z984⟩,⟨Z1615,(zp false [3,54,63] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,24,27] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z178,(m.conC 8 (by decide)),Z178,Z178⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1844,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z1844,Z1844⟩,⟨Z2773,(zp false [24,39,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z355 16),(zp true [7,11,55] [] 0 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1258 26),(zp false [17,63] [40] 1 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2038,(zp false [6,53,57] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2916,(R (zp false [33,51,53] [] 0 0 (by decide)) u116 116),Z2916,Z2916⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1438 u60 60),(zp false [3,6,63] [] 0 0 (by decide)),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 11 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u24 Z1007 24),(zp true [22,31,55] [] 0 0 (by decide)),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u16 Z1641 16),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,39,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1160,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1160,Z1160⟩,⟨(R Z1887 u116 116),(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2806,(zp false [27,30,53] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨Z386,(zp true [7,21,55] [] 0 0 (by decide)),Z386,Z386⟩,⟨(R u26 Z1318 26),(zp false [20,63] [40] 1 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2065,(zp false [9,18,29] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [51,53,63] [] 0 0 (by decide)) u116 116),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [14,31,37] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1501 93),(zp false [3,18,29] [] 0 0 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [17,24,30] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1071,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1071,Z1071⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2650 u60 60),(zp false [20,29,54] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z309,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z309,Z309⟩,⟨Z1194,(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),Z1194,Z1194⟩,⟨Z1956,(zp false [6,17,30] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2830,(zp false [29,30,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1371,(zp false [29,53] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,24,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u124 (zl 59 1 [58,57,63,43,27] (by decide)) 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u93 (R u78 Z1548 78) 93),(zp false [3,24,57] [] 0 0 (by decide)),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(zp false [17,29,30] [] 0 0 (by decide)),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 48 5 (by decide)),Z139,Z139⟩,⟨Z1104,(zp true [31,38,41] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1778,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z1778,Z1778⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,27,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z336,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),Z336,Z336⟩,⟨(R u24 Z1212 24),(zp false [9,63] [46] 0 1 (by decide)),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1994 u70 70),(zp false [6,27,54] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u24 Z2855 24),(R (zp false [29,51,63] [] 0 0 (by decide)) u116 116),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,26,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1408,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1408,Z1408⟩,⟨Z2203,(zp false [9,33,53] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨Z936,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z936,Z936⟩,⟨(R u93 Z1599 93),(zp false [3,30,33] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,33,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 25 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z989,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z989,Z989⟩,⟨Z1623,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),Z1623,Z1623⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,27,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z184,(zb 61 1 (by decide)),Z184,Z184⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1856,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z1856,Z1856⟩,⟨(R Z2782 u126 126),(zp false [24,53,54] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z360,(zp true [7,19,22] [] 0 0 (by decide)),Z360,Z360⟩,⟨(R u93 Z1299 93),(zp false [18,33] [46] 0 1 (by decide)),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,(zp false [9,17,20] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨bk113.2.2.2.2.2.2,(zp false [33,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z616 u80 80),(zp true [14,19,31] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,(zp false [3,9,53] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1023,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1023,Z1023⟩,⟨(R u24 (R u16 Z1645 16) 24),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R Z2574 u116 116),(zp false [18,53,63] [] 0 0 (by decide)),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1166,(zp false [3,9] [46] 0 1 (by decide)),Z1166,Z1166⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2815,(zp false [27,33,57] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [7,22,55] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1322 26),(zp false [24,57] [40] 1 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2081,(zp false [9,20,33] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨bk107.2.2.2.2.2.2,(zp false [53,57,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R Z1513 u77 77) 93),(zp false [3,18,63] [] 0 0 (by decide)),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u93 Z1082 93),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1742,(R (R (zp false [5,18,51] [] 0 0 (by decide)) u70 70) u116 116),Z1742,Z1742⟩,⟨(R Z2654 u60 60),(zp false [20,33,63] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z322,(zp true [22,55] [32] 0 1 (by decide)),Z322,Z322⟩,⟨(R Z1198 u88 88),(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1965,(zp false [6,17,63] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2835,(zp false [29,33,53] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R Z509 u90 90),(zp true [11,19,22] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1385,(zp false [30,54] [46] 0 1 (by decide)),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,27,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z883,(zp true [19,22,37] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1577,(zp false [3,27,39] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 51 4 (by decide)),Z160,Z160⟩,⟨(R u24 Z1108 24),(zp true [31,38,62] [] 0 0 (by decide)),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1782,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z1782,Z1782⟩,⟨Z2742,(zp false [24,29,54] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨Z343,(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),Z343,Z343⟩,⟨(R u24 Z1216 24),(zp false [17,24] [40] 1 0 (by decide)),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2017,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),Z2017,Z2017⟩,⟨(R u24 Z2860 24),(zp false [29,54,63] [] 0 0 (by decide)),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z565,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z565,Z565⟩,⟨Z1412,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1412,Z1412⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,51,53] [] 0 0 (by decide)) u116 116),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z954,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z954,Z954⟩,⟨Z1603,(zp false [3,33,39] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u24 Z995 24),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u16 Z1631 16),(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.2.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z188,(zb 62 0 (by decide)),Z188,Z188⟩,⟨(R u24 Z1151 24),(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),Z1867,Z1867⟩,⟨(R Z2786 u126 126),(zp false [27,29,30] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u24 Z365 24),(zp true [7,19,38] [] 0 0 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1310 26),(zp false [20,29] [40] 1 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2050,(zp false [9,17,30] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u26 Z2964 26),(R (zp false [39,51,63] [] 0 0 (by decide)) u116 116),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u124 Z1458 124),(zp false [3,17,29] [] 0 0 (by decide)),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2241 107),(zp false [17,20,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1664,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1664,Z1664⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,24,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1186,(zp false [3,27] [40] 1 0 (by decide)),Z1186,Z1186⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2819,(R (zp false [27,51,54] [] 0 0 (by decide)) u116 116),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,31,55] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1326 26),(zp false [27,30] [40] 1 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2088,(zp false [9,24,27] [] 0 0 (by decide)),Z2088,Z2088⟩,(R u124 (zu 59 1 [58,57,27] (by decide)) 124)⟩,⟨⟨(R u16 Z783 16),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 (R Z1518 u77 77) 93),(zp false [3,20,39] [] 0 0 (by decide)),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,27,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 Z1096 24),(zp true [31,35,37] [] 0 0 (by decide)),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1756,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z1756,Z1756⟩,⟨bk49.2.2.1.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z328,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z328,Z328⟩,⟨(R u24 Z1204 24),(zp false [6,20] [40] 1 0 (by decide)),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1980,(zp false [6,18,57] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2839,(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),Z2839,Z2839⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1390,(R (zp false [51,63] [46] 0 1 (by decide)) u116 116),Z1390,Z1390⟩,⟨Z2176,(R (zp false [9,29,51] [] 0 0 (by decide)) u116 116),Z2176,Z2176⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨Z921,(zp true [19,26,31] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1581,(zp false [3,27,63] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,30,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 53 2 (by decide)),Z166,Z166⟩,⟨Z1112,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1112,Z1112⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2751,(zp false [24,30,57] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨Z347,(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112) u126 126),Z347,Z347⟩,⟨(R u24 Z1220 24),(zp false [17,29] [46] 0 1 (by decide)),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2022,(zp false [6,29,63] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2880,(zp false [30,53,54] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z589,(zp true [11,35,41] [] 0 0 (by decide)),Z589,Z589⟩,⟨(R u26 Z1416 26),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,53,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z960,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z960,Z960⟩,⟨Z1607,(zp false [3,39,53] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,51,53] [] 0 0 (by decide)) u116 116),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 27 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u24 Z1001 24),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u24 Z1636 24),(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z192,(zb 62 3 (by decide)),Z192,Z192⟩,⟨(R u24 Z1155 24),(R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1881,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z1881,Z1881⟩,⟨Z2797,(zp false [27,29,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u26 Z1314 26),(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2056,(zp false [9,17,53] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [39,54,63] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(zp true [14,22,62] [] 0 0 (by decide)),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1494 93),(zp false [3,17,54] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u124 (zu 63 1 [62,59,31] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1064 u29 29),(zp true [22,55,62] [] 0 0 (by decide)),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp false [5,17,51] [] 0 0 (by decide)) u70 70) u116 116),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zp true [21,37] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1190,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1190,Z1190⟩,⟨Z1939,(zp false [6,9,53] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2823,(zp false [27,57,63] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u26 Z475 26),(zp true [7,35,62] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1360,(zp false [29,30] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2097 u112 112),(zp false [9,24,39] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u124 (zu 59 1 [57,43,27] (by decide)) 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1534,(zp false [3,24,27] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1100,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z1100,Z1100⟩,⟨Z1772,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z1772,Z1772⟩,⟨bk113.2.2.1.1.1,(zp false [24,27,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z332,(R (R (zp true [37,47] [16] 1 0 (by decide)) u48 48) u112 112),Z332,Z332⟩,⟨(R u24 Z1208 24),(zp false [6,54] [46] 0 1 (by decide)),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1990,(zp false [6,24,53] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u24 Z2847 24),(zp false [29,39,63] [] 0 0 (by decide)),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,22,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1394,(zp false [57,63] [40] 1 0 (by decide)),Z1394,Z1394⟩,⟨Z2197,(zp false [9,29,63] [] 0 0 (by decide)),Z2197,Z2197⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R Z931 u90 90),(zp true [19,31,37] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,(zp false [3,29,53] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,30,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 54 5 (by decide)),Z174,Z174⟩,⟨Z1126,(zp true [31,55,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2760,(zp false [24,33,53] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z351,(zp true [7,11,22] [] 0 0 (by decide)),Z351,Z351⟩,⟨(R u24 Z1224 24),(R (zp false [17,51] [46] 0 1 (by decide)) u116 116),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2029,(zp false [6,33,63] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R (R Z2891 u88 88) u116 116),(zp false [30,57,63] [] 0 0 (by decide)),(R (R Z2891 u88 88) u116 116),(R (R Z2891 u88 88) u116 116)⟩⟩,⟨⟨Z605,(zp true [11,37,55] [] 0 0 (by decide)),Z605,Z605⟩,⟨(R u26 Z1424 26),(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,18,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z971,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z971,Z971⟩,⟨(R u93 Z1611 93),(R (zp false [3,51,53] [] 0 0 (by decide)) u116 116),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.2.1.1.1,(zp false [17,54,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 22 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
