import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s30245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 9371702677753190219800) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 927847081589702720) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 7674638258362913259556) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261177481) (lf 864774695835664408) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055115281) (lf 6862945487022662680606) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192777) (lf 116009482878996) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 855777391849996330) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1712273) (lf 107215269593152) (lf 1712273) (lf 1712273)) (node (lf 855784546461073558) (lf 7600878305864728363048) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385241) (lf 1099008065611399276) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 140750239547452) (lf 17114816747) (lf 17114816747))) (node (node (lf 1466531) (lf 7822194185559232315408) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 8855364991469339918380) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 936826793187835918) (lf 1925315) (lf 1925315)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 8264961083723387158552) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 1008911877701107776) (lf 5302231115) (lf 5302231115)) (node (lf 16175177963) (lf 1098968476816998436) (lf 16175177963) (lf 16175177963))) (node (node (lf 1417355) (lf 878307491057238046) (lf 1417355) (lf 1417355)) (node (lf 16174686381) (lf 9371720695450234617886) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898670224) (lf 1044957720103157796) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314353) (lf 1153049059365027882) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691241495) (lf 1080980471888609364) (lf 3691241495) (lf 3691241495)) (node (lf 532521) (lf 7822320299542938452008) (lf 532521) (lf 532521)) (node (lf 680011) (lf 1153011673687425032) (lf 680011) (lf 680011)) (node (lf 14093884496544902398014) (lf 1099008059235991612) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144912192639614982) (lf 7822284257551779889168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702576) (lf 7379562420672666271798) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 140748494503956) (lf 15638241477) (lf 15638241477)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 7822284261949826400280) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 1080973869785677896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541540430) (lf 9003074047650059616292) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 9961593097067773902854) (lf 900827139132686376) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 133603213598867) (lf 864777994974527518) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098997070630109380) (lf 122607358148656) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315699) (lf 7674701315354766327856) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595987) (lf 684626313297985552) (lf 2080595987) (lf 2080595987)) (node (lf 34638576115739) (lf 1080956277599633448) (lf 34638576115739) (lf 34638576115739)) (node (lf 794719) (lf 8707655911099364409352) (lf 794719) (lf 794719)) (node (lf 17249067233) (lf 1153035866970128452) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288670247) (lf 1143993478645645328) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 107756703416340) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 878288798419763216) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040419495) (lf 83570937397272) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 1144027563506466894) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 1153025969352065062) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225023080250851336) (lf 107214598504502) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 958525) (lf 1144001175227039774) (lf 958525) (lf 958525)) (node (lf 2023641) (lf 134154579509308) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 8781713125362212110384) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562897) (lf 9371657637358869921808) (lf 10671562897) (lf 10671562897)) (node (lf 35738356244535) (lf 7600923344060025405484) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821457) (lf 1153035862943596552) (lf 17248821457) (lf 17248821457)) (lf 3227913)) (node (node (lf 97318121824421) (lf 7822131139562495524888) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 1008908577555447866) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404873) (lf 7674593222366639472676) (lf 132506789404873) (lf 132506789404873)) (lf 3359055)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 10994736881380117200906) (lf 7379472332187444281368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 105561169952832) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 1153018272636338212) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454313395251101828) (lf 107212584878104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62125695672337) (lf 8264898036627138740254) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 14965768212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 1062942977796046890) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 1008916280780783688) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 8264979106917989695528) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 639585917903945736) (lf 8120901705) (lf 8120901705)) (node (lf 17249034485) (lf 1071964470836232252) (lf 17249034485) (lf 17249034485))) (node (node (lf 95119098552453) (lf 9371720687753653223440) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551866551) (lf 954857687056285740) (lf 140200551866551) (lf 140200551866551)) (node (lf 1597603) (lf 140747018305550) (lf 1597603) (lf 1597603)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350181) (lf 7084387477402337886232) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551710789) (lf 1144019866925072448) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 7674728330355460833316) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1417349) (lf 954870333990141982) (lf 1417349) (lf 1417349)) (node (lf 16174686353) (lf 8855256897381701435422) (lf 16174686353) (lf 16174686353)) (node (lf 1745107) (lf 140752454975524) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014896) (lf 7674647272159237783600) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671546515) (lf 123158389522528) (lf 10671546515) (lf 10671546515)) (node (lf 991273) (lf 927833887450169384) (lf 991273) (lf 991273)) (node (lf 614427) (lf 8781397851398063046664) (lf 614427) (lf 614427)) (node (lf 141304358985975) (lf 140753863868476) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 100616656707719) (lf 9371810759746200797200) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922736) (lf 8265006136212335362102) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676901) (lf 1062942977795899412) (lf 15906676901) (lf 15906676901)) (lf 3391789))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 11879669927) (lf 9371810764144247308312) (lf 11879669927) (lf 11879669927)) (node (lf 114912858300559) (lf 113257751363660) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735783) (lf 1153014974235623462) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 878301994438541356) (lf 10671480971) (lf 10671480971)) (node (lf 8929061901273685835922) (lf 8855301933377975222302) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 1062965522348212272) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 1153025970023153712) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10551960982613777399830) (lf 684626316250775568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911276715) (lf 7379517379178834346028) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 882780298319200264) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 8781695128555888640080) (lf 17248952513) (lf 17248952513))) (node (node (lf 7046766631) (lf 8855446040869469945872) (lf 7046766631) (lf 7046766631)) (node (lf 1026937276696404162) (lf 1080963974181027894) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 130849266171924) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 79790579942186610048679940) (lf 1008913528579162128) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819161231) (lf 927825094175735832) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412361) (lf 1080987063925211232) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 8707908129171172032550) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956873) (lf 1008913531397734458) (lf 9731956873) (lf 9731956873)) (node (lf 4093943829) (lf 8265096195010743402526) (lf 4093943829) (lf 4093943829)) (node (lf 1728663) (lf 17181696060) (lf 1728663) (lf 1728663)) (node (lf 8121131113) (lf 855781789896507442) (lf 8121131113) (lf 8121131113))) (node (node (lf 1581201) (lf 756683907336044560) (lf 1581201) (lf 1581201)) (node (lf 69823350956087) (lf 864785694508711980) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 6272631653468280750094) (lf 876647) (lf 876647)) (lf 3211535)) (node (node (lf 128104984289447) (lf 9371657641756916432920) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 954865383637680186) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 6494019616045590200356) (lf 132506789388457) (lf 132506789388457)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 774702706844860440) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035209) (lf 8855365002464456196160) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 9002812838871671652388) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171595) (lf 1080971123154092056) (lf 1171595) (lf 1171595)) (node (lf 62126769446929) (lf 6715389548831227346974) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353743) (lf 1004396186398179364) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 8707718980185845383210) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5704425491) (lf 123158389325900) (lf 5704425491) (lf 5704425491)) (node (lf 450585) (lf 864783492532666408) (lf 450585) (lf 450585)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (node (lf 140754267570412) (lf 1062963868517138492) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 8412490009117514285188) (lf 819734305072136208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 9371954890327439704108) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 8781695092272004923406) (lf 7047258181) (lf 7047258181)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 11068316686594672508964) (lf 7822257240352062128152) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12249124497688531386436) (lf 109959216463944) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 43431850270727) (lf 86869471944734) (lf 43431850270727) (lf 43431850270727)) (node (lf 132503030800529) (lf 7379535385880762466334) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 1004399485335765034) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 882802288551755824) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12282159239) (lf 139651063988344) (lf 12282159239) (lf 12282159239)) (node (lf 8120705049) (lf 1144006672785178664) (lf 8120705049) (lf 8120705049)) (node (lf 2056415) (lf 7231889363602151653384) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 8781587032269226901566) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515783) (lf 8265042144118633463824) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 900819986133090358) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 96761050169364) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 12819243175) (lf 8265042148516679974936) (lf 12819243175) (lf 12819243175)) (node (lf 131405532717199) (lf 1080987063388209228) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114734831) (lf 8560090982201348735014) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892706439) (lf 1008900885470511148) (lf 13892706439) (lf 13892706439)) (node (lf 958515) (lf 8855337962174994251806) (lf 958515) (lf 958515)) (node (lf 778263) (lf 140752455073840) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 1153029268558086192) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546511) (lf 6862900443329807499280) (lf 10671546511) (lf 10671546511)) (node (lf 137451705688242) (lf 819749698234925100) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 1071931485487333384) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1153052360450097232) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128485) (lf 6198817661073102192664) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 140751447654420) (lf 66528037642281) (lf 66528037642281)) (lf 3375433))) (node (node (node (lf 79791760605869320014209028) (lf 878294296514854936) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 855780697633505422) (lf 954846691940007960) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412305) (lf 1004393985495842824) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856716849) (lf 792726996932493354) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956873) (lf 105564055633984) (lf 9731956873) (lf 9731956873)) (node (lf 4228309043) (lf 1008893186003435550) (lf 4228309043) (lf 4228309043)) (node (lf 2023623) (lf 1062965523690389572) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 140749434224690) (lf 8523833451) (lf 8523833451))) (node (node (lf 1008911880251703440) (lf 8855193839290336739344) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 69823216705567) (lf 8855337969871575646252) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 1153011674090078222) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 128104447385737) (lf 7084306412609045069848) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 9372026955618059157562) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461608) (lf 7674611236765148987428) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 7379517368183718068248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 8855392024062220468288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749317144620) (lf 936838887815741476) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624270987) (lf 1144021517937393688) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333628944) (lf 7822194193255813709854) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132505178546321) (lf 116009483075620) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 8707800044979138199594) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 139651063988300) (lf 1237015) (lf 1237015)) (node (lf 8120705079) (lf 8855301938875533361192) (lf 8120705079) (lf 8120705079)) (node (lf 14564270233) (lf 7231862342004387381256) (lf 14564270233) (lf 14564270233)) (node (lf 17181868268) (lf 1071984262045827132) (lf 17181868268) (lf 17181868268))) (node (node (lf 10846928731713944436742) (lf 9371783738148436525072) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9371810785588751548574) (lf 7084387493895012302902) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852564549) (lf 855774093314916372) (lf 7852564549) (lf 7852564549)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 9371783742546483036184) (lf 11611234469) (lf 11611234469)) (node (lf 61028331806735) (lf 9371873840927309676616) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567834702) (lf 8707908128071660404772) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9961376916589078724614) (lf 1144021518340046878) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 92487031319406406267060242) (lf 8855274911780210950174) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726248130400632852) (lf 1004417077522071594) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 1071953475719888944) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 6715299469142098378768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399019) (lf 954855488033030184) (lf 34638710399019) (lf 34638710399019)) (node (lf 137453853360330) (lf 1153014972222357512) (lf 137453853360330) (lf 137453853360330)) (node (lf 9445881521099197104318) (lf 8781713133058793504830) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26940786663461) (lf 927820693310636048) (lf 26940786663461) (lf 26940786663461)) (node (lf 55530505183301) (lf 1080963973643862070) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 97860561813524) (lf 7449927719) (lf 7449927719)) (lf 3277119))) (node (node (node (lf 11208417415) (lf 107215269134371) (lf 11208417415) (lf 11208417415)) (node (lf 16040583345) (lf 927825091357147160) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 139646433427532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 1062940778772791334) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 864791194952532022) (lf 26939175854089) (lf 26939175854089)) (node (lf 3422855189) (lf 954849988058906654) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038938879508502) (lf 122609505796156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800691) (lf 1153035865627951152) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302681) (lf 7600770206279531741200) (lf 1302681) (lf 1302681)) (node (lf 35738222026797) (lf 8264979109117012951084) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401457348688) (lf 8707745983091911983112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 1153052362329145452) (lf 3326211) (lf 3326211))) (node (node (lf 3288670217) (lf 7084261376612771282968) (lf 3288670217) (lf 3288670217)) (node (lf 5302181895) (lf 9371810782835944980538) (lf 5302181895) (lf 5302181895)) (node (lf 108807456308923179341512744) (lf 6272640672762163413028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375437))) (node (node (node (lf 110511187370117) (lf 878301993096364056) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731336846) (lf 9371954879332323426328) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535388905489) (lf 1044957718224109576) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129454063665) (lf 9002803834970951778346) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187977) (lf 1008911880586788928) (lf 1187977) (lf 1187977)) (node (lf 135802505322675) (lf 1144001175227400222) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 140751650029648) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1153035865762168882) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 12953575611) (lf 1008900880974053420) (lf 12953575611) (lf 12953575611)) (node (lf 1990887) (lf 1153014972625010702) (lf 1990887) (lf 1990887)) (lf 3408153)) (node (node (lf 8560081976655523119240) (lf 7822176175558769311768) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614661) (lf 8265042170506912530496) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992018976014504) (lf 1153014974101405732) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 10994520700901422022666) (lf 6715389545532692463640) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119311039013061) (lf 954868679756578880) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 8560081973902582349860) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261243017) (lf 878307490654584856) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695672361) (lf 7084306415907579953182) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750363153) (lf 116009885581332) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 882798990016872490) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14027202705) (lf 1144019869408149568) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161190) (lf 8264961092519480180776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 140753462091886) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 936856480001851452) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 8264916043329066860560) (lf 1351717) (lf 1351717)) (node (lf 140200686117023) (lf 927836089292013612) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 1044913185855340558) (lf 1925283) (lf 1925283)) (lf 3473695))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 33538124898341) (lf 8855256894083166552088) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 9371954901322555981888) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 140748494700580) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187973) (lf 900827138461597726) (lf 1187973) (lf 1187973)) (node (lf 12953460905) (lf 6863008537417445982238) (lf 12953460905) (lf 12953460905)) (node (lf 8855446076609906933904) (lf 1062965521542905892) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 9003074050948594499626) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893331) (lf 116561319755860) (lf 10268893331) (lf 10268893331)) (node (lf 532505) (lf 8265042157312772997160) (lf 532505) (lf 532505)) (node (lf 1007699) (lf 747672308961034248) (lf 1007699) (lf 1007699)) (node (lf 14093884496544365527102) (lf 140753326932028) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282306727) (lf 8265006115321614434320) (lf 12282306727) (lf 12282306727)) (node (lf 12953575601) (lf 864791189114060854) (lf 12953575601) (lf 12953575601)) (node (lf 15638241445) (lf 91263491948564) (lf 15638241445) (lf 15638241445)) (lf 3195179))) (node (node (node (lf 1543577607) (lf 3506553) (lf 1543577607) (lf 1543577607)) (node (lf 15906250925) (lf 8265006119719660945432) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929432590) (lf 1144024264971583560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1153051257985663012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431691) (lf 1008913530189774888) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089973376620322978) (lf 7600923336363444011038) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118761551708356) (lf 950373882396278832) (lf 118761551708356) (lf 118761551708356)) (node (lf 9224480056519836713138) (lf 8560145030894435418160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 7822104113566684741648) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 1144006672785539112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1153018270757289992) (lf 778319) (lf 778319)) (node (lf 17249067201) (lf 8707908145663846449220) (lf 17249067201) (lf 17249067201))) (node (node (lf 26940786663433) (lf 8265069165716397735952) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 954863184614424630) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 114354578489364) (lf 16577847527) (lf 16577847527)) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 878294295977984016) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819193999) (lf 1143997876692156440) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 1008922872817385556) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 1153029267886997542) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331250702) (lf 878307492936286266) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 303125) (lf 7822347315643144585246) (lf 303125) (lf 303125)) (node (lf 1777815) (lf 17180549180) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 9003074054247129382960) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253521) (lf 6715371526736136437776) (lf 1253521) (lf 1253521)) (node (lf 35738356244511) (lf 7822284272944942678060) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564909264) (lf 8707908112678497615880) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293449)) (node (node (lf 92919941079177) (lf 8264852997332330070040) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 102262635069498) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404841) (lf 8560036937906308562980) (lf 132506789404841) (lf 132506789404841)) (lf 3408207)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 7822194189957278826520) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 1144019866924712000) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 801730897652367396) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793767399558) (lf 927848735823216664) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416572945) (lf 8855193846986918133790) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 129756532932628) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 1071950177185005610) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 1080973874818842696) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 837761897721184296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 1152999579059339272) (lf 5973286937) (lf 5973286937)) (node (lf 17249034477) (lf 1098986069003108412) (lf 17249034477) (lf 17249034477))) (node (node (lf 125905692598437) (lf 6863008529720864587792) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 9371900847131911159852) (lf 12819325087) (lf 12819325087)) (node (lf 8929278100447367282850) (lf 1153025967741452302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 7379535382582227583000) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 927851479636213832) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177901) (lf 8560172045895129923620) (lf 16175177901) (lf 16175177901))) (node (node (lf 94567664795780) (lf 1008895937332641822) (lf 94567664795780) (lf 94567664795780)) (node (lf 106114751766697) (lf 819742001653530654) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 1004399485067329574) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 8560090987698906873904) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159251) (lf 1144037463741677664) (lf 12282159251) (lf 12282159251)) (node (lf 991257) (lf 1008898681950797864) (lf 991257) (lf 991257)) (node (lf 1007643) (lf 1153012773199069192) (lf 1007643) (lf 1007643)) (node (lf 141304358985967) (lf 1153029269497610302) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 127005875314855) (lf 900799095412162576) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1071950177184858132) (lf 16443547845) (lf 16443547845)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 12819243179) (lf 900803493458673688) (lf 12819243179) (lf 12819243179)) (node (lf 131405666967751) (lf 1144027563506122828) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058063) (lf 792724797909237798) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892706443) (lf 837764099630121004) (lf 13892706443) (lf 13892706443)) (node (lf 499763) (lf 864777997927317534) (lf 499763) (lf 499763)) (node (lf 974937) (lf 1062972119417978928) (lf 974937) (lf 974937)) (node (lf 8121131093) (lf 7674728336952530599984) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399822) (lf 9371630615761105649680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 7822239236948668891180) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827023) (lf 936823494652952584) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 1153049061915164752) (lf 17248821441) (lf 17248821441))) (node (node (lf 57727112241161) (lf 1008885489422041104) (lf 57727112241161) (lf 57727112241161)) (node (lf 954873085387358340) (lf 1144014369366933558) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 134148203708436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 89619862323216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583335) (lf 9371873814539030609944) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434569) (lf 1144037459111116896) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 8781695105466144456742) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187983) (lf 1080971125435793466) (lf 1187983) (lf 1187983)) (node (lf 7852236821) (lf 954849990474891294) (lf 7852236821) (lf 7852236821)) (node (lf 1827015) (lf 950373883335802942) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 1044932977064640562) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1843345) (lf 7600815242275805528080) (lf 1843345) (lf 1843345)) (node (lf 69823350956063) (lf 900814488574951468) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 738668408241160206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303)) (node (node (lf 128104447402121) (lf 6346436649659320827928) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1008908579166224442) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 6567806592340562624548) (lf 128108474212521) (lf 128108474212521)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 9371720692151699734552) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769540) (lf 927847084408291392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 1153019372147982372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1400971) (lf 89620399194136) (lf 1400971) (lf 1400971)) (node (lf 11215908654132547092496) (lf 7084324430306089467934) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178595473) (lf 950356289404665892) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347177) (lf 7674728333653995716650) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704458261) (lf 131954482479180) (lf 5704458261) (lf 5704458261)) (node (lf 991287) (lf 7600923341861002149928) (lf 991287) (lf 991287)) (node (lf 14564368537) (lf 6272631650169745866760) (lf 14564368537) (lf 14564368537)) (node (lf 17181917428) (lf 1071971067906097212) (lf 17181917428) (lf 17181917428))) (node (node (lf 1026913085091496068) (lf 7084387473004291375120) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17114325175) (lf 1080958476622889004) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1153051256509267982) (lf 7047258149) (lf 7047258149)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865974057410602) (lf 8264979098121896673304) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12249124504285802504266) (lf 8265069196502723313736) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574799) (lf 8707800041680603316260) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789811215) (lf 89620801847326) (lf 43432789811215) (lf 43432789811215)) (node (lf 8855301943827363070096) (lf 837756397210255390) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 64327135043605) (lf 116009885728810) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 936845484885508144) (lf 1990771) (lf 1990771))) (node (node (lf 6715326495144419672198) (lf 5829855753602429288464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120508441) (lf 8265069178910537269288) (lf 8120508441) (lf 8120508441)) (node (lf 1728715) (lf 7674611221371986198536) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 1153035866567475262) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127005875298439) (lf 8855337954478412857360) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 900819989085880374) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 936845484885409812) (lf 1892455) (lf 1892455)) (lf 3227955))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 11879637135) (lf 8855337958876459368472) (lf 11879637135) (lf 11879637135)) (node (lf 131405532684431) (lf 123153356161100) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 882796790993616934) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892837519) (lf 1008913530458210348) (lf 13892837519) (lf 13892837519)) (node (lf 4094058533) (lf 900806794946347038) (lf 4094058533) (lf 4094058533)) (node (lf 974919) (lf 116010422599730) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 8560226095687728234544) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 7084261372214724771856) (lf 12819095703) (lf 12819095703)) (node (lf 137451705688234) (lf 9371765739143089799212) (lf 137451705688234) (lf 137451705688234)) (node (lf 12986944728738600517712) (lf 1098953083654209544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139))) (node (node (lf 2751766537) (lf 6346391613663047041048) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 140753058463764) (lf 62129453998121) (lf 62129453998121)) (lf 3408201))) (node (node (node (lf 110511187370119) (lf 774708756306296856) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731369638) (lf 9371900836136794882072) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434513) (lf 1004399483054063624) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 7674638261661448142890) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059465) (lf 107215269232704) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228309031) (lf 9371954882630858309662) (lf 4228309031) (lf 4228309031)) (node (lf 1630359) (lf 140751649931332) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 8560145031993947045938) (lf 8523833403) (lf 8523833403))) (node (node (lf 303139) (lf 756683910288834576) (lf 303139) (lf 303139)) (node (lf 69823216672799) (lf 900814491527741484) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 747675607495917582) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 128104984289417) (lf 7379454317788934766616) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135164195684672269221896) (lf 1144016568390189114) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 8560054952304818077732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 819738700165857304) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 954868682172563520) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016382146554406048989228) (lf 1044925280483246116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 756694358199435294) (lf 13624500363) (lf 13624500363)) (node (lf 11879686313) (lf 8264916051025648255006) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898670280) (lf 122606552842276) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347121) (lf 8781587021274110623786) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080579607) (lf 1008919579315667022) (lf 2080579607) (lf 2080579607)) (node (lf 3691323417) (lf 864783495485456424) (lf 3691323417) (lf 3691323417)) (node (lf 761931) (lf 8560027915313891016712) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 1099005860212703292) (lf 2089087) (lf 2089087))) (node (node (lf 10847144912192706764834) (lf 7379562399781945344016) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1581121) (lf 8264979114614571089974) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 936838887815544852) (lf 6778560549) (lf 6778560549)) (lf 3260711))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556295) (lf 954873080219074632) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584177088541573222) (lf 8781695104366632828964) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9961593089371192508422) (lf 819747502097350696) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 102816619585683) (lf 837756400163045406) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974708232082422267924) (lf 1062965521945559082) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846332147) (lf 1098975073886765104) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893321) (lf 6862873421732043227152) (lf 10268893321) (lf 10268893321)) (node (lf 34638710399003) (lf 8855446054063609479208) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321749) (lf 792708305234821128) (lf 6510321749) (lf 6510321749)) (node (lf 9445881518900173848766) (lf 1153051259730493502) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2751782949) (lf 1008885487811264528) (lf 2751782949) (lf 2751782949)) (node (lf 42336097181701) (lf 100063611813942) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 855781789896425492) (lf 16040927463) (lf 16040927463)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 13087211555) (lf 13356032135) (lf 13356032135)) (node (lf 16040468623) (lf 954846689524023320) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 8855446074954330406990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 1071947978161750054) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 878307492667850806) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852154901) (lf 1008893184392658974) (lf 7852154901) (lf 7852154901)) (node (lf 1777875) (lf 127557509644348) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 8707908134668730171440) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 8264852992934283558928) (lf 1302673) (lf 1302673)) (node (lf 4094124077) (lf 837764096744439852) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457315920) (lf 1153029265873731592) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935)) (node (node (lf 7046832169) (lf 7379409281792660979736) (lf 7046832169) (lf 7046832169)) (node (lf 13893181639) (lf 8265042167208377647162) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 6494001601647080685604) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391821))) (node (node (node (lf 110512261111941) (lf 878304192119652376) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176328683662) (lf 1080947481506611224) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192781) (lf 1062965519663857672) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 1153018273038991402) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456905) (lf 1008913531800387648) (lf 11879456905) (lf 11879456905)) (node (lf 135801968418983) (lf 7084324435803647606824) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 140752455336016) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 882809985133166652) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 7379472327789397770256) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 1080958476085723180) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892547) (lf 792711603769704462) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 1044928033423917192) (lf 8264898033328603856920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 8855337980866691924032) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 6567833613938326896676) (lf 7449976939) (lf 7449976939)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 10994736881380184383522) (lf 6862963498122637312024) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035269) (lf 1008911876090331200) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 8707655926492527198244) (lf 16846266603) (lf 16846266603))) (node (node (lf 6198790635083801870468) (lf 900827138058944536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416605713) (lf 7379454321087469649950) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 116010422517780) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107185) (lf 936842186350624810) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114910844559497) (lf 1144021520621748288) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107989974220161174) (lf 819747499211669544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 6272532570977943535624) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 1044942872669356092) (lf 16846315707) (lf 16846315707))) (node (node (lf 3020234789) (lf 8855211853688846254096) (lf 3020234789) (lf 3020234789)) (node (lf 12819325111) (lf 8265096202707324796972) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 1062927584633257998) (lf 1990851) (lf 1990851)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 819738703118647320) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 1080969471739166784) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 8707718976887310499876) (lf 15906726061) (lf 15906726061))) (node (node (lf 11611021445) (lf 107212987531294) (lf 11611021445) (lf 11611021445)) (node (lf 16174686377) (lf 7084369466302363254814) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898621072) (lf 1062972118612672548) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419117745) (lf 1153051258388316202) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893319) (lf 1080987068958376032) (lf 10268893319) (lf 10268893319)) (node (lf 991297) (lf 900812292504485928) (lf 991297) (lf 991297)) (node (lf 679963) (lf 8560036922513145774088) (lf 679963) (lf 679963)) (node (lf 14093884494345342271550) (lf 1099009158747635772) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11342766215) (lf 8855301925681393827856) (lf 11342766215) (lf 11342766215)) (node (lf 17248559295) (lf 7600923349557583544374) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 792726996127137812) (lf 16443613413) (lf 16443613413)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 8855301930079440338968) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644899552838074382) (lf 1008919572671742028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 1153052357497307172) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113809185431687) (lf 107213658980392) (lf 113809185431687) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 7822284265248361283614) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134154915848402) (lf 1004417077924724784) (lf 134154915848402) (lf 134154915848402)) (node (lf 2007157) (lf 8707718983484380266544) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 8264825971336519286800) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 6863008545114027376684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1040479) (lf 801715504489578504) (lf 1040479) (lf 1040479)) (node (lf 141304358904033) (lf 1153051260133146692) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727649128487) (lf 8855364976076177129488) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 1008906380142968886) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 127550328635412) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 878307490117713936) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583339) (lf 7822347312344609701912) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434573) (lf 1080980466855444564) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 8560226090190170095654) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750792) (lf 107214866579514) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 958501) (lf 927828392710619166) (lf 958501) (lf 958501)) (node (lf 1728711) (lf 17181597756) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 1153051258790969392) (lf 16577781943) (lf 16577781943))) (node (node (lf 1581209) (lf 7084306408210998558736) (lf 1581209) (lf 1581209)) (node (lf 69823350956091) (lf 8265006130714777223212) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 8781695088973470040072) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 128104447402149) (lf 8855148807692109463576) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 1144016568389828666) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 8781397866791225835556) (lf 128108608430249) (lf 128108608430249)) (lf 3440975)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 8264916047727113371672) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 7822347334334842257472) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 7010564478907416199204) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62126769446953) (lf 756691606870229022) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 1004393987374891044) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 1098971775351881770) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 115460667523219) (lf 109964249989192) (lf 115460667523219) (lf 115460667523219)) (node (lf 532535) (lf 9371783751342576058408) (lf 532535) (lf 532535)) (node (lf 8120901657) (lf 74770817384456) (lf 8120901657) (lf 8120901657)) (node (lf 16846332141) (lf 140750642249788) (lf 16846332141) (lf 16846332141))) (node (node (lf 774711505958748292) (lf 7084369458605781860368) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325179) (lf 8855446056262632734764) (lf 17114325179) (lf 17114325179)) (node (lf 7315726437) (lf 7674728318260832927758) (lf 7315726437) (lf 7315726437)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 837753098675372056) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947140) (lf 1008916274136842312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 8707745998485074772004) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 9371765731446508404766) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 1044957720237375526) (lf 1990867) (lf 1990867)) (node (lf 9445818464107209818288) (lf 1153019372953288752) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671546503) (lf 131954482544752) (lf 10671546503) (lf 10671546503)) (node (lf 4362412057) (lf 1080956277062467624) (lf 4362412057) (lf 4362412057)) (node (lf 104576584825608356753915930) (lf 6494019600652427411464) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358985919) (lf 8560226103384309628990) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12282290311) (lf 7600959357463881646096) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 864791192066850870) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 140748897206292) (lf 16443547813) (lf 16443547813)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 11879669903) (lf 7600959361861928157208) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967695) (lf 1008922871206674508) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 8560081975002093977638) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480967) (lf 954857689941966892) (lf 10671480967) (lf 10671480967)) (node (lf 417829) (lf 9371810767442782191646) (lf 417829) (lf 417829)) (node (lf 729111) (lf 1099000916437008432) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 8560172052492199690288) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 6198817656675055681552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001260109995) (lf 8264961094718503436332) (lf 138001260109995) (lf 138001260109995)) (node (lf 2089183) (lf 1044909887320457224) (lf 2089183) (lf 2089183)) (node (lf 1157564758318907584) (lf 8781713142954398154832) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 3288670245) (lf 1080943083460100112) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 7379562422871689527354) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 17180360724) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 79791760605869319544422404) (lf 107212048367632) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040386703) (lf 8265096191712208519192) (lf 16040386703) (lf 16040386703)) (node (lf 44535523123217) (lf 1144046255204139120) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 1153051258119880742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456911) (lf 107214866939962) (lf 11879456911) (lf 11879456911)) (node (lf 7852040213) (lf 9371900839435329765406) (lf 7852040213) (lf 7852040213)) (node (lf 2023647) (lf 1004417078864248894) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 1062947375842558002) (lf 2056315) (lf 2056315))) (node (node (lf 1843393) (lf 7822176171160722800656) (lf 1843393) (lf 1843393)) (node (lf 34638576148511) (lf 7600959372857044434988) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 7674584203072756809742) (lf 1892581) (lf 1892581)) (lf 3293455)) (node (node (lf 97318121808009) (lf 6715371531134182948888) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 9371954898024021098554) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 765702100633337892) (lf 132506789159081) (lf 132506789159081)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 6863008534118911098904) (lf 12550758539) (lf 12550758539)) (node (lf 7969930299079227113608) (lf 9371873836529263165504) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 855774093315112996) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 107212585238552) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333661736) (lf 7379472335485979164702) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132506252353737) (lf 1004399484933111844) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 8560172049193664806954) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704425477) (lf 10939727948) (lf 5704425477) (lf 5704425477)) (node (lf 4362526761) (lf 7822284270745919422504) (lf 4362526761) (lf 4362526761)) (node (lf 15101272265) (lf 6493992579054663139336) (lf 15101272265) (lf 15101272265)) (node (lf 17181917420) (lf 140751447654460) (lf 17181917420) (lf 17181917420))) (node (node (lf 1026915284114751620) (lf 7379535378184181071888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551833759) (lf 9372026947921477763116) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 801730896981164052) (lf 7315693637) (lf 7315693637)) (lf 3162407))) (node (node (node (lf 1122437) (lf 3539313) (lf 1122437) (lf 1122437)) (node (lf 11879686315) (lf 8855274908481676066840) (lf 11879686315) (lf 11879686315)) (node (lf 12249124504285802504260) (lf 8855365006862502707272) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826438324303) (lf 8781587017975575740452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789794827) (lf 86869472206878) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466419) (lf 7822257243650597011486) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 122606955495466) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 1044931877553012784) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 6198790635077291409424) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 927833890268758056) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 8560054936911655288840) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 8707908142365311565886) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322021408760414342) (lf 900799098364952592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 927841584031563830) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1062946276330831892) (lf 7449944167) (lf 7449944167)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 16040468647) (lf 900803496411463704) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 1144037459110920268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 936839987327369254) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600770206283894702214) (lf 94568939716652) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094058517) (lf 9371846796239801221150) (lf 4094058517) (lf 4094058517)) (node (lf 581655) (lf 116011630624828) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 8707800048277673082928) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819095695) (lf 7379409277394614468624) (lf 12819095695) (lf 12819095695)) (node (lf 137451504287914) (lf 7084387488397454164012) (lf 137451504287914) (lf 137451504287914)) (node (lf 12986944728738600517712) (lf 140746615652360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 1153051262549065832) (lf 3252619) (lf 3252619))) (node (node (lf 7046766629) (lf 6715326495137909162008) (lf 7046766629) (lf 7046766629)) (node (lf 5302198343) (lf 8855301948771138011194) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 140753326931988) (lf 66527500509225) (lf 66527500509225)) (lf 3424585))) (node (node (node (lf 110512261111943) (lf 878296495538143256) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071953479747289230) (lf 8855446045267516456984) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750395977) (lf 116007604027400) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 8560081977201117233194) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026940559) (lf 927848738507571264) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841255) (lf 1080950780041494558) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 140752455237700) (lf 2023575) (lf 2023575)) (node (lf 8255266875) (lf 8707718984583891894322) (lf 8255266875) (lf 8255266875))) (node (node (lf 319523) (lf 9371702673355143708688) (lf 319523) (lf 319523)) (node (lf 11732417495893935570974) (lf 9371846803936382615596) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1876131) (lf 765690006005432334) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 792726454291169416) (lf 756688305382555672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485877768) (lf 900825483691229248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 8707628904894762926116) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 7600878297068635340824) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 9371900858127027437632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429720636300764741676) (lf 1062939679261163556) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187979) (lf 878304192522305566) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 8855211861385427648542) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322158224) (lf 950373881590972452) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507057660081) (lf 1153035865225297962) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691192343) (lf 113262784872526) (lf 3691192343) (lf 3691192343)) (node (lf 8120623145) (lf 9371810772940340330536) (lf 8120623145) (lf 8120623145)) (node (lf 1007709) (lf 8707601867903835865096) (lf 1007709) (lf 1007709)) (node (lf 69827243729007) (lf 140753058463804) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10847144904496058220550) (lf 864770298393133072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356260913) (lf 837769594302578742) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906709733) (lf 1071946878649925652) (lf 15906709733) (lf 15906709733)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 15906218155) (lf 864774696439644184) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929465414) (lf 8855446071655795523656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 1153049058962374692) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9961593097067841052682) (lf 837761900606865448) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 133603213631667) (lf 9371783745845017919518) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726246480931749908) (lf 140752455024682) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 140749300006960) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877001) (lf 7084234350616960499728) (lf 14563877001) (lf 14563877001)) (node (lf 33539064487979) (lf 1008898683561574440) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 7231916385199915925512) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 8560226106682844512324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 1080943082922934288) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042086981) (lf 8265069186607118663734) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 1098976173398310932) (lf 16577798375) (lf 16577798375)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 734170311808974864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819194023) (lf 1008889885857775640) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 1008919574282502222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 1098969576328626214) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398543) (lf 1008906378532012067) (lf 44533509398543) (lf 44533509398543)) (node (lf 499749) (lf 1080950779504328734) (lf 499749) (lf 499749)) (node (lf 1827033) (lf 129756532932668) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 8781695110963702595632) (lf 17114783987) (lf 17114783987))) (node (node (lf 1581215) (lf 8855148803294062952464) (lf 1581215) (lf 1581215)) (node (lf 4362575917) (lf 7379562415175108132908) (lf 4362575917) (lf 4362575917)) (node (lf 15101272273) (lf 8560226073697495678984) (lf 15101272273) (lf 15101272273)) (lf 3178761)) (node (node (lf 57727649128457) (lf 711652309108768792) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 900822188109135930) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 6567788577942053109796) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457357))) (node (node (node (lf 92919001391241) (lf 864774695634100248) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 9372026936926361485336) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 140752454746120) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 8560090984400371990570) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940553) (lf 1080971125838446656) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 774711502937882664) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1062977069569114216) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 1044939574134423612) (lf 2056379) (lf 2056379))) (node (node (lf 1368227) (lf 774698305845559312) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 94566053675052) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1153018271159943182) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 1044931881915957384) (lf 8855193843688383250456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 110514274869385) (lf 900825486644019264) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 792723698397610020) (lf 7315742795) (lf 7315742795)) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 10994736873683535806474) (lf 7084324427007554584600) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455598217) (lf 1080969471202000960) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 9002803831672416895012) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379382255801213173892) (lf 89620398833688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446957) (lf 756691603917439006) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 14160461844) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 1044928579018129450) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14027202705) (lf 109964249628744) (lf 14027202705) (lf 14027202705)) (node (lf 1107986125593821334) (lf 7084387486198430908456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288921) (lf 6493893499862860808200) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 1062957271447273532) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 774698308798349328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 8855392013067104190508) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 1071934784022216718) (lf 1990819) (lf 1990819)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 9371765728147973521432) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576127045770) (lf 9372026958916594040896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177957) (lf 1153025969217847332) (lf 16175177957) (lf 16175177957))) (node (node (lf 1417361) (lf 927848736225869854) (lf 1417361) (lf 1417361)) (node (lf 16174817457) (lf 8264961087021922041886) (lf 16174817457) (lf 16174817457)) (node (lf 696403) (lf 140751649669156) (lf 696403) (lf 696403)) (node (lf 9445818464107210014928) (lf 801737494722134064) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282175639) (lf 123156242038880) (lf 12282175639) (lf 12282175639)) (node (lf 335897) (lf 9371846801737359360040) (lf 335897) (lf 335897)) (node (lf 1007691) (lf 8707610875103090622472) (lf 1007691) (lf 1007691)) (node (lf 115457101795695841518534718) (lf 140753461166140) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503532199) (lf 864770301345923088) (lf 15503532199) (lf 15503532199)) (node (lf 17248559281) (lf 7822284278442500816950) (lf 17248559281) (lf 17248559281)) (node (lf 15906676933) (lf 93462515236884) (lf 15906676933) (lf 15906676933)) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 1062946280693907620) (lf 864774699392434200) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967755) (lf 1080977167783411788) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 765703200144965670) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 819749701120606252) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 8265006123018195828766) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134154714497220) (lf 1044957720908464176) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121131123) (lf 8781505959779352690736) (lf 8121131123) (lf 8121131123))) (node (node (lf 10551960965571011592206) (lf 8855121781696298680336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124557991190806554) (lf 7084369473998944649260) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778271) (lf 855758700152324104) (lf 778271) (lf 778271)) (node (lf 17248952545) (lf 8707908152260916215888) (lf 17248952545) (lf 17248952545))) (node (node (lf 2751782921) (lf 954842293893496848) (lf 2751782921) (lf 2751782921)) (node (lf 117111478853765) (lf 9371954895824997842998) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 129749620326420) (lf 16577781927) (lf 16577781927)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 107212048007184) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419471) (lf 8855364980474223640600) (lf 16040419471) (lf 16040419471)) (node (lf 44535523155985) (lf 1144030862041350228) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946281) (lf 1153035864956862502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023082331250696) (lf 954870335869190202) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 958485) (lf 9371873817837565493278) (lf 958485) (lf 958485)) (node (lf 2023635) (lf 17180647484) (lf 2023635) (lf 2023635)) (node (lf 1144050111280365750) (lf 1153052358302613552) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1843353) (lf 7379454313390888255504) (lf 1843353) (lf 1843353)) (node (lf 35738356211743) (lf 8855301941074556616748) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 1153051256106614792) (lf 876645) (lf 876645)) (lf 3162383)) (node (node (lf 97318121824393) (lf 711652312061558808) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 927843785873408058) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 1153012775078117412) (lf 132506789388489) (lf 132506789388489)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 8855211858086892765208) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 8265069192104676802624) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 8560090981101837107236) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 1008913529116033048) (lf 2885804043) (lf 2885804043)) (node (lf 62125695639569) (lf 9371702681051725103134) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858284177) (lf 950352990869733412) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363505) (lf 140748897353770) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46730922074131) (lf 123156241842252) (lf 46730922074131) (lf 46730922074131)) (node (lf 450601) (lf 7379562412976084877352) (lf 450601) (lf 450601)) (node (lf 15101272277) (lf 936823494652624904) (lf 15101272277) (lf 15101272277)) (node (lf 17248985325) (lf 1044949469739221052) (lf 17248985325) (lf 17248985325))) (node (node (lf 1026915284316102818) (lf 8264961079325340647440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200551866527) (lf 1008900882584829996) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852597349) (lf 1153035863346249742) (lf 7852597349) (lf 7852597349)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 7600896311467144855576) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249052440094493458500) (lf 1080973869248512072) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080994218402152620) (lf 1153029267752779812) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43431850270731) (lf 1080971123556745246) (lf 43431850270731) (lf 43431850270731)) (node (lf 132504104607913) (lf 7084387480700872769566) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728659) (lf 140752454991910) (lf 1728659) (lf 1728659)) (node (lf 9445818464106941382832) (lf 855780690384879664) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282224791) (lf 1144046259834699888) (lf 12282224791) (lf 12282224791)) (node (lf 8120705065) (lf 92367030419496) (lf 8120705065) (lf 8120705065)) (node (lf 1827019) (lf 765686707470549000) (lf 1827019) (lf 1827019)) (node (lf 141304358953151) (lf 8707800055974254477374) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15503646887) (lf 7822320286348798918672) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 801737494051029012) (lf 15369543845) (lf 15369543845)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 16040468651) (lf 7822320290746845429784) (lf 16040468651) (lf 16040468651)) (node (lf 113813078204559) (lf 116556286296140) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 1153018272770555942) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955783) (lf 954870334929666092) (lf 113810124955783) (lf 113810124955783)) (node (lf 417813) (lf 900806791993557022) (lf 417813) (lf 417813)) (node (lf 680007) (lf 140751649767472) (lf 680007) (lf 680007)) (node (lf 16443547861) (lf 8707746005082144538672) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 6346391609265000529936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 104466155454634) (lf 8855256905078282829868) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826975) (lf 1062924286098374664) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 1153051260938453072) (lf 3162371) (lf 3162371))) (node (node (lf 26940786647049) (lf 1143993478646005776) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 864793388137316410) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 140750239547412) (lf 66528037642313) (lf 66528037642313)) (lf 3342661))) (node (node (node (lf 79791760605869320014209030) (lf 878288798956634136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040583311) (lf 8855392002071987912728) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192783) (lf 1004392885984198664) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 6567833617236861780010) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940559) (lf 900827140743299136) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 8855446048566051340318) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 140752455188542) (lf 1826967) (lf 1826967)) (node (lf 8523833459) (lf 1098976173398392882) (lf 8523833459) (lf 8523833459))) (node (node (lf 15101075609) (lf 8264898028930557345808) (lf 15101075609) (lf 15101075609)) (node (lf 69823216705591) (lf 8265042159511796252716) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 8707601871202370748430) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 128104984289445) (lf 6862945483724127797272) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 1080966173204283450) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 7010528450110397169700) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 7084369463003828371480) (lf 15772115115) (lf 15772115115)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 882795691481989156) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 1144003925751349272) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 774706002426953758) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085524113) (lf 950357388916310052) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856689) (lf 8560226092389193351210) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182981044251920580612) (lf 13087211596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362526745) (lf 8265006128515753967656) (lf 4362526745) (lf 4362526745)) (node (lf 15101272217) (lf 738665109706276872) (lf 15101272217) (lf 15101272217)) (node (lf 16779215084) (lf 1062977062656868412) (lf 16779215084) (lf 16779215084))) (node (node (lf 1368103) (lf 837748703581650960) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1144008871808794668) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 90163980304404) (lf 7315693605) (lf 7315693605)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 837753101628162072) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 927851482454802504) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 1153035864822644772) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43432789794823) (lf 107212987891742) (lf 43432789794823) (lf 43432789794823)) (node (lf 3959873587) (lf 8264979101420431556638) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 950373881993625642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111830139851395719213236274) (lf 1062946276330930224) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677893641) (lf 6346364587667236257808) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399027) (lf 9371873823335123632168) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 8707628889501600137224) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 8781695118660283990078) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 9371846788543219826704) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 1008906378532192310) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 140749299908628) (lf 7047274535) (lf 7047274535)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 12819243151) (lf 9371846792941266337816) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 131949449314380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 1044926379994873894) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187857) (lf 107213927415852) (lf 1187857) (lf 1187857)) (node (lf 7852236851) (lf 927828389892030494) (lf 7852236851) (lf 7852236851)) (node (lf 974871) (lf 116012436029500) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 8781587024572645507120) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581552427150) (lf 711647911062257680) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575931) (lf 7822257251347178405932) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457348696) (lf 1153025967338799112) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 1153052362060709992) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 6862900447727854010392) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 864793391090106426) (lf 6912860231) (lf 6912860231)) (node (lf 108807751488355205487820840) (lf 140753461166100) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457353))) (node (node (node (lf 92919001325701) (lf 819744752580083736) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731369614) (lf 1008889887468552216) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843418185) (lf 122604673794056) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 8707655929791062081578) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559503) (lf 954870336271843392) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841239) (lf 9372026940224896368670) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002143725928598) (lf 1062965524495695952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 1153025970157371442) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 6715389541134645952528) (lf 352291) (lf 352291)) (node (lf 106115691405495) (lf 927836086473424940) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 8707628892800135020558) (lf 1925351) (lf 1925351)) (lf 3375385)) (node (node (lf 1044931881915957412) (lf 7600815246673852039192) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485861384) (lf 7600959383852160712768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110232232) (lf 9002776810074652622884) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 7822239225953552613400) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 13429734148748914294828) (lf 1071946878650122276) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 11611021451) (lf 864780749256523806) (lf 11611021451) (lf 11611021451)) (node (lf 11879686289) (lf 774706005379743774) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360086160) (lf 1004417077119418404) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314385) (lf 8707908131370195288106) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080563207) (lf 1008922877850550356) (lf 2080563207) (lf 2080563207)) (node (lf 8120623129) (lf 900812289551695912) (lf 8120623129) (lf 8120623129)) (node (lf 761883) (lf 8781388844198808289288) (lf 761883) (lf 761883)) (node (lf 14093884496544902529118) (lf 1071986461069115452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 7600923328666862616592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 9371783759039157452854) (lf 4362592305) (lf 4362592305)) (node (lf 16443580645) (lf 1098968476816801812) (lf 16443580645) (lf 16443580645)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 7600923333064909127704) (lf 11879686309) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 1008916275747618888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584177088541573198) (lf 8781713118765142343716) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9961593097067841052678) (lf 878307491728326696) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 133602945163411) (lf 7379562407478526738462) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704738771141) (lf 116010288382000) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 7231979457584931782704) (lf 16577880243) (lf 16577880243))) (node (node (lf 118757524684936) (lf 7379382255796850196496) (lf 118757524684936) (lf 118757524684936)) (node (lf 34638576115755) (lf 9371954888128416448552) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 8560081958509419560968) (lf 6241820749) (lf 6241820749)) (node (lf 17249067249) (lf 8707800059272789360708) (lf 17249067249) (lf 17249067249))) (node (node (lf 57727112241189) (lf 79172890886160) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 927841586850152502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 140749434142740) (lf 15638257863) (lf 15638257863)) (lf 3473729))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 1122313) (lf 1122313)) (node (lf 11476983951) (lf 1080947480969445400) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 1080977168320561230) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 140748628918310) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 1008913531129298998) (lf 44533509398537) (lf 44533509398537)) (node (lf 499733) (lf 86869472280606) (lf 499733) (lf 499733)) (node (lf 1777863) (lf 129757338239036) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 1153049059767681072) (lf 16577880247) (lf 16577880247))) (node (node (lf 1843359) (lf 711647914015047696) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 864785691555921964) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 8707800026287440527368) (lf 17248821465) (lf 17248821465)) (lf 3211529)) (node (node (lf 7046766601) (lf 7600770210677578252312) (lf 7046766601) (lf 7046766601)) (node (lf 13490512007) (lf 9371846811632964010042) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 747687702123823140) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3539277))) (node (node (node (lf 110511187435657) (lf 864780748853870616) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 1143997876692516888) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418129) (lf 140752454795278) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 8707664936990316838954) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1450129) (lf 105564055994432) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 7084369471799921393704) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 140753059438696) (lf 8120901717) (lf 8120901717)) (node (lf 17114816755) (lf 1062953972912341052) (lf 17114816755) (lf 17114816755))) (node (node (lf 1400995) (lf 7600833256674315042832) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 8265069181109560524844) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 882783596854083598) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 1044931881915941000) (lf 756688308335345688) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 7231916400593078714404) (lf 7315742763) (lf 7315742763)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p30245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcc7b350218a9a4082694c6d30dae13dc3e2c127168d1dce3e287729a3f359468f81bf1a511f8642687e0a1430a341458984a13f1d1c84350978a9a425a84ec5d50a1201941ea846d07e9425e39f86510e7120c6419883089830f142604f7f891a3e8257ec37115f715147bf437f86fe425a4f5cafd15f605944f5509b8a9e04bc0ab50998e920a9c1d44303815a0382180c30109ea0c0a838d0710dd53dfe7bf8148a12f1b8c32449eb865627aa324c54d0e861922810c38920412bee57e832515f542562a286d506ca1bcc1488721212740ac1d050918bba20f27e7c4a91f9d1ed642487b4a11f129c1db84b4a11b00d4055508b8cae422636e86e10b1540fe295903e898b12a428984c4a10f152424a85150ac51f0e3e287c2a10b214c3f3c8330fcd420e2a086d70de60dbc39090490aad420608981388aa7140c2408552a0fb1bf483e507f895a14e283ec38506a20d4c15e903ca0f717042f950798906018c68750779ebe009a83ac6f90e2541ce249845aa0e3134c1fa505d80c604e2404c503090615523bec7bd0f822134405877d101241740a4503ba076046c40681490f0f1f143c3506f900a1dee420877aa0db1bf4389506b8f7a1f04426880b0efa20240a4851f0aad40ae815884aa0a341443be504d8e021bfc2c547858f0a41341d0506989521312833c1212065419625484c0a0c71bdc389506190162022829c54d0dee414a046c11b2065022e045800d0119417e318867ca0bb13342ab505b856e3bc282cc6570cba162a82bc4a720ab044c25c50538ca21cd2324c6f70e6d190e32186490b1540be2a2902ea0a32134400502f8aae2004426877d109640ba827c809209b202c3e0504b8246049401350499002411e426884aa08b151436d83690e41410e4008f6ca0830b7c09c503f8a8a1b6c1b98720a07b085c2c5503b8a0e155a81cc3db083540de28087ef894e14ec3f750338a8e0d8c0a181488fdf044c81947d38fde21243e947f190821fc281ac4a709f640ce25c90318bbe3db23bcc7ef10921de2817c14909ae1c82816c80b0f09210e404880b108540ae42687bca053049c3718304830f00cc0c350278a22130a812c06b0f2b1e54422875ca04717242e384f6a0431c0c37187369ffb05f42e48ffca03f167c2f8501d8b423e7c2fa501b8b3a18ba80cc609012608f410c419b85e616e40cd50178c0240527d2c4df09c23e9280ac08f040d404e17d84f6833705cc0dd819aa023060435e82c4a01f060436082c48f9b1ffc3e6500d9fe21e22805c5bd0b15402611a8218a007199c801481f8cce207a803c3df004d40161d684b307813d763008f5ca00717ec30c50018a2213da7ffc59d0be13ff602d81b49ff71ebc40cc83910313fe63d287551f791d3e3a7800a8ea71d4c0054ff78cde175a411c839104516667f1829887870eb42cc84b30785207e2fd85b5103d064e0bd8192903f18642b5881f108a203a0c9c5a303253fd60bd819280af015c27b43d1875e0f427f9c05b09ed3f0630c82951042211c3d6418f82f6063a413c17b1f81187e30f875b8eb6209a7f8c8450f2906360bd821b03193fbe0bd803f0b5e064a7f6c17b031b00ec0c64feb82f616b401d81928f3316ec2f847518f2a1d4440f86188eab1d543cc4fe98bfe08127f3c6050c0e14e27f2c2951fc71e5442287aa8367162c01381b30b16009c3728fe182620c220cac17b0b5a1af40ca801105893f7e3cb87a3908e1e8a7eec5ad1fb305ec7ec4fdb82f606527ecc03b03293f5e1d7803f0b5e0f321e7c3af007e16bc1e74fd582ea066a7e9c17b0b46063a3d0c8450f413f4627183089f9f14442624fcd90721f2a7e5c6bd058d3f260bd818c9f8f05ec01f85af03213f16411878d90721e327e1c61101360862687cd0f05be352a7e0c5ad0d7a0b1c008819490231d54408856a9f7f1e84422881e9f7b05dc024819c9f771dbc7dcc84d0ef91c462d387109f6f2bd44e680b318bd3ed635e86d09f673edc7da8fb308ee11844e24fb79f6e3ecc4d9846513593ede7db8c2f08ce30d27dbc47f08e630aa4f6c32f06320cc44f64fb5890a11e42368c469f6726e44de846b13553ec602285b703393ebe4a486cb12853eb65fe832314a93eae0fe81f50b4617ba7d4c09b0a713e9e2c5864b0c5d3e962a4855f0aba1cd429b84548bf317e45428ad30ba22b423ebc8330fad17e62fc8a8d0b9e2a2a2fcc5d30baa2bd22fbc5f90ada17da7d1c5490952143c27b4fa18a963e2a6ecc17502e605dc6ec4f9f88120fec27b4f9d8c16198a20ec7070e0a162a20bc41d09be105a7cdc17b0b5e06527ccc72f0e99182e306860b0a713e5e28c813e8bbf200c2eec8490fdd15962ef85650bb93e56210842e9f27109422e44d189ae13443904f918dfa3e3e10583529f1b15242458f8b87b6116a7c4c3db0a92122c22b4f878e061ce27c2c6fd0e2d3e0e2a686e30e061cf413383529f03151c0a186f302963dfe3908785101621527bec6e50b153dee2da86010c793de609481569eef062c2f581f69eeb167c2f74f738c4a18b42c54f71810610627b7c66d0cd23c5a7b6c54109f614ec2ab4f6b9ed60c8c1888bac9ed7291c7b4c30d14493d9e09081489ecb14f423e842e9ec7150424385070ab53d8629e854108fa141c2a94f5f812a14e27aec177067208127adc173030d) (ReplayFast.packedGroup 6 0x20143ff8803140e146489c83b50832173436586eb1a5213a47cb431d96c62d945b38b6922c225e424384fb0a7615544068773100617743ed88010fc2281c89b808313d60acc147831d214a3b645a390db0e9944de5af8b6316ce45844bc8487140e146429d84fb22a643cc20a83b5226d454e5038519015a02cc5b083db08ae105420f9152a2cf18cc221844109aa45962948146a2c70f6c250516182c6281a8afc12706262d1a8aec6030c5d456e02781f6a2b313c422e51278dee1cfc893511780c6445a8abc5370e2d4556059882ea2a70ed47b2515186e243023fac03d079904762a2811d0db61fd442a871ea29f10f4842871ea29b024405550db8dc6436a8a5c7d507e50fde28586c5098e0ed437483f6a29306ac37285caa28f00e404351458dc60e5439e513b8dfa44ea87ac14321e9450e0258086a26b1b5489a5141823644fe059884ca27b1f9c3c1513b8e2a1c4c29c85a50c0e18ba887c507221d44e62ee91378d9612d289ac6330e3d44ce1c890aea263149c38f512f8a561c82896c21506a544ae7af80aaa07f3ee48238f67a07e3d9a894c7410dee449e37183930e6d44962878562a247162c322c4230c8a1152890c5fb0b1a176430d880f901e205a88fc6d50e3d1f4e3e984b4a23b1e043f2884ca1031404840511b8236420288cc0350156005c04351178a0e173c1fb83f509aa134c09c84b30dd5445637991138daa1c82888c60b08a2109a887c11321d943ce1e983db21e544361ea843ea1e743cc5b0510b80720f2a884c5cf20e13e060988f80a20f1b1438b45df8bbe12d2882c8011f72051a881d0490aad44062ee88030aad43fe3ee87f2a1db14ec87650fd896e17744018554940f2da41958a06a1f704a401350f98a0e0ae287bc5ab079943d6379836d15f543ce210843ea1e314a421f50ef8b263d6a876c5551006177480447f9825204323abc7570ff143562d083cca163068c13c50af83460c227f0c1a91fc141ce83986eaa143173c1fb5083834607f2839c4d307e141ae7dc8801057140d637b87348c87190c39a5015884210f2804c6cb0971400e0d183009fd318cc21e4fb188ae2d827d3c03909853e6e0988f8380a213da7c0c12b004d21362a190d49093180c7d348478a8241aa3bec5410ef921160a190b0908313f4857483f8a7640d241cc505210520de01d8f9a90670e147c1482f86e23e02416c27f214120a62a590729013150440441878b36061a410c58d200520760bf9008902705d480a480b83963ec22adc1771fd1052e2a3814a833305d40cc42b98a82156a0bcc179057106760ba819c834305d40d0420782ee081a101c177040508160bb8204841305dc10443bf875a0efa1e0c3ad078112ee25384ba887f150c21f44b9894e12e225ac4a7096912f625384bc8ab315042ac47218a8a1c820a7c547029d051e2a38146829b151c0a647238a8a1c8a38fc5450e3d1c9e2a28726888b150c22244438a86110a21ec543087911062a184408feb202c3fa476190721d823a9c8470ea51f2642387c88f17211c3c5480f908e20823eec8330fb91dc6419877089b3210426c47ff908220fa35bc8490d6d1fde42487f68fb721243ed47a990921ea2296c84d0a591eee3dd882e8ffb1eec40e47cf8f761f3a3b6c7ff0ed91d8e3ff87628f7320b43dc4775905a1dd22b5c8450ad51d3e422874e8ff721144144767908a1d9a35bc8370d6d15ae407856a8ff3204c2b5452d8ff614b23fbc7fd0a5913663fb84d88feb1fe426c47598fea1362005c759001543ae36a8afd8de6050c57e419f82ea067a2a9c5410aa543a609081498a8e0522873c5070aab15042aa50e5803e0b1a392c5450e493e2e2468f8aa04f12a481343c380620f0a80bc177202d438e2d68fb49f9706047e54f878a9a3e1a7c9c54b1f250f261d783c88d8712b4361410d895e04320c8c17b032106d60be81b48ac715242b144c78952131a261c4a90985109e1d9842687970ebc1e543cd875e0f3222bc54b08ad0f961d883e4843305fc10c44598a96116222ac54b08a9116e2a5845a88bb152c22e473d8a9a1cf239ac54d0e691ce62a68738858f060416342c983020b22162c18105890b0e0c082c28e6f153439b473b8a9a1cea870c387213540660bf90189f8705fc7e14f798a9e3de2857c479215d437e01c8084a1bb04bc1c881578a9e055a86dc54d015a02cc5b0839307b6198422e85370e7943661ee84f6a1af0edc1f950d5828e14a421f50d3884210b282ac4a70a764152868c1af0b95433e01a8084a19b15e42f844c189521b3c26046438d9e1b3432150cb8c424222864c09d004d431e2a583db09ed208e147867c8f97208c3e550c58b4617ca861c417082a167c2df85f08aaf15042ab50c18a8e046c0a450bf8f7a0e8285ec6fb0df2162a3eac8410fa942e631390b8a17718c413950b98c42162a7c5c6531f15414e39f905296f311845bc50978dee0e5c84b484b909a151442587208f6720e43d950b78de615141b786db0e4140be81784cd09962bea85ac4af09ed42ce371854d0c620e4c39e50b18a0a1bcc1b8902ea15f175403283b707ed3e2e2a780d31f1512de25384b6a15b01946a150ab8c064222854c0b316c1429e1db83f0a14b017c03f8979051e03923abc00b0ffe1d5a851c6fd214540ee2a3903aa1470e3484b4f678a8e)) (q (ReplayFast.packedGroup 6 0x2e445c7874902361b5488b905690130dfc0ae88091416283c4e98a13142214ec3a48845222e2812404c37f02ba202454c8b8b170e2e2408d8749222e43ac5ab4809a0a21d2488b837f10120cac8c651178dfa0ddc8b7906ca0a30cac5c94b4fa2a2050c1b886f30efe1e043da877b169b04e482082cf06852d2e1be90988b0f161c5a58b4d06262e3a5a5c15d1696282c4e98a0320a2284a5a5cb4b169e3db44008fb90656465a5a7c169169e2e568bf831f22f92d3e37e8b4f0e9241b41bc83510d7a2d225a7cb95169e41467b68f87a07e20027b3c04f219d2dd623e848316d52d26162801f002202aa2c3d0630e861bdc38a85a50da2161c2c29186941300e41e8437ba0c61d0c37b87150b4a15341bd8f8706a61924301817f09ce4224468c3b30a710abe15783a8919f194439d400b8ffa002a466c6511f0d2326406877301c921d61538379075121ce29d8554901341447b647ef80ee05b48ca88cd22da01dc439837f0fde28245059175142614ec40488050ffe284436585cf0daa1baa3f7c077119a45b43f791411ec620143bd87d50ffe121c43a8063222e446c8bf4875a21e2dca439d16d119221cc43a8a091416280c240853b02ba15544e988011f72411c5a38a0506f242ac7b38a129193057446488cf11a23d8c8c18b8891a33db44678801100a3ee482388d10ffe1f543bd911716922a52464c8c916972e2418f8b4a91933db440088c91f7246148bf4b4996923d9c5ba519389ea055a88bc487222d45ce0d18fe106020aec01350e986da41560a188011f7243a2466c077119a45b482a9194a0af2bf45ac505582ba13848b98a0b13a6284429d8f6d100220147dc90470ffe464c501837f14261b5482a88450dd628142e8905713d5464e7b38a130c920d7c1bd90e9028628128b9c32b22e5460e40090471f7205744649182a0af138c2708377215d1fbe82b87ee919320047dc831f119245f28b9c4e309c245cc8bf8f6310023ee48c288d1231a0ddc18481a3232523464688b50a32f45fc5a88b5b02860db486048cd919a46568c78a0ca3270c9c4f5518f86562e3a469c8511ecd233603b88cd22da01dc0ae88d31416284c4e9853b231e28148c8c14306e21bcc817518f941614ec7b688030bba05744e99055097220048238fb91ece280c40287ff0dfa0ddc1a88a110daa0ca437582df05c627ac2e6918f21c6388c1d38b66a31f1c5c71085a91fb141563658a1091a701dc46991410fde3d8c40185dd20a946365cb917f22a22d6a8c5c2a316cf068c0fb498183fa01d403d80268fdf1fbc4c048d380ee234c82b8b6722830cac5c44b6780ee121c3628f63100a1dec40185dd10021f847dc853b0d96235c46a8b9722fe450408d915116b61bf41bb871706a60d4430482bd022604e41938b6713d646262f285eb0b15415e4c086cb22e5234e0ae88cf1ec620044018fb9208e17748c1853b11a6415a8c1cb8b16963d9c54c48d3919e3d8c46986cb16a125de0d281f491a7200436588d1a08e3ee45cb8f6722fd233e4c08977208523368b688cd11a623448c348cd919a21cc43a9186919b460c3f788cf119a461a464c37f230a0c7c46388c9230f0e04855518586fe235c46a8b5121560d7c1bd90e902862d6a855d0630dee1d0c38a85a50c9242ac39c51838d8a418e3a19062a2df0d4438a86bd131316943684977a08e3ee48b789771ece26228c0c70306a145960599165088145fe0ae8a9ea2fb05745484b6780be04dc5b3514187a60f6c8a08b82a2f7085c1a951798166051a8bbc2a3075145460a19150931305a44c4517582d224da8b9c169130d45c61be83a892ef05a44bb516f82d205744a7516da2da282c2838b84a2db140427d8a0ca2bf1f3c3c9498182d2260289bc65b0caa162a87fc5a707991f1639a87370c620d7c3e28442a1eb0f9427b50db824243d2848c0b322192da625a90ff0869281e25a90910dd51f163f48787029501de03b8167140d0c7689b814680ef281c18e8513098641a45b485ab21b627ac3e2915f140e0c74289813f00ee0f323e2d0db13d6281c3e28b68a2d71c0c39e516989e2106a880c3db08a91f160418a0706261f147cb50fd8ffe1f5483950cba0c21562854c6272195429601e83caa0e302cc0a54b6587aa40525b1c53b09f611d41db90fc818b03140134b5fa20212e25aec0c9019a009a18ec31d16ba2d945b1853b09f62d7c23a83b70aaa42a44014fb187121cf25b0c0650baa41c25aac65310512a4e15e86c292f316bc1e8431d863a2d945b18b55140e01e403f897900be14ec27d815915262d7c23e8555100220343f08773214a3ec42468b6122c302cc0704fb192f202ac070809501223ec25aacb5516c52d9e5b384b696ab281c0ac816315262d544bc51538fce201a89bc4d5087d43ce2319014a1b70ca45b44b5596be11f427d853b0aaa20043f090a510061f6c7dc8a070a32436c2468b61084202cc21f84d5028e050c5aa86fd1f2a10cc1da861508321a7c38a50db88fa13ec29d855510021f848528803140e146420a83b5215344e45b44fb181663ec2852c3db215243ca5b3c3b508312d1e1b6814321d10c765b28b6716c645844bc84870a7613ec50381590aaa2a4c4068773063a12845a3805f010627ac694c28f01cd2d1e1ed854b16ca2d9c8b08979090e2da427d853b0aaa) (ReplayFast.packedGroup 6 0x4a3e3008204a51b40340cc528b82864302944c5a303e200dc0c8526783d6499a943c24b06a94a1631e87fb10294a0e3b18790a50315dc317527f83e61a8c159527d8a623e3a93dc5c124ed49e62e281b4a4ef1a4c7ff4c73a4ee32540e98c72a4ef07640e68c6ea4eb10440445273a47e09da0d8c57b0362009a938c5c1036949be4b0926d86c62662935d24d159949a61b88b98995749a464a81bb195549a60e081cd1919499e2e09265809e06d2931c5ff040d498607c81709f7f3efc80b525fa4be32ac63981bd1929497e92f81b9038631ba92fcc71039e323292ec5fb0c35331e663925d191a0744656525d838a06e46504cc7992a331c0df8caaa1b71b6c86d525b8cde0a5292cc36b06d20d9455152578a6215342a791170731494e29d9190a46b15342a792350a9a153c9298a8324ab0dc458e52538a9a153c1b18365151d49461b9836f155d493e0229230a49b0db45ec524b85e63f52924c08f040d491e022819ea47f152c2a7923ea48b03bc8dc523f812248fa921c601040d490606b8296a47f03a4910523d8cde48ee2da85d8a473037c14b5237809248c23acc04903311ade35b8758a46b2c1c5408b0d86d62c32919c5bb0a96153430186810cc548c62dc819ca45f023c908522d81220352915c0490b6e0672439c4fb10e548a63b087aea44f0674912c5d924471ff43cf52218096035290fc96b08c625a290ec2df05c6388290dc02b1eb548667eb83cd007207fa90bc4071fad4846300829720ae081a8b0c0490b6e0a5c7f1819ca1fb02cc238906b029542ae1ea8469087d3bde06990e0986b30d46178469188d30ae23d8c2a9de711942358c2c985711bc2408c2a986b118c23a8c349d570b8c71b4e7d8c960f8422a4e6f88ce45825b4c4fd16d1394628184690aa9383e28182b8903f163440f4dfb8a12173c87e443d88de18cc6f5871f0996134c2aa9153087937ae42988550fce418421e84c90aa9377601c85a1081a0f32692c6090b5208ec317498984764832465c30f062227fa463c64914ee0c445e2464986260cac51042b78a9a0adc85583b30c92139c37b85388e871d0c6f181c71a351d0e0dd81d31a491ce64188806856f05a432486e10e861bdc39c82b7118e262438a48c79196004a45ec3e70bdd004e009802101550ade15b88c7117a232e3a182ab075122f62c185750dee1d0c3178714856f004c01082b71177086c05542b7856e383c0bf8181069e1d0c1bf88cb1bba22ec45e815d2422226a6eec17b02fa06040e881c51bb9232e15b817f03020d3c0bd8e6f1ca237ec7058deb053a232a737c17f03020d3c15b88bd13d639f4737829d1d4d39f60c082b70e863bda737c17f03020ce414e8e6e9ca30754707c17f03020d3c0bd817d1c1e39447758ef31cfa088c19c88cb117a06e414e8eaaa42b169c2d58718a41f0fa46174e079c0e3a1c70d821d1d69381e703821f045237ca703ce03044639d26f5ce0d067237aa4c4c6811ffd242637b871491a324a42e78908918f1d0c15747118ee6203215bc64909ce1bdc2a682b702fe234485542b78e861bdc1bf8711056a0d3c2a6864909ce234485582b7004205f439c829d13110ade46382b71195262690782708e231bdc3a187390c921c5427089890e22180c10d86510c5d1c46367871120c937de6fb8e410442381a909c1ed1f9148461b68ef69b7b0b941718dbca41f444429c520d8b52063a905d20b08fa121c52f520b928e11ec4a052098a0a155a321c6430e29481e22092058a361552828c5ed20a1480e29e8554a40312748ffc6b1089a1aa28fec17d02f607e28fdc03f098547e609086d70a0a0dcc8a08f879f0e155a8fbc1011db147d68c38802a3e7144482851f18bc6193435751ef8f061f9c3c0854701660f5426c8521087d47b629c8215042e109a8f5cf730e2947a66aa80d91b11479e1058246a3cb178c0d385caa3c7109401351e189e6055a8efc607084d4776288841aa3b7043401351d98aee17ba8ebc03d0985190e37b90a90c8547562ce81f8a3a7422439d51d187ae1d5a8c1c03b2305473e826908b8e6e422c39c51cd906e07e28e5c5070aad4726379884aa38f138c2798418a38b164c7ad900d0339470e2bf86d0a34f02048d351c18e8626225afc53b16bd432605190c8a37f457c1df51bd8bb201ac8ddc763103546e622684a0a36f118c8dac421088146ce3158714a363082c1a751af8a6e1ce287dc12d21f53fa623b842107aa3fa26ddc2d31b7546b601a9142a35715fc31751a9884e14e25b4c53f076e2da28d3c5ed0932105a8d2c21d045608a474451a38446089475b51a18af21b428cfc5ad1fb5262683186f70c921c5435c8988a33714148cd519d8a3a155a8cdc4ff0a1a29b28ccc40f07fe13da8cbc5bf0b7a13da8cac66304e94636538850718c5461e3ed8432940b167c5025185844608a473d484b909615528c1c5a9048a3f6a8bfc6fd06a145f61db84b6a2eb1b5436b8a26a2df1b5436b8bc6a2db023c10151418a3e147457d511b86f23e3a88bc20b06a9420e109858aa0af1e8c3d6505187b6123420d4b8d890e15625c5c3c7204d2e1e22d84df0ac5282650484129097212c4004b578546420a507c097004d28162ce87189013034c22e458780ee05b42c347ef8922194c35745878fde01dc0ae858706fe20245c68a0d1536))) (q (q (ReplayFast.packedGroup 6 0x1bcc36a85052133426442552e388fa4b8c499484582d2211299ec37725b921165a58844a6770ddc3a493310dfa1c541a88627057a1b428e0c05f0b9a2d5a422c53d23823f3c81383af0656190e43b8749267628544228a270dee190a8e0c5050a7a0cac49c887710f21d2499d8a150286211451391c10e6a0d7c87e8a1ca6771d2443a46238c46162a7e8c4e11fa1456e8ad8086a1330d7c84c53198a7a285498c8a18a6034c0474f533986e2445239ac64f0dee1cd499bd0a90e294cc63a4906ca5db1234976489191220564448815d26614cce2318c1098331b2c2ef48919122307c99993372676306436293391122307c999933726761b2c60cc5050a7a2fec09385df266a306299dd33311224cdc093933aa2c710648b18416a6771464194813f01062c6299cc4c518314cde1898baaa66b144c97c8fa7027d1f1605987c4a6672244998c32b14894cbe1db8f40a65b013c04445df88ea0edc2ef8554a657116422e83db09494c9e29c860b264d4ca62a687031f520d4a993c661084d4c960d58f74a64708e47ec53219fae131a448c16511214c7e23a89b29123224498f4a67883e115a448c8911445294e973803b006a07fa448c89106fe299a448c32b14a61bf41bb8351057a0aec1a98891065227f44c0c17f0546068c10b821523122602529ca53263f0cac4f2531d99621c82529ca5314454c6e2b8857f0c5e1c5a511c32b0626288a98cc475220f0dc48e44a6f8c2a441a529c37f14a6299e1958a7514fa28d429e884494a7299c1958a5294cf1bf40b4850906520cac4fe894714ea120c29e8e0f10061f6c2ee931714ce29bc92cc6cb211d299e2548a6724b14c5e27084e31305299e20f84210a72152c5335259885e0ed42614b9f82362bf255ec36706c62e7a556d259155a2af298ac515091640e2989c82d050a27aa988c4210166051c89e843ea61f0a3414389eaa22f1bf488b530d858e0c2a985c6e507c23e8a984c3851f214c1e889852b21814c1679185611e214c0e7dc9047029614ac8894a078a1214fc1db86cb140d4b8621083d525c139de70291a31ced46561c687031f1d35de14d81a31f0208341384d6f9b0a35bc1118d769deb15f40bf8583232939fe73f8e911dea0cf477f4e7fa6063a2419b8e7ea6070cfc19c8eeca6031ba475152ff843215bc7ed51a9803e12bc8d452fd8c2e19ea052c09f014a009a7ffcfff0b3a4a0297dc25504a21cf297cd2b90a2643dc8344ecf849609241844df79bee3b3c115821d1d453b3e77182251cf137fe7588dff045e3b3a97bceb11d7612cc6d852f587be0172556c36315594bce2d083d0a5cb144c97252f1809600d404452ef88fe11ec23289c28fa7129c29f87f680e31f4c1f8406f80de000403852ed8ca64402975c6330e4a42148da50af87261b8c09390aea5d3032c7c9498b86c60d9c4c552e7842a082c05552e5a57241a436787f4a38715bc8e152e388ea276c22f847b08c627944ef80c70ca63e82970c6d50de618cc8a752df8dc61b7416252dd8dfa3e441a9821501554b6e063866108b545f629f917ca5b317442e789f2955b0d841b28aac98df31bc92f5161838a458281dc609207506c60be81b0a4ff041493f525186d2494261acc2b18693bce2378ef2a5af167c3cc521d85ce48726dec2cd1b79468e10e91a2a31b466c8c64f6783ce3d9a909c0372425061e0b98186a593143c26144c18a2213023dbc6f306ca444a1a1c3430f6e1ed4816884f2591478e3c2814a87c7116c22c83e323c540062549000a5ab12a4969c5392223026488843e580a20ff41f252d1884242aa21ec6f308790e061c082b6a59f23a449590db11bd37966f282e1259b3c841728e1c9c830b447904de59c820b747904d658a1e419224bc3af076215ec2b98515092e104c20a80810be1347e6b28d1f0396075c6f252cb8a964af2876c47b10cd3d267a38ed30cd63d22735c50521d938ee36a91c8832307b40c84d918c6602cc6c8488d912a1b2c4464885912a173c4424d659aca39ac0de8e3a91a3234449252b189324ac28b8c29d22e14b260a192c786e24b1639092c389ae0522960c6fd0e294afe28c83af076217b47b852978dc64a5a95ec3b309564aee37e8538a0e30dc483852b98a26130a95bc6f70a9a4ad61d984ab0a7147d629e8463084247d443952b38fba201a958c3af076201fc957c51908294ab60f78fd2a55713842615297824e13da81dc2370c5d2076049881c996b109422b498383460e14184497f8a9615244bf898316fe11b45b7498388e2120c5b6497f8a9615244c1897f08d225ea658c51d0a5640ea64ac1650b0d324664a8cb1196a08a46484cb1843e4a5a64accc1192a088c65852a986f24062953c54b0a9203f425052958b3e17d2665c00d002e02aa652d295194a08a41178cca994b32541168ca4a54b2c74541837315fd4a8e01e92a18b4e0f4294fc9a3180a4a7623c8bf8a53732a4674822919a1191e32686470b154a1e0d18306995b327c650ccb904463362646c54b0a92128263cc54b0a92128467d480b830205fc1aa417582ea202a638d28706a131be63786a1195e32a40de8c7c98df31c46468ca1039631ba638ccad18e206fc63c4cad837a075c6564f6781f63d9a94cc04f01094a5e10e8c9aa52b337c660822b19354a4e29e9190a52315342a4869b0e99) (ReplayFast.packedGroup 6 0xf6c24585151412104c2d5938d0e2d3e2636a854702860dc4379882f222602b44278f89083e1fda503c32b261629049d68a0714894c2e1958883275e28ec5c584c1261628a437e8dcf27630c4c50b530b8a1e12a436a887f11060c4c41790eb142e02b408c8f89218e1b7c98553af87ce46aa9d6d09f0e8e124451d912508f229041db88511e814e9619293a4a7570a1c97e52598a7e49629d4c1a303f14e9e2e686c50dd53e3636a904726063e343924a078daa281a533c0ad14cd4e961099345065605ac49e47df88fe1f7c9c053998a2a122c2b153839fae4e641e65073829a44f49d0483d8dc60e4c9c147d7896a1fcc2ee87d7107a41ca994c70326520d4c9d1c611084d3e562338f94a743119c21f509188f2108484848cd871a23329cfc50f20d13ffe37e8353042e0854405909f0a2a152496e8035007a4e74213853909ca106420a91890ac23ffc38a539d8a2a0f6c2458414a617108c985858a9b9f202c1c2907d06a20d4c2bb82151b9d401e1d89006a7370e141a951b38e8e46ca9ccc5a7048d1f7e07187730fbd4e5e37e83531f22085c31753958ede03926e7c2bd1b9d4e4e30a8430a7231dbc071538f9ebe109a8d5c50f23ae46aa9adc74520414c5685e935a9413122c1ed851514124c529c6c5a70b3a104a9c5d38100ed4e261db84790aba3d029c3c6e307261cf2467c6e30726233a9c2c0a11f014e0e3a288cea70311fc30b84329f1b02b43188f8c9f4b1d1432784911f4a158a9bfc7f70efd4df61da842ca6f70874711537988421f4a9bbc09d01463e029bac6cf20d14dce367862d0e2d4dc61c28278a60f3ee48239306a6df1cfc81053378d9e189c38b50538dee1cfc99b9052a6db123c7d0536b8dee1cfc8d9535b8e2a1c4c3668f72a68b084c9a2452d88421f8429684cf20294d269a48bd306d62fb29a4c36306e2308a9a2c3250656290a967c53308b945be81181b4a27315cc2bd85f09deb05f477a45ef8ae615ec2f745758aea15f42f8421382ca084a75fc45d0d1a115a63cc23f24252da618483010dbe0b1a109c16d042529b64fc80651285281e2e78a0692f300fc4bc4a51a2721f8a428d215079121062b785770be10d1e30b867e842731e4109839b028a190c1958a6d02d2251423f838114f20d1c51986fd06f23e441a983510b0e185c324888f057a0aec9ad89810d962da45284347868e436c510434786e21bcc8898853106221443ea81430a8e213c3e987b50daa11fc1be882f015a0d1c0d189fb0ba20a3c420867f1d863b045288429080a3afa1a3c30104e20ad41008346a0c710442fb4df79f724a2a109c16d04261b146fb92cf1f0937de63c82130d8a4b3c83187190e2e1be436283a5264245bc6fb935aa59f084c3629330a2df4b3c8b7811b268a0c7c9b65345863e2f1a998c4c71f9e4d143fa53258aea160c31752cf86262882955c6fb0431084e0b68212a357143c83490f7259143562038fa7079931e6151935a89bb15c48d544358452390a155c6090431084e15581690736051432184350dfa1c5c38a86cf0d9a0e941d3835106a613749ad80930cca31e405482130c92373e0c082bb036513761d792bd09ba130a63ccb49018a00ec01a8b8b264910d60b48665268a1bf463c862f047a0d4c1bb8648886310c428d843496b33c046e782e91c4d286613992d504e10aae1c0935b02d24cc45ac82ab143208e4990936f074a1b343848649034609c4139935709da4b5250cc0a905564dbc95584c71f9e435450c52ab8d9a1b3c1558247074a05fc1078df7259e162c0d381f703ea46242dd8087009609e26fbc1a303ee07d49ab8ddd25552d66998816907360514321866516b2185c9a483a71bee00ec7ed86cf0b5e131a6fbc4a9194a37dc01e803517164dac2634df7815603147af87091bed4cc60b49371055602a4998936fa6de0ea29b8d34507360514321866518f218ba5c8c5cf1e952d665ac8a0d25c62e4263cc6070df61994254853909ba152c83492ef0e1e31e29b7c37d0c914db657e8b9aa6d707fc0fa85c11ee94cc6387934526614da620290d4a6cf16745b353658e060d4a9b1c32b0626289a992c1f5264a07fa9b0c3df00ea10629afc0b3087d4d760258084a6b70cac19489faa6b3068c9abc301061204ac1635355835a0c229a9c66109414d4611a80c4a69f16ac9a6c03d07a10bde17c82f709ed4d2e26e8538a693375416f8f22a68f15347e180930a721c0410c53458b4a169c263534388c6480a9a0c5a91fb54cfe3188278818b024c05540c38186031298cc64d0b95231e2d68ff48c874c6432188c6a6433f3c99048d39466436c53c47818f02234a99ece8f1cf608a46fc53319f9e0f3426348c785de231a98cc64311220cac5a58a20a5c71b545cf515b8a960f6c8005099841609ca5b0c0d1004d190e1898642908b1aa4329849c8c8722444228643065627540b485050a7a276c23a8555100a1f543ff837f13d21b544998b6113ae1bcc84c4b618e920ddc99882af0d8a2d844e84643912221141958b4b0c8528668ad81fe90f3068c13946439432306450f85050a7a190c8319331144e45d498c464390f2190a60cc5050a7a3062422c845065627543a492e3171605a41bf89e90daa141429e8933267a11f44eb86f310960d7c157933b86522742971c37f13d214f499d89d725c6)) (q (ReplayFast.packedGroup 6 0x28e40a1837d1272109452b85cf14d6135c269814707ea02b403280d9140219f40d182a3267d29ae52b85cf0a0a1bac17282e705c21b149908d96929715e40438faa884b05941c0832b10ba141424382b910023ee449c84a91472050c44b88990fc22e2c28884c112961b4c26b84d3028e44fc0568a6b0a960f6c8638f81084a3e4c6e78538929705941c0832b10ba141424382b912720df440287ff12961b1436683290dd628042e6917703460a8c5b3870906024d5c41384ed1431252e0b28381065621747e7893986fa141424382b914e60ca450081a306020a8c73588011f7228e40a189350da6135c9ab81470df21af4056871704e2349490e493586fa068c18082a3090e39ac3658505057220343b988050ffe1bac16f85cd16ae2d9c02f90e301ce460c33a8f2090bb05a40b28381065650bc4a589390a0a217449f93f3100a1ffc2e783770dfa1b540b4816506521bac49a86c5127741b438b83a726cd21760b4816507020cac49d942f12720ddc37e835105760af41a9816902ca217442f8faf842a085ca19493b92961b5449c885f0a0a250c7d7853b1eda24ec402832906ee1bf43ff893506a20d4c37582bd0576173c4c0893ea86b1bf48c18716a74f2e2c1bb82a30dfa130498493671fb61c5c9d38b66a86713045c581b2943308e450c5431894a38629b3c6fd06a634949b39396943f287c8fc8a72a85f24ec29e894096c3032c5b0493b9296464449d4939929647e449c5425835e09e28b2d42522c950b63e48816a2cb11c48b254278166509a1a3c289068d50ae1cd81450c86297aa14c28925f944260319108a84f4594a12c4d50885508e1c6908aa2ef0df48bb52058f063ee43f38801240a10fa73ec54b1cfa508218ec4710a7a15544008fb90fc20c72a10c58b083a41faa0fc51f0aa90c7621080b30639439e0a391650a3e1f8440090e6a40f1e0c7dc87e71002481aa0ec7150e26189c368482987c220a25aac3db16a94ed62f084169bef14f42828475276a15543658801148237dc5e853b58a7a141423a85551002200c7dc85dd276a29049458bd0a8370cac51d49ef865227baa0cc2bb0219452e234914b1ca1505e31893aca82b14dc9c34e659aba38c40de8e64a8271b2c3eb507789d2049483b5411832e18c413a540f87c213da606c73d0c622d943308c0ca81b0c4c5d1540b86522c42999c47b266544b68968026a8131b4c26b84d30dae05245d1835f0e7a18c433090f317494fe62ab88010fc20ac49fc8a3f0ca6031c9b853f9a5a22d9405693f8a1671b8c37b835f0e7a19848598a3ea80f0cac51e50b3a1662d92a02c1a303e9500e240847b17e950064488c06a7ff29248fc8a16a49b49a49268baea7fb0c949fdc32b065227c29fcc63126e3068c9b853f786320cc451053f5a7ea05227d8c6e31f614fd608c93caa7e7120415c53f18f761e7a586c36316193ffe23a8ffea7df084c59553ed82420d9c0a653eb84b64e1a55ec36b15791ce639c867c97bf0d8c1b58bdea7d3084c52553e78bda1d329f2c6cd15254f8e0e1924e9407284c8fc8a02a7c306a497a53df87b64b6a9eec18102fe0d3a9edc6cd27992d560638b54a7b31fa43c38146a7af108c22a53d5863e084c5d153d397422d1c5e653d182364c4e5e790eb18153eee7dd80e4a61f1f0c1d0482d905a4c4c9878970a0e3050c83853cf850a0e823c2c78502912d962308b64a79b41649c353cb83461b8c1c98308a78b20049e28afaa7930e348c053c7852202cc8f1514ba29620129e2c51f0aad4f0e3309386a783194c35450fd89321ac23ebc4770fad1f8e0a1836321f9084e3f18167042549a61b99268a77f0c4c5d753bd86522c4a9ddc329161d4ee61948b06a76f0ca458e53b5876e4eba9d9c31313191f5e29f83b70b9e1f5a9d7c4ff0a7e12d29d6c6f7270d4e962109380a4b34ca429c5155870a068c1528278a0a3020c82850d98dca4362839c0b3084241ca59dc4ad0dbe13da504c28b1675084e192821293072e2c1c292dc8fdb08e40624735843644aa217c1a3054a07f2109c42f0fc6084c1898ba926160ca458b442fa2aa084c5fc84790a1223ec47c87e3085e4b9460b853f076e1b2c3eb84b50b9e1fb460f87e10e7e424439a8c0e885f45541098bf908f214243f192590dfa4b9460b853f076e1b2c50484b50652303c18987f3162e152c5d487dd024e10bc20f853909ce260a92cc21318462fe428487e317a64d243799113109e17741898ba9271a496460b53a18dc60e248b5538d8a264be47d3938a8793169c1e447d78a121f5a9c5c127027d45561929154a68b0e147c7530b824e020c7cb51558426268c0b187e384264d143f193a49fff142429f83b7096a1ba41f84f8d80be039a7c4c42101664e826e7c65f217929463a085628fc70c943f14a078daa455241dc747092244923f1c32b0fc6292489493b08fc70cac36a883b147e10840598467140e290429f8a091476427c522863325d611041b983710fc6285c51487db26124e2a504c53f09fe0edc5289090940f0cac41d8a3f08ce02cc36a8883275e28ec84f8b8b09822914975837306e2285c51486fd1b9d20ee06b832b26162904253853f140e28ec7c48a290dfa28242e686cb0656129c29f8f8914521bf427f86d511061bac41d87ff1f1a1e041af8a1706a20af49848ffe9413) (ReplayFast.packedGroup 6 0x469ca00847b10fa220437187e10286151c1c9848f270e068c51f863126ae108480a852d08820f5c1ec80b50d661bd43ab4a158656285a4c1c6f70a0a501c189853d2836155c60c8df710022e9c1af87e10dc6303249dc1450aa2051c0b880790dee14144c184c10a2222341958883147a21fc29e855710061f6c893848f279a28fc99986cd084224ea4c1c149028e01e428293fb280e2234195853d147628a42ab814310023ee43f090b327e905260a28551028e05c40a4807892771c5c832861526f924e62a686f7095214e41c48fb10cc24ca20a4c6f71016153495e93fb0292223619593b082930e2437191811fc20522217d04f0571052615d90c880f30c940a38a6f00f20524282842f0a7a155c5ab88012616411c49c442f94324c2ca05414982922f6451c853d23222f3460c8bd08293052429e938d16ad05269c68a1880f329bc0b181470aa21bf403c94010e9a41b438a86150b4a052421786d10d7a445c26e442f8a0a4ae41da842f0a7a11ec2ab92b3086110be4c18a18829315443a6906d0dfa1c542d292e5174224ec2528a150da23c5415e82cb1df101e60a38a6f02c60524217888d143e049c0b183850a3204fc03c92dc943f287c282853d0aae200c2ee93bf23f20ca43658aff275e020c2f683b514ad223621786fd25722e2c1da888d17fe4c240554bff81264e6a446c5050a7a155c40187db27664efc7b28f9523f2107c9768ba4885f28641948b11010617b4217414994de058c0a3850525ca2e8429e85571002200c4028fb9208e17743ea8a1514721b545ff930322261c94056852b0c62052426a915527763ffc4464bff828e29bc972816317422ffc9dd8c1911192ffe0a38a6f25ca058c5d08dfb142928e651c8bfe9bf70d7c96e82a5034600ec01a81f4942b285460c8a1e974328641948b11262e0e1496e8035271529be0a38ba1028a15440a3817114de50043a68dfb06be3dc41c293fe9ee3051c7b88c0b08f63eaa6fdd06d0dfa1c542d2939694df1bf46fd81450aa2051c0b8850509320cac51e8a4927fe14f436a85571002411c53793030e4a02b43188fa1147e118c1c282a904ee33b467591ec94df141429e8557100617743ed86fd06be0d441a982bb16aa28fc231842127f6126437e880b234e02042f683b51f5229bc5204fa989522e2c288841b09d63ea48034dfb828e37ec5d0cba10a7a21748c8832b149137ee0a28551028e05c46fd94010e9a500c7d5c6fd0e2a029c08080ff230601dc8fb8f151f1b08a471b4f719962046c28286d5260e4f126fdc14727f605142a8814702e214141958a3d27fe28ec29e93f8891f123c9ef4a6fa75e29bc2164dcf89e2116a692cbd1168e2e9a666c8e3168e236a65bcb07168e2bfa5abc5050aae20047dc8b5723f246445cc4bd9979e302c9298c029463179c5184ba1a7a228f25abcbd9168e2eba539c3b7214129ae01d87ec94af14648e3813e9473306460e4a318bc2162a50fcba723f2307250ccc0b23f22e8a50acba123f22ffa509c28501c5280e24382b893df11c45fb493b9276266c2438bfa9313335c1118cb693033c8474682211d7524ee2418481134924e69dc9339276d24d625686d0911b0ca458a488580e63e5a42ec32b145119fe97d81fa8c8714647b844258a7640221bbc33114290d1e29d84b4855f0a1414589ea828f14142a88145073605a40b281470cca190c1a386d523f20cac4a08a1b0e920abc5168371105e4ce442a9061054e0df415c80dd1d910abe3a4816506ee0abc19489f4868f15440b2839b028a051c332864306560e0453141b386be0ea20a3c1650aa2051c195942a828f141442e84870572200c3ed8801208e1f847dc832b070205940a391f92672161c0d98a1d142a0de42a586fd06a63e3c1008a0305120d1c50f84a90a72107c50d853d27010d1e28282b910061ea421241b390ba121c28282b9028e1b5419588050ffe19fc0d983468b0f02cc8b341b386ee1bf41a981650b0e06cc96c85f70dd61b1417282e10e2e262470d41b386ee1bf41a98217042a0d4415d82bd10160a8c98b888d0d8a1b3c37585cd110a2d5c7d381b2911b1bf49b387168b0f0ddc37e8353042e08541a882bb057a202c0b293a7065221c4a1943478cfe051c36a832b10ba141424382b9100e20c44068773100a1ffc0b2839b261222342c38289068e1bac2e692d91f1a2d5a1a3c16507364c242c386fd06ee1b1449d8346911b0ddc37e83530402141424382b910061ea40b2839b2612161c144888d065227e4212c4251cd50d1e0b286cb14b627e42e88346911b0ddc37e835105760af41a98981054615cc95e888d0da2333233fc50510ba121c15c8801208e051c99c86d5065620143ff81650cfe27bc1be81a3126a28ac2e786eb0d8a3f44834493586fa2e2c0b4917703460a8c1808fcf0d8a1b347e587090dd64d5c00f85cd09da07dc50c80aa8cff28c449a89ee828f0e040b2936307020cac0b2850510ba121c15c8807106220140a389391472295c2e786fd02ca4c2450982890cfe185438b86c5065237ec50083b5262e130a51cc3770dfa0d4415d82bd06a6059444b88991f5d24e61bb86fd06a608040b28505090e0ae440187a9073629cc73593090b0e0a24212c2df05c608c20a3c50510ba121c15c8807106220143ea87ff10023ee4195838102ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1b041635329864a3162993c62b2581211e1b58846a0674be41e544438f0e215c3c187e7016618cc22144d1909e1dfc37984d12065457e2cd83c122be061a98dc035010d4c5e87d84f6a61f144c09f51af8de61c8a5e4c5050daa149c28d884a8e7746bc39d4bb9810e343a5d5c7110ab12aa65548bab064a2f22306c60d084d2aa60ae8aa917724c3c2a8839b11222f22987c21317914c1e2788414a60706040be8300871f1c0c1c78352a2e716e43009172a5fb3fc43d08fbd0ad2204a732d2fd1bc2072c73252fd8306075c7324e93833a488c2eb4d339d260fb469952fb87da38a2978c07904254bb61cb80d30e7a14dc8f0845c9047174441152eb86ce0d8c5ce52e9895a0b1a96ccc0715924b5e1098c24905b20b403b92d716320a244b252d785020a0c4d2525d92a6084c4ce4ec7864a0c344c84ec58a9a1cac7af925d0a713b0e7618ec70cce3b1294bc54d252d4b1e9d989a6a5874e3c29c529d82fa05fc13a5077824641da941c54d0e564c9a92ec60b088e109a7cfc5bd1f3e17da92cd2591ede3c3c3338f10a4b33c4c78c86731e3d468e92c91a5234639c292ccdfd1c3a08846f652479c4606ec72f51938052163c1f684b3078250b42ed49c78056491c8068f5a93431f84823901509a61c7a2a9c6d50aa5250e4e389a10656250a4d0d19302ca2682925c47b0ab10d0e379814306e20d0a359c2a503462d9c35981fca4930e2c7c841eb83d60222897c4ad09ed1f063de87c10efa411c265912ea2d70e448b552199e46388c1128e8ea3270c944e3514ba3261cf27fcc50307aa452a536c379043126be7fc881292db29b44b6806700c226ba536ca6d149d481e2ff9248a40b10ac1f583bea3f3086c31744898cd210e424451f78b424d327fec5c11c233ff40da805909ed36f694e89a285b72fe42368c0e85af36f416b8e111c420b6c7054e1185aa0bac70842d79b2a365c16b8d9ea3df0bb417482d91ddd47b600b800f01094676334925ca1db00b4876806aa2fb1e7c3d39173833a001410343838a2a158a15bc383056d45ae09780d302ad393e23292ea9c2706f40e78e4e9b7f458c2524da1a2d636fc6d082d51c2536fe17482d31b7d45ae7118dcd05b23bc28b3cd5507da3c328b2c023002a02aa8acc5ab0fe94506019878b0f92061c30b83bea27f108c22e51318cf20fbc4d94f598cde19d47ac50f58c662f32878d22900dd43b69418186a1973fbc7fa85a30831432623e84cf0e231c44071484384063f7c7ea45538a0a173c2a988430dd5431e8638edf0cda3b62863c6710cde3d2a860c6bd058542ce2c685b707de19cc2ec50a18b2205d4842c3bf0f921e5a7d7c59b0f923eba5fdc4a502da2fea837c7030a9a4962835d2d32325413e26684d507e9412e0e0924aa013153c95a4fff9f6241243db4fb18a0a0ae25e6c7e1208e110a5d0c03703251c9e81190f48a571bdc3a0871289af0e6c1928f6a899f14f423e85588877133c21d87f68887110c22084d3226111162388f3110022e845e6414b829a052c26a84d70a5214ac22290850e4d3dc64008f709f5f044c1e04fab82860d8c0a54a1f86d6287a7d4c6612759287e8238fb9143d3dc60a6814b099a507a798c7e11f72509a797c783240e1f9c2648442979b156415c851b17993cb61ab83a09df30dac6fdc471143310944008a18957b41ac9454aad957a2ab21a3c4fb068d2a4e36f8a929bef13f48be4d2581d24bc2666c68725ad32de1c29172996311b48f74c0d890e43b25a6c06316991cee8ac873a95f7140c24180b315f52ffe0a190471f721bcc9634bd986d618cc4234bd19e623cbc3338f2c8973048425c4a19816611c450c82b90a3e146c264814b227a4d7a5e6c4cd17312e8628f8558973302cc9ec8440971719844c64b5f816611c450c855906be200439e8fb90fc218c48b24b5789f60b7c1708b5e96434c3c4064983a07e260a57dc3d5240929be1ae83a094af13342659140947311c42124a1f8296053429584d0943311c42ac84251001285632f845c931b0e348b548479f72411c39187250a564b0a3e0c36b0f7a1f04423904720c246742684983900215624b6c96d00c62c8249dd06f027121764b9806316491ace01b919e8cff418481691cb0a3e4302296c50702360dcc36d8f871962147c57d44b98db62bea217d0cb10a910963f08fb9016605340a584d521e10f6608d814c87af121c21741498a0a109203cc32500f2051c0a4816307ae12e428283d90dee42bc9c3866127724ef41948143063a259225cc14700f205240b183d70dee1414a06853d0aae200440188051f721f842ee87ff0972349460c86cb06264f4c9d78b99076a050ca0486eb0652173465b808314ad12e60a380790292058c1eb8505281a14f42ab88011f72333440287ff0fc21bdc26286cf0d9a0c4c4c68b9911b2050c82c9409063a2e941948cb709722e2c1ed808325d2412c7cb44b9898a1b1437585cd25724cd47eb921909ea04ec33f43d78dee14142a883d726de3ec4a00863107b214f423d8557100e20c48ca90af00ee50a497e828312c90f66093832927962c421ebc6f7232a0e34851918116921af498d414980f21bdc0a385050aa205140b88149127621744c19407062614f42ab88030bba28541958a410d9612e41a38111022a0ed41de85050a7a155c400855127f6) (ReplayFast.packedGroup 6 0xcb46be87df118a0a6c8964341875e058695c8323112901c60a7888b00e205842c084ab12522434281834127e512ae2559357029e01c40b085d500e217bc0b088d1256e146a363c8ad0beb084c48845d591161604282846f0572200482387b706624adc44c4581921624b449284691ffe4adc49744ab829e01c40b083250955146e2c0857b124a222c49586630e9a18cc7ab44ab911624a44968923087711bc43983419002411c48e84aa82c3057c2a8807102c222bc49682131225058695b814f111605844868931123a214c3f38fe9122d058695b888b02c2228c45c846b25c222920b0c14f0b0201c42bd92b70cc617bc0b0816b0662173c4458023003a03540b388991b22217a0b0c5510426241a038c14f00e205840b5834102ce154444488950426057c43743419116057c19883d5122e21b445b8461262105860b0814e80e3053c0388161864a2432038c0710682222c28193431002411c29e814f02c20c9421d88e1216e12ae95b8930887710ec0ad88b688774644893893082c301c41a0888b02c2053a1fac8c110e10586281934310021f849689047064a02b44368161256e24c485b90dd11c10d061a0814e87e73a3c75e82211e450d06192891680e32444494888b029e0ebc230834110d2127421d807107e6018c1f6888f07ea03641528eca87eb0ebc011801d1b1a056406a43f3911624a424e846110d2005400e8bb908c210841ea83f326be056445643f38a120ebc3f287d507e60edc95c891e80e321a423084210a120f54255807107ea1f443f0904716ca10fc9af87b70c6202b4456892b06760a941cb8d0f24ce09e2038c869075e018c44792b9123e14fc3658070895721a41d78f3d076e247c25580632572223a255c3af1e7a0edc48f8015003a357495c8086887721a449480150af615cc00e85f5118602242ea80651ab90d06494821302b622b20b0c929116e2434238836315f5053e0b0814f1202056436388be82c30584432814f117e240444588a10666220c1a0816711f50d06199888309560ec42388a1908760dc41b68805120a236c3ea9297213a146447741618682053c45f89010a3624040b086c78666220a28dc079114110ee1d78873257223da0a7c14f10ca24040ad88a100f20d060b588fa86770e5484d414f86764adc44588fd08e6240448286f30c66447c42a9061029e3ec447d414f91fa222c48089050c661bcc88f88530fce21548168473068213549ec814306e202cc0a74341a02a23ca19dc90111164ad4482833b140e4f6219dc901120a1b543798335075e160401188fb08e21414778833b04320d0447783d51ca2146c29d914f11ee18c495c82a511060c7c5cf88db11420e4443c43418a0a11c436a86f3257e220c4798f610a7a20e4400884b11b626841af81a30c620a94139433b8a0a11c436a86f310b20cd42a183ab0b0a009410d862b11e6108429e93431096441c400880306be0dbc45087e11342236c804812f0e12055c056843f215610ec4778341067617b41638eef1dda3bac363881e9de311c448286f3066a150c2c2802511e6108429e93431096441c400880306be0dbc45087e11342236c0978157015a10fc21d834106760b1c7784e518de6212c728835f06de200446d9047054a068c85d871ea56b4ad447d88f311161d1484388ef08da0f540b3888326224f660af88a0a623050c08d9310a56b240444584710a0a4ad439f855510023ee446788db168e425c45052b58a7a23ca460c06300c223022efc4fb0bbd10be21790b6936711c423789b2923b0d9448dc6f30c661c8a47ac5492569229e37e900891172474445832511e9222e9ec888b02de246c453891ca7b30cac48e53d38a924af25d0c1f117414d5e1d792b8914f051c0ae88a6a41314d429884f69f8b17ec2cb86191f8a486a320c1a3056518fe31f85690c812fc61b18bf08c4718a431151138dc61d32802c58f07da40127bec6bd21823f2c9ab80251ef941263799113209248229e8cd170386377a9e6c63313414f161868076a77f0c7c548512da25a05b403b512d82ce44b48bcc325142144b60b690bf864601da849ca9f0656274a82ec325153d410e405912ca07b04bc9e54ff3908e410a7b8cbff217d110e1928076829718cc22180b30295053608d80b306d6110c0a64df7a1261c8a658ccb109b214948bc4b758a16417254ad1fb233d25f654e8a9f0b9e2a52010c01b0042035494e47279fe61c9a038c4fd076e11841ea807092f72dd44be847512f52de61aa8b6f8d7a507257dc0b315f628e47b84811a07a09da3d9c7791bed05e60bc846916f105e65b7846316d500260bb82090f4a1ecc408800902f13e7629c86f71f394ef62d087f49d2716dc0e48e92a77704dc014806ca44716dc91153398b6a176499c8814a44717649118fbca25700f489553b98d46040c15953b782ee023c020874ea737086c9cd53b38ff618f29d8c51320c942860e590a0a44b00d407d914ca14316dc1f6802d0b2a42840ba861724494ebe10d8fc8a00b00c480253a7843620da9cdc5a31fb14e3e10d80371f91484e10d9212a44f06fc2db8049244d3a4e0248e929fbb086c7ee538d8a9215343a6537d807a0f347e783d0a0371a5c80d5367902e206c7d7876300d94d8e2db8e92832300dc0c8533f807243fa99ccff102e94cd61f38086a667)) (q (ReplayFast.packedGroup 6 0x121c4648f629e9f121c3888f629e7b14f42174f31869e403c1a94f2f9e5e25c423d89689e5f121c23e8b2c9dd338541668ee893f327d41db89f8910b04944424ef183a607647014eef9ec2046c88247cb8f961872775c28504fe25ca61cd2eb15560d8455d49ed987227b4196831514493946273906a9c9b4b4c0ab4de38cce448261ccc3913e227b44ff4c3998722bfc18f8b1a98730c5c4f68b0495ab26dc61c80b315a91e560348795249d376e2c981d71eb5372e2b692808cc701c48e786629b3f01140ba83ef005240926c8c22101b2218482b82969b1b46348cd84fb0a0229da380cd471a5e0cfc6a246ff8dfe1c0482c91d29afb16dc4d7491f923e17da6afc17d02fe09ca647cc8f1a4535760d583089a0f16842cf90649a0300440444c8f991e395a676c26d1cbd32ee2d491d4996716a42d288a2991f075c6ef4c83895e4ba25ecd2cb00e12ee6203910a96cb322c68084b319e12bee0e2922a837707dc0dd89ea959f12a427284db25420f2401c841a8b1f16d42c781db0dd23fda549c5b91fa929d60ed925a81e303c49ae4a7399660b7c6414a1989d2136c09f49c580724a824d0c593037e16dc2ec492b87ce022a491c6892371247e2d08414923b010406c806a922f245c6518227191d245e11782231975244e643813718e9243626d934a921706f4483448981b610ac24449078b7248dc47ad3f10c7923be0248439246e1e743b680ba91d34ca460548e58d4a1292470c079159d237e2418487185d23462548538918b13f484748c3a5e23012460cbf917fa01e455f48bf8a32020c81c48a7914e11fc23d89b0914f26ac2438c2c889f152c272844f0a71228e451921d1b2e0b946e548a59b5a04dc69c48a3a43a0b741708d9e91333e5c25247eb8c02493c7ef820686970d2c29c448990c60fac7e687eb0911223e36f900a91170fb46af482187da0f02407c58d0b6a208440785d891131a448dc47c186d61f0243dc703284521e606f913090e3166c8a0486f805e3eba27fc47709fd1d5e019875690d300cc8af48638b2a48122efc53d0bbd2186110920690971c144254839826220e242fc5332221216e11f92ac90b30914906409b81364e8a426c509221113fe27f8a728b0f11cc2c3484b8dbe4f9241cc07527c11f961b5926887af0a443c283a1099a0f5a3f1c1af06111f7e3828a928eaf166c8df81868e770014001928d1eb51ca601e92a323ba43fa38ec5971eb506ee38e81bb03820724701471d8e3a07340ea8e4c8e3b376c0ed8de28c6f118c4e245f5a416251453a847f14b917be2cb921a8bab0a547f18fd48b0315c4866451b8cc24bb2255c3970cc2034c39d92ed0e52452a24bcf4b1e9e199c7a840b58dfa446a038c0710dfa23d405a43bb8dfa46ca05ac3bb016a125c2fa414784262392038c071092e051c05a88e911c6059c2554497816a01e41dd414782da01c405a88e9028e0eee1dd815d077602d403888a711c6125c255c33110f5125e0ac83bb816a0eec1fac32511410eee0b280b5065621ba1dcc3f510c5052e239814a8757118c29e84cb09a615548a99014829f01fc7cb414d83b6075468a41418a7a10846f589a10e3e20042658554816b05340b18917111601c4476814d27a624a423188950a0e02d4486816902b64d0c48088b710024af42a689310a5a0dac5ec88e1125a0e1424c8cec816f12cc6e340b587aa245c9e9892908c614f444a850710b60eac0b4815b2686240445b880102363ee43f09047109a2d9405680b7016a18c40a783bb07720c5c47093a1126218d431b836b263a1b6438e902f02821d5a0a7c8950a0e4d0c40087e116ca18c440287d510061f6c48083d508c614f42108ff9085a0fc40338667118a24b48aa84d6829b053c24b814d116d125e24b888b00e223b4011801d028a035443688951252146c3188145095605c228dc11b016611c479790e6895721b4222886d112a0dec49880b30c6624b41bc82a704ee082c46b84ab26e214b447044ab912a21b400a801d118a021403082811a0d125e436807111da222c1d78025029a22dc0a7892908e24ae4491887310023cc451c863106be125c47083731262263496f9180892f18c49d0893106d60594480414f80e24f4c476414d80e2229c476407180e205340a7815d116d053e0a68071029e05b4494414f829a050c0a789310de60dc4817853d122d10fe1c0893086831bcc89a41b386de212a0a6c341036605340388079111e046c875892b06fe0c7c46f434182da01c20d9c16500e10536038816500e20e040a6834100e2222c45c843f02d21d24437850d10c205b445684710572200482381b3222910fe153807088773a1473982291be10d06038816d1116053445688af0a0a053c45c86f30c66447c42a9061268622920a7c38100e105360ae807180e20c940a7408d8a224192038c14d1252222c0388463122d01c60a7814d1252222c038843b112a0d044918f6d10023ee404688b7208e1f8429d84fb256e24c437983651096411426988e1025e0e440ab80ad087e108448b443b8682248c49484fb087624b4958886d02b21f8c45b443b887624a20a6c14d02ce22520a6c14f00e2427c24b886d111624b423984ab0e8224c40a6815f116d12ae0a78071213e125c436892d0522222c1a08923004600740af8917116e0354210853f0166) (ReplayFast.packedGroup 6 0x1bcc5ea8df70f7e18cc3b88ae501ce4e640318ad2a0570cc44eb89e906ca1edc8158bd4a27b0cc456f913d15d52ac65588ab4a48f27648dec32b159525065668399154a494478042418c5e1bfc4a083230c5e1bfc4a081a9048244a47b592f1063e2e8a7b4d2d7180d25060d48241116644a47b492f10632286a459ca3d0426291a331c94904262502120d1bd02d64ad4331824111370cc457a46638662257a120d2b50dee1c5429585a519ca33a41488ebd048240d419888b3116e3f9c84442418c06457412c865d0cc20a6c1208663248e226a95acacb225249b618f8aa4a37b2764488c32513cd06a64888fb3118606a461050ff97c2084c5f550959186308482dc3171789230e19888c29f674ad452e4911958e278c1988af08dff05b41c0862f0dfd243e12a8e5e8dff05a437f873718d62fac86d8371184d1cde9788c5517c24b8c52e46ff93c62bbc56d8af112b60c4423f8aa71e2a45dc54485d100c23c748318d548c5f059c317816502c61bfc48792f1180a31545f087371ee1243e61091bd18d11cde6028c51052226ea37fcac7156e2bbc5798af1212a256a317c16702ca1bdc6728ce90e2a1c4c2d286ff1fce18ba37fc6f70e2a1c4c2d2873702c61bfc978890f122231445f8866122151bfe37b87150e2616946108c69124e24a44e5910b0dfe0a4487f47378dee1c5431287130b4a22b4455910b21121cdc1c98ab711561bdc38a87130b4a2a9c82c86bd20b5309e780837d17892fc64dd84a1188a11cc78a4be593ba27841db89da97ab0e84148895f066224ca24fcfb3093e3c524a8c36512a12f3e1b5926c95732ae45ea8bf1184d2bde5e78c0b06c62f9255ccac915ee0d9455c4bd586d60dc45ea4bcf86d60dc45e752bf82864dfa923c255248d4af652e89e3256b084c53b491b8cea213e2c693628a871bcc2a1884f12354ac610d8f850e2e4aac6f452ad8386379a3f1c6e50fc54a8670e82cd1dd90dce1b984b8a1cb18cc8725083a1062594033899aa107018c0308b0e88d71074841411d88d6142c36d863307aa047241cc0cf107135763728d5ca51b1b3c9ed4e4d8a9e3932940c10125b549a6300804524cf16e40ce93f10c75496e3748eb493e718cc4f9437786320dda404c1a720591e0e4048782a107420c1a94a0180c60194500414188c60502407c667101d468601e9032938f16e431e4733837a271a1f1cdf507c5170e2e18732a01f0e6c80749ed8ada4682444c39b13d9122601684889043164441040f781ee2222859c1cb216515ce1d885729bb700ac6ed4863805a218a913c03d26d1217e297885e909b1214426521b805e4d9a905c1cb267141de2779076a40b119c98851e78b26489a268c37109a1378e2da8de2a3bb0c6419889d4a2471b948915007a00e106a408c647284a20420d5c1ab0601448e27886df2245475621c890690131f9c4044e659cca343a65bc1a3196e3e9c8fd81f4a043408494193a08a371b8c28d51d3a3462be2886c54b0dca503a404c421221915ce2b98585101146f66358beb15e2272c845c2911ee12b661d883b315b11bfe37f908a8f0b0d8c3c241a9864629da098c13103520c1a408c64710214436230910ca20b46f488251cf87322ab478051b781163552504c2911411454e23191b722a615628dfc45700e146f618b832d160546d60be817f04e1469619189e696e70edc5b951a386ca0dac55d519b84c63bfa828c51920a13dc61b58f70a14f11d4853518d86d20d945cd48098c8e0ecc4048070a30b15948dd806ea27f44fc24f4ab195620edc559515f812209d28a5c38b1f1d45061cf8efea27b0edc5695135873e3c02898c5a7082d448603d81f8a2373de416251118dee1cf2885d0350c4a4222884c3970e79441e84d8246a20b288418a89faa1ff096475e50598cc201c482c50e785220a344b74db7877644b2072c06308da03926d9cdb70ac236ca872c4652369433621186128e4f1c9c7c25071a12244f483850bb88f2343a855d32b0941427629b8350989f14dc3894c4d8e9645c2601cbff1002280c26684cb15f92c865908b8c95b3117403849f388de2f32393d0e3048d05be0b78c4d0e4e300c0ae89f315b1296e78a82df1ba105be627816f0656296a0b7c16f0e4e300a590c291164127e63158f8493e701e46274727864a313a290c9f913e50d2e04d834a85fb0bf417f8726823b453c290811c92370dc448d48298c9620a284dc03b0325423e6aa8e2303ae3c72807d3fd06460c844ff4e77a7fa3daa21dc43b201e088c73b500fa01e3862399c73320d71ae43735065808a16dc8de50579a76088c69643558dfa0d52822cffb053140b63238272a02b405470481d91a4140560e981cd1a85403e21d821f1c0139de742821d1d65381699e8e0526f63af2702d185043e38226fac3b1076611540384de9a34639dc6f4821f045a37d26f4ce05044e37a273bd1a3234a08bc73b500b8126402680c92ab0e292dfe32685e10d5d08660498218918b14fc4624b77944241245134b6d8df21b34389417982f22dfc5bb847516d92a4e2cc8a928c8f194c03886469d4f18ac8f345438a864de26d7cdaf05be0b3c7534daf9b620b2c6d74ff98a262a527fbc5050aa92a5641b8a949fd300dc0f18fc8952b2a548324fe3a1ca08627efc5a30be13f3632e86e113193ebe0318a849193))) (q (q (ReplayFast.packedGroup 6 0xa4c71191190076355405580d9097302446c442938bde2f3a098c179001612e40988f9104160cd41498f2319ca33a47f386fd20da445c31685390d7a0284213939923561b42149c29b1d7a3a3c10d81b70c2a156c12387a10f560a4c14a86750cd63c7479381f104de47a225ccce519d212e41c28f91227512e60b384d6868b3c9c72f85fb120d0ad61928fac84833ebc4ed4179868a056c120834500160ad40ac90e102ba3bdc06680c90972403c77b838705de19940db82a503463af472f873702f20f9c2f68f1d0b6e3f543cf87fd1342176471185910f0b20dc7864179893a3c540bc828513851cde15293dd0ae6452c10590990e0a19343238623140d0ad615a83448dff0f9c24e42b582b2057415a81590f0909061a2800b0dfe056c77b82408dff002c1a2815b026209041c580d304163de4798434580160d1439b86ff05523af43d38875070a44d246ec081234e17b48e648758f4e1bfc0b187848f4f2a9c563473780160d140b486ff919a21d437f8737070a1e9a39bc6ff10ea2d3237fc8750dfe3af44ad8ac7050a4c9c54d46ff919a0a9c37f87370f4f3c04553877786d637da39bc665066a095c12c824b04a236247938e8f1cbe023c30085b904121e9c3dd863d08723c5434e92c08dff0a9c1528ac715120cbc5784345801604c4053800b0e6e3af43bb8171128a0d1489a8aa6868b3af446e81b7001604c41058e8f048210dc10d83350dfe362413782691e4e397c300928f0b7245f43d287bb0eaa271c9f1867106891bfe75e88dd0dfe037406c8344928b2bbc4ad8291158d237646e8a09183e0a3c58b48dd9392439c4d14777816a04c239bc1311f2204c41058e8f04360cd412b825904a236247938e5f22da16e430080490f4a26bc3aa830f03410d1678a8d5501061292098cce519d244ea005c13102be04c40ad8131068a27c400583911e0205640ae916b025e055c06480cd09721cdc3bb91351d791dde152877706ca0cb45844777865a2cfa39bca3306ca29e225cc2ef0cca30144d18c0f08ce3c5424e84b91d7a1cdc0db81a30bda397c78e85b70baa086c055803b22411cde52189a3162e01846aa8411010a3c7401b873689730a941508bf0801727c409883451de63ecc3bb8f0102aa3ecc005898f062e2512005cd891f6630cc75e86650516037406c8f151aaa00d44fd800b010e12740d284370ca6397c7938275120e40642fd8f22801730cc75e8dcd01b235547d980dd1e2a0a2c33283e71f16101c2088f0d204e3c741d6803109720c5c19888dd17822ef42b2810f016202bc00549fb96060c5c4fd4fb382ba0ad2779c159026130ce15082a5054e05648828bf193462c5c52180611aaa47b48464bed806a4d725e7d1191aa9281e0c5824693e304c484b8344938726ec4e184611361230e10d82b29157459c78e43458262057c1a247bf9de630cc23b8c44868b0d14120815b02610d161a281308f6b11dc4dd4777a31a1ddc5f6434582ba0d140ac916b0f0b12e49fb905a8eef0d845e344b9a7ee29da1a2c15922d60ad65d48311148509062508f15048231444e4846718b509062508f1525de2fc20d4c89118d104c60d484b90f7e090445588c30eee05ac0b389f1179e198c1988997139e4a2c08d81430f0a13443798343173e1e1c196827d0f6a0d1415a86d310ae25cc1008131250e1c8c0d184e30c62158c13a8491245927c6191908702d6059c7d9814306c627c47d78a0714d229848388a7e940f084c9948a0714b13ebe9f48a5493e3421c24886531e2a158c26f845b015a478c06f91ad1aa9226e49e8a3b00ca27c23bbd08702d6059c459811b113630245eb89a717fa1ddc23c84911e29230e843816b02ce3ebc46148899112276c03289d09f5f059c488c91106624692613c9dd08f2276a461c2ef0cca2b344ec895315822abc55f86f3118611e403181b7054a068c78a8d551d7a2b2c72f84910daa2b0c21083d5229e16e42ea894184364462455c241107a1efa444c0611f5d090644491cf04822502444c7bf1f4a01c4328908702d6059c4558c2711120a9401090529f6728dc1098a2c984f22cc9ea8bd70eef30244d38bfd0eee304a461c08b21063552455c1671156230c467c331062e2aaa461c167115647744f348ab93b249b456547bf8f7e058c61390ff154e3ecc4619095124e24a41968f69119e31ac1a18b9f056a1b4c9bb92868f7f05c445587bf024e309c9a490ff0dfe2a9c0a18df71ee21344379834304fa0a2c3da82b5068a08047b481a3250e1b4c41780ad01ba036413a8f151aaa194c041849c9ed34fbc59e4df798aa084c6354c27958e2f561928af0915722ac4678b4d954e0c3457ecbb704262f12553cc0504263082455c8ab115a414a3dfd1cf04822b1a3bbc3d524091cde0e88e22897305b41c0877721fe050c0b2873718d60dc437984b9184d1dde578816513c61ddc8bb831f154d1dde4f1833315111bfe4e5862f842626ea120c399249a3c020d4c62f0dfe06a412087bf0eee05ac1918afc8f0b050c3c24afd95fa198c51b8a7b211629fa57ec21326520cc43318a5f211628b23bbc8b31ed2046c0b5889b18522f5c4d38bff06e21bcc0a18afd22a21ddc0a584cb0efe304c3da9399169a2ff244dc21326251efe923816b0f7e226c4f247bfa056257c4f38adf15762be48d1829108fe) (ReplayFast.packedGroup 6 0x4c8c747411781d63c8c75e8f150cee154408b89bd139a0c9444841179e2a1ab42f6896908c6194c4b540e39fae0a4c786842b16d6029c4d540479d7a00ec6aa8551244e3c340168101008e0f9c08b8d89123a1d743d0886101c5045e2a88d55008e103c1ff92271e1a165401d89231e4e045c72f81e52195045e2fd866b0ea24f8a023c0471b12043e01d84a50cca3644071c7ed1d1d011e2d1803b01de129424e89230cca10dc79385fb0086397c0f28ff480874f8c9f889c6800f3554791800b1c4600ac2cb80431d7a073c11585ef0f221e4c3b187fd000e0f9c48e8d89008e3c7433a923d1342127a023c22b039e17bc3c587ad008e3c5433b9238808f00ac11581cf0bde1e443b183e7123a36242a880ef12463c9c3358fc4800f35547918e230016010c75e822b039e17bc3c887630f9a00ac2a88047000e3c8c7118ebd0456073c2f7878b0f5a3af47918f1d0cea490442284a4800f002c711802b1d7a073c791822b0bde1e443e68763008e1544003891d1b1203bc25286650d123f147934007a77a3c340058e2300563af40e78f23045617bc3c887cd0ec61e2c3d680470f261d6c3c787750f121e842cb855101c63a3c2ff88611b1203bc25286650d12373430d8f27076e490c003829700c6045a071c1011d7a08ac0e785ef0f161eb43c48ff10016154425286650d123c9c9f18e5f079201be06c8296808f3af47918f150526218c48e8f0d1b124ef478e86b101d621e2021ce231aaa3c8c07182251d1e010c0de804680873c8c71180e3044a3a3c1278f2704fa165c6aa802b0aa2010c1f3810f1e2a040c9a8803d1b9a3c340b98f1d13f6205c40d921b0f9221bc3b18041077e4324037417382064d4401e8f0d07ce093c79386a3094210dc2fd824d0492362472f890b246e21c43cb410f87ce0894747824f1e4e00ac1268d890082036c035875d1fe248dc023c2491cbd010e791824f1e4e17ec2cb802b02e615446718ce7021e3c540819351094a127401e86650d4610dc6e68f0d1e3a0eb44f883ed0b6a205440b921b0ad61fec3e48043008e18e417683c10db21bbc16c84fb0d6d043e127810f1e1a00f407f9350821f0a4c7938f230cd2117c2158863163e30bc3e786a70eca06546e640e39c46165c6aa85510a423c54081810f0bde038c3c48793244e00f43fd87fd1e3a4d447478a0707ce27ec79380f71b124bf44874a079e2a1544252849d0cca1a4421b8f7b1e4d043e71181d31aa9038e78683ad1e2a040c2cb8d55005615440c387890f221e4c3b187fd13e212941f3886901c602a44f58dcd032a3c744fd8f2701ee093c6c4810f1d1d27ee333923a832b07a472f80452775038e7868f15020615446aa8597030e1e4c3fe89f1094a0f9c9a880e31d1d043e02093b700da043c6e640e390d221cc4068773030e1e24071819521d9038e3d0827d01c6397c12992071b11038e97e80e293e3199435186911e3a3c9c1f6923a8a43388c6aa89fb1e1a074c01e85971aaa00ac2f787910f261d8c3ad87fd0a42281c2d08f1d07de19cc85985d91cbe16d44f84a079aaa1fd41f3806b032b010402281948a43035c23e848726a2148430d49fb9c46165c6aa83eb0856218c3ab87cd037a209472f919d13e3095479349c383da3fba4b6c0f704aa362472f8945837e241e97e8789030d21d61338f26906f086c9a040f381e602223d3c037009647fc0f880888ab716ec0f890c48a4317fc74743c984be3622159c2b308f64c7a082c10509490ace4de84811355080e78a8f230d6210ac10142af8b4e1fd2149c3ef07d63c74101d3bd1e1906566c482531cbd05e61f381f303ce101c78e8e5f1e2a19cc4d0413185e61d62005c17902d605e40b3800b0262065433290870116355410183c91d7a07644f5829310b238140b3808b1aaa0764973803d23563c340b6896d0a42420c15782b285273c8c75e833513d61e9c14943c982ce421c0458d55054e4b0434e8697224a3c5478e83c907de3c342ad8859211d156e2908b2506622c3a1dcc42b1e19080e0b390870116355419a82a104163af474783b90406073c42c8e228407086c33282030f121eac14b80df1e2a091434a8e231bb63c72101cff10f4245b410182051b1200142b48601033a127e6768f2687733af40b39087011635541238fd71e1a20dc0b3808b1aaa37348d581370a410ace4b483b712cd06560ca816d056620b475e419599ca33a42ad92c1032a4e647f3834b8dfa4b0a0cad2c11d7a059c0458d55032a073c0e181dd1c46397c78e85a920f506560b3808b1aaa127c9608ebd04163a3c10d833507721bf4836911710161af442c8f73069616cc0ca8788906f07748838f1c8ab708fc1ddce2305c637321a5ce23030e4564786419599ca33a429c84370f421fec8b68d8925a611247938f150c0219c431e413182f2002c09882a502da0eec2ad8077069638140ca803b25b90d2e1528ebd02da01dc3d38f2319d233941a5817f22ca1bf4836853906a21af404d90b90bc61fba3d3c22b1c4600ec973455b801605e409883bb054a06542ad87378dfa0d4a2adc2a51d7a0654843912d050a4b9c6e691ab007a250c78684b31e521bf45b78350832b339467483850696156c836819506a9156e702912c8697098c132834b09222e1a149cf231d7a3a3c1f9855b0f4a1e843c687ab052e)) (q (ReplayFast.packedGroup 6 0x2a8c3db8aaa96df0c345544b6b93ca084c52f499386e2264a5a6cacd0426302a459c8b313b12cfe59f806100ca295259fc9b500ce2522331c6631265217642e89fe961328045934b0388f626724b3c47d12cd26164378984954f32447f34a9b8142476a53cc10f1391208601688209413119c23e8c0e940f08f44b649f1986a30f4628846118b526f67418da709663a324c2cf0f1a960fb478146c3a17a1b0c7b947bf98561efa4bdc3b1076646fa224c449013525b6049908c92d709148a646b7a15240d2207c6b7081e392a358c62d221512e625c8eb503be34ea1dcc3b90d6234ea491c1e5082200dc99648a7844a229a487c5fb24cd242e6c282211ae916662cc93e291eb04dc6e346b18d623aca46fc3e70949229e97e87890bdd21e60268f8290eb3f9457d46b7881e1adc6fe4871890a229a437c86f1e0a0fbc6a4486f87d20fac6a6486188f211f459147938f263c5a422cd171a9e08946974817859a382c1678d96859b0b341718db88fdb06047be47858f0a3c423e7d3fd201e0c9c52347cb9d0238541128efe8f5b471c0ab47a789c24c1a3c7c78f191d1dd63ba8e588f27386c1128e868f1f1e3c0df81cb1a2d1e466b582251ae91e3e70d8d4d037a395a3c2ce85044a38623bacddf044a391a3adc3ed23cd1d5e30592c28e3b16dc2eb46b7837a34ea263d0271eea131a358c0db1af51a2609e813b09ed079e0bd81e68c9f153c98b4639a1f6055a1dcc3b91a9603746844637806e4a6202bc0d50c32015a30fce5d1ca612cc6d1461b8bf6475230cc05301a917d60aa81708bb325344b7859780f225ca2b5cce119aa12cc643455b8f4245ca290cfe527c512e60ed81d91a99127e1158f16881f4f440e781b91a450ffe2da85b91cad0f261f383cc80170fb400543bb813614e21dcc0df01b236021a2c5b911ea493a159c17f083a4aaa101c59b006606f402283eb210a48c20cec04101b602ea000c0010339079e2d6864681e7012c07940478822011a0bcc1e5213505ce2028fd6808f1a242ad4007808e001a082c4370dfd038e2c985b71342205440b8ff10f1606740008f5a80df193c4db4047a3060eea005c02d0b2224748dd923c800f002c003804718f23c8c711806f01c6154471181051e2a06dc01a80fb26a23a3c11285970bfe37747868033085605cc1f387cb077d05ce6ee8f0d085600d407d93511d1e17fc0f58d250cca1a2c6c4861b1f7e3c9a082c17301c7075478e406f9e4600d407d93511d1e08942a881051e2a038c78e806f02f227ac1508f2e82f3041478a803501f64d44747822507ce0acc78685ff03ce05e40418e5f102a205c2db8ff10f16080c38e85f500020c440cf406f9e3a3c54791803501f64d4474785ff12f607ac15686a71a4a09540378d8881c707cc797866501c5041601a80fb26a23a3c11285970bfe05cc78e810507ce101c786896d030e3c9c3c987fd13f504160b98f1d006a03ec9a88e8f020a1a4479385b5040634940448d89009e26bc72f4203806a03ec9a88e8f03ce0ab472f80ab135e12e20b9c6a308220412023c00700163af402381731742076c78e41739d7a3c8c2a881731e2a19dc10180a725123c74358834501023f1c1dc8b2c868b3f5c786842b241d080e7918ebd0aa205cc78a8677006a1fb474783f30bfe080c1f383451e3a1ac42c681171e5e078c72f43459e2a3c8c6ee81f11e1a3cbc21586ad12d211c43298b28840715440b98f1503d61ac410181f1163e120c4b441739d7a00d479180fd242e3c342ca87ed1d1e0fcc1a283e7082205cc78e8d890cea218491187a50f42397c40c87ab247a0a54793826b22690d1607e8f23094a127421b87a71b124f0433281f105261a240278344808f3af471181cd008d0a4e01a80fd24e9011e00380f91e463af4711822b000e002c02383e705263c5433b82b31e1a377435883c916f611f44c243c99e46388c75e822b008e0f9c78a82b31e1a37743588f1d0cee091c1e48d8901ba45840878e5f04c23e821e4cebd04563c541598f0d1bba3c7433b83c9137a118c43a85970bf616d4942923c879311f46f18874856710ac3ab429387ce08ac2cb840708223c3478e81870cea1e4c3ad87fd0bb215a430c40479e463af4711822b008e3c5433b80e30d6207ae159819588fa237a071c5971bba3c340c3842b0c3e1e4a023cf231d7a388c01a8551094a127421b93c10cca08ac6ee86891e1a3c9c0c385fb0f121fec4e38e5f009e07aa003c0070076011c11f80e3036e3f22071cd5501fe3c8c42d8f1d047e00ec9a880ab1d1e02442ff8d8901c6065472f90a10f09065611f803b03c23f22071c9eb03c201be6be8e5e808f001c01d8d5500163af402381b703ba064c78e4047808e086c1f992c12015011e75e8d551e4615440238f1d0cea01bc78a86b101be038c20b89790a2240e408780a716f6118c5c0410f8c6e26f2037cf231e3a163475e86751aaa043c1f381731b1203648b08d911cbe3a3c1308f27247a3fec03741739e463c742c68ebd0cea00ec04880ef015608e474785ff022e397c1368f270d5248f42da84a1102a10dc9d941178b6e17643fe917c821f3af47918f1d0cea35547eb9167022e362406c9161021e364472f80a71d1e09843548b70822f03bc90084a4808f3af46aa8f230b46011c78a867701be038c08b8d891b22) (q (ReplayFast.packedGroup 6 0x1e7463f878b0f461d8c91f8187040e31f467a8003000a4e0c1f3806c898f13ac37290d0884f334465485b32466171467f8cc7195e164c399873b18fa210c91f92a718fe33ec1ab867910e90c7686c8531271a1c4a170c51323ad041e083856111c90b36560807918110b2e2bb910d084d0afe1138d68853b2c244ba41eb9de629ea05ac0a7016906560ca81eb13621ed44e441b3a18241d41614189859a0b7c1658d94823314d42989197217902d60d98c4d02ba02d2065d0bd23d502d60d9837f02ca0b8408c8a7715e231ac4e58b4b053a02d41be8c6917d62e7c379837122a21b4c265814b0f0e317442b87230c622d3c494892700be018459e81a32162501418480cb16f504660d9837d2606059405a8b4b05c20dfc18e89e312be2be445b8af51576141c2438f630de6200440287d50ef62b7c5098ae5098e2a3480181a30232062c0c4855316d2385418482bf16c235da08cd171023204e638488a282330a74a02805f231617340d188b706fa04e408c904f06122b4c7bb8b688273462c0d188b706fa420409c8aeb243a1b342cf8b691c29131e7b1880d0ee6121c0308d28863b06cc1be930302ca02d414e8b4b05c20dfc469831d098e27845f788ed10e2121c7b19003034620044028fb90fc21dec2c38be71276062c0c4855313ce2da470a8fe10c7a252a5b4c54b260613d437286df16d2162c2118bec93cf438c122871692772f8c29e811b0a0e462ca02805f1bba24ec840904105c62fa4813943093c34644601853d18ad21c61938b0a898f3d6c4cb431d83660dfc0b28b4b016a234c283837d26060a744e7893117e621c463681432006068c7b18c591dde0c7440280ad18c21dec85882710cbe1964263823b03161fb42a98716898f046c8c5940500be377484084c718cd234e77b894914f6300c51b4871864e2d0a170c16505c20cac95e42e186560b822a9c6f9217a1b9470a42e183660df44f390030346234c282816500f202d414e8b4b06fe275c4f489e50de61b5450184871002411c88f8631216209cc056820f13ba14f443889e11736276c25282e10aa60b9c6e14b9b89821fb47e748718d9621c24f3c16500f20cac99d48d382ca01e419588d293ab144c7f791fb118e4ec2438c505090e280c402880d0ffe1dcc37591c101c106ce0d9887113aa057455549d582ba21c40d98165065627520d9c16d02ca21c40d9831113c705744f341b3863e059405a838110e2234c0ae89e313ae27a437981b291a70574499487182ca21c446980b5070205b40a28b9b178e2fd49718a2091a721c40a28165070202d4469816d17e9384e53f90db146d234e0b6831f11a521c60a2816500f221c45128507177614f41c080b51dae2f2a438c165028a01e41c08871016a3c1486d852d1c2521c64a4852d139d147628e8372832b06544384c3d9f760f625a7c11b169d21c64388c3d08f2314231ed15b01524e12082c1050c793df61098a1a97eb2fac5fa8af09eeb151c95f928a9ed719cc75a4211842210740138351058211aa5bad1e11f2618e23bcc77916e93496692827895e737dc579433d9d5a0cf473d4f059e0a2fca7b4c53d0a7605ba0d9c9dd0a7a06ca782ca7f18b23c145e54add91222b727adc9cf1e634a4c4df4f29939618be317895a9e0b43a47b04bf597ea31aa0d9c50513d227744ea917508fa06ca709ca3700f2275a695cd2b1e0a384c9564c8f991e29fa695cf051a4206e46954f059a86384c70446d781661b5a108c01f04212a267b48a889e0322244a64ef793d201e453f4b2d91222cb2779c89114bd24ee283811b1276472a680cfcb1a0204fa76bc55710023b5c5ff903f17393b5e55d8db915553a9e5a88f87172d340600c8d008e731ce42ab46c98cc229a21dec3bd0d920d1a581c48716053a3e79983391d3930462388c109d03199c76b4c79a0163812464c061051e2322108c2111e612ee6246841685c30b842a94a1388ca4f324c9c467142525464a889928a43070c2904875838a21d235bc73f0d6d1f3e0db87ce81c706fc07148dd8562237215ac39b056927c686a8bb8911b0c9444644d789ae31e2453c1bd114d1efe3df89f090e3035c438496b81de25aa5f6c4af0a710b3616e82cc8017077400549fb8b1a27ea31bc2a11d4d16260f1863681d303a45f645738b1215ca408d1b5102139760e590649ca3153c7284e1586fa4d626f1c53d22a5367e0e58d9e96bb034c0388b5c8e0f1c1c8bd43a186d60e826edc47513351ef61b587bc9b73440c85b4bf5a1b62f125dacacd00f230a25d8c47118011f062e286ae87430e843dec7bd0f823ee4823851f0a3a4b12507c17f141e055a234cbb108d22ed2426c48308fa2fd21fbc48500c61ffc3ea83f7109936461098a688f67018c08d81130f6642026c0d0e12235284e05984250ede284a658c28b21592e0636288c48daf0f54284854702421b5c658911c955b2ab45c04d7d809a01447d145438286150a676c32b1811339e1958c1299c71984a0a8454986730cc49e4ce1985e2912647c9e90426298a63cc88d1ed530d651490b7142d30ce19589a6985f0cac6124c2b842605ba5a6cb4d18512fc62b791d8979f2a0c92a8b06978349744d34b818fca49ac5d749a99352264e4c989528fcb1f949288aa496f706247c0495186d625425b5cb6b14f52dc623984249547) (ReplayFast.packedGroup 6 0x311a19bc7f916b90ae6315807685371c3c00342478e06202a10ac3571ee1058614d8076828f05ec0c080ab8312205a053c2471bd201da050c6fd101501c60508076804b3e3c03b401d814e01da00ac01d02d2005400ec071003a0ebc95c80250656220a038c325004b00741d78025125205b40b08900804b00741d792b9112a00941918900804b10fc00e83af257222542838bd911da1bcc0ae88b706e22ffc33f880110aa0ae4391845f0c6237d2011c6e91dc500760388025003a124410a401d803a00942a892b7004624c410989188047007401285510156008c480821311e5008e00e80250aa22f64011814711d9008e00e802500460cdc192892d06ae422a19bc55110da084c433401d815600741fa88b6804b02ac011801d256e01c431e8025181a117c6fa86310ca623f4457892f1fe62482012c01d0c7a02ac95b8025066e24c41928904866f3da40558bd92322238c473837b1fe62004318857b143d00960558bd9003a4adc450889d11720d9401240ab80460052012c01d256e22dc454889d117222b429d86a6804705a45ec801d256e05ac0b1863d1b1a3da42ab8801004623b403c889c8047411c01188b711421edc45c402380f22ffc498401d82b600744368015064a219200ac015004602d4055401d82be459405a8bd9256e01c41d983b10ae6034c0ac916b0e9a11744bd845f094a110c3368291004a01c41d883b301a611740ac8573075e005400e829b04b244e404287ac804b161401282c91d7a3ab41bb833d066e0994764437786ee23b2336c92d11d624947ff892e8c7b1b1c494429f853e01da2d9c983155115ee0568ad88a631c2c29c444380e223dc47188fb120a14ec8c888a1085e45ac46d43f3845e38221bfd19500ed0df629883f31cf6089c772437b9ed2156210ac6531be901de03b857b0b661dec49b8159129e01e44c340778af601dc0ac8a110886057403bc21506fa0dec03b866d042a0df431e93a10c6215ec2d9936f0e3a274c1bf8a9d100e121c14888310cfa208c4be930b13d51c7638e866d86fa085431e93a10c621b8c2d98a9f088a2e2c5c1463d842a0df431e8b5106f64f1231ec71d0c7a2a421bfc66d0b650df610a837f153e18f41be8a908cdb133c54b437f86fe19b42d9871d16a22d1c7dc8801099e2df238ec0790b6519b65a2831316b50dfe10a837f06fa2d6a1bfc2150b66050c336837f00ee0d8c1ab83d68cdb08541bf8077224e0c945c9437d86fe110a10ac21506f915ee2bd832300ee0dfc1918077042a05741becaa106fa16ca220c6310cba110420f8f9c8af742fc2bd815d0cda2e545a88169130e16cc5be8f6110023ee45a38b5a8cdb16cc03c93be8af70dec10a831116a50df603c8b96842b1c7410a90930e3a08540b28842842b1dec38e866d0af612a42d9855100f2261c10a807702e23be495c8b830a96215c193c6fd225508562d9807911ae2354336857b0e3605945088b7d0a0e14f47539191064e0df45ad89eb0dfa068c151870706a63f4410a8a95196e462c683888e8ef71c743c5877b02c6274a42bcb5b25262df23c5c5b300f21dec0b18a108ef705a485f471d8ef605640ae871c8ef7057485f46a78a0a38ea336c66d00ee16cc27d853b0aae200440187db0d4e058c3c5885700f20dac7f99191143e18c4056898716b61dec5be847d0e75215e35381590cda210e82e80768f171a9c0ac866d00ee1e2c82e47b5870a1f8c83e478b8b6613ec29d85571006177436284b50d4e058c400866d00ee0dac7f98a1f0c6202b43bdc5b300f213ec29d85571002261c3998a3917262e0c5be8f7f16e51cee9c98f848e6714ec5ab8b208d4f1a9c336871da2f201da353d0bf0cdb12c41cd8c948c7b0c4c54f45b3a25a463c506816500ee0c945c7457b8af644b45c245879ed2155a2bdc57b1532161c0ae80768b0f161c50583311711161e2bd8159153115ee03c8b88863b09f418e84268aa708b41108e870dd23a32298c3f3043e08b475244cb87fa102c27b43a383921c72184d2190612390c1138df88613088c1178ea480fb01f4184812707461f8a184c4cb06124b941ee85790af615dc2be8a3100fa1b942b685530a621a4486845538dca1a1486845318c8e1a9a265c57900fa4b941ee83090af615dc2be8a310dca1a3c8684309861201f41218dca861312a4289812725ca43649c685310e29081e33686691c7206f673481bd1ac506ee09387e28373431c7738f570cf23d4203ec6e50af215dc0938513095206e47fc81af06120c1c03e90d9232e06ec10383491fc5081e2898de9055e130a03ec6e5024e12a428981af060e0c2488685490a9a32ac10389eb037607d42f185e500fa25fc2518cfb06fa1d32103cca519220d2480c41b9898a1b9409381b9035e0c1a0dcc1af040e02d40dc85310e2a4e34372857d0af615e42bb81270a260c2426585e31462441c1a48d0101f204fa265c6e5040e02d40dc85310e2a4e342759318840f144c254812705c2081a263c4c71da63b6c3348edc898f131c339866d1dc1131e7408ed4884f3d2433886771ea50c7633786791e9906e6122862b016a0b840938513095208f40dc93b1063a4e0a0dcc62b05c2049c289813509521c3c0dc8207a1b24be20dcc23d043616cc1778ce91952334465e84271a06180426385c1195e06e47ea89af0f2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3262564cac9045208bc6644ac999ba08ac65f4917922e29cc66e822519312af649285389577084c9944aaf8656273a54bc0652175025e2488653012e1d1c5c34a95952a3b52391ca97155e1c8c68a4aaf845608b468b4a979a8234741148d4e952b08bc7004097849a025c55742ab961e11e45884097952e1244131809702fe0aac54a4723845e34ea155c60905561a4c2ce91250e4614dc84e8fb50e252abe3a387ee954308a47154a9f8452346254ec2291c512a6e1f08a998bc6452254bc20b049a194c80c8918952b194c126891989221d1c35648f3923220dc4794a7d8c02023c1044a7b808a40949f147b58b761ed2230c4611e8118365eb8bd300f22aba223c4470c190fd63e783f494bf0c944a4499d841e09ca4cdc94313360edc4ce462b8c561cf2480c54f120107360e68d3e948b36f423e8dda934b29144d289a308fe06a24d2c47d08f62692522cc051606301a51ac99f18222692511ca23090e120c5684a2392aa12044ae499f933e303c23989a2933f121c237899e93fb0c341928aaa8887110c0b749e58a0e2af2263c10d004d109e0568de2863b131c18e8675084d251e132863891e7168c35547bd8b9616121c0c59107da397215bd031068d07ae0f58a7d0702279415b8a4514f60c641978aa9207a27f21c0c1eb14fa1ef41c08a448f7b2dbc53d81eb14fa01e489481a883d729ec51188f30e3616cc0f587bd128e2792479c71b11e616cc54a41eb8e3616cc3de81eb13c91ef638d85b302ba2a520f5c71b0b6607ac51a91910a7a297a0f5c6fd0e3616cc47581eb148a1ef41b5835d279d07ae38d85510b660e6c0f549478b66251c03c8a7a928f251c191807918492a56522832514f5251e2d98169128e0cac4e645b382ca059c2d94a918cda162c38b45b38e9a059c00381a9113a0c94548906d258205642d280a118da315c57a853d06ba2d5c632816310f6273403e847d0b652a46192835717dd227660388911849086e10d889c9517086c804421984360862193c21b064d01de9b9807690f721ec03b4211842201da53cd1b100ed02d605a807694db086c8a64a57843631e2433c86700ed1b0e36180769463086c665496d843625b246ec21b11b9284610d8ff88567086c159446b88d601da4fcc9f900ed1ac635880768e4f1c9c03b46378c6e01da507c21b2015283610d8fe8905b086c41642ab84360aaa311c62300ed190610d86409417086c80d49eb843645720c8c21b0321279e10d922493c7086c9dc49e1843644aa4e9d36b00ed272610d8fd8937b086c53646b384361aca4ddc21b255526e684c80768027086c00949af8436467a4c3d1b300ed137610d84dc92ff086c99240c5843603124bec21b268d25ee88b8076814b029403b497584364bfa4a7c21b2511252e10d927e9277086c7e94937a4ae01da498d27d00ed24be10d920c925b086c5a44929843644ea493c21b1f8d249610d8fc28be7086c2f948278436209a490cf9100ed162e2c580768c4b189403b4245848a01da48cc21b1fb508e611c8076847f08fc03b4243848601da11ec23d00ed02a60548076847708ec03b4237846e01da11ac23500ed083e1078076841b083403b418f8436063a156c2ad00ed0a8615080768c5b18b403b418b831601da482cf7700ed18a63148076813f027c03b4901825e4362065c0cb00ed23f690a86cf1ac923ee3798f748187030c1f148f791ee23cc4d28325139923de0b581a891e705b40d444bd86562daa0d4cc51097a0e6c0d4489da0164b048368dcb09ba18242d2858485470a8c44e48ed895a15fc37c92c291d74d1403b48e7a49201da471d30900ed12f660f832518d112ee25e8a570975236e1c2878b070a4d521bbc15911b62b241bb874b15dd0dde46d855106ed236e0ac832515e9235e1ac8f7091ab29cc46a821f043a326246accbf0446324a469d2b10126029a45cd2f7137a088405b8f06916f25cc1448b40915f01e44a648ad80f22a2a454c5c11fbd217659f885c91431ba478b48959142225476d48a1843e08b474f489d816a3fb2011c023113a089c92d8980913b39e43748e74912b089c73a455b9fe2156a447c4b31e41220e7888e1904563aca3dac60f0b09005600a87b48233005408c487b802a4c52065c0150195084600a821090eb00545b04871802a2dd2436c015141d219e00a8a9a8d87005436146b7802a1ada159c0150565193e00a864e8c73005431c4865802a4a32235c01508d5215e00a91229023005440846b1802a1ac2424c015111d188e00a86229087005485c40c3802a030a40bc01521f5202e00a90768f5b005443d478b802a410a3bdc01528411c8e00a8e7c8e3b005482940a5802a0292363c0151f0119fe00a91888cfb005489b466d802a42f231ec015211118ae00a904c8be70054424441d802a10722c5c0151ee5161600a858a804f0054013457b843e4c02011c0231db515ce2b98e3904463a7a2b9c22f044e37ca24fc5731c36127c75a45738ae608a41178eda8ae738e41168e028aaf087c689444395d2084c631430f861e0ca45d6420b841601da21fc3e70be50fd69fe900f16350ece64185388763152c250810f19f50ebe64e8c9f0a710dde56e8af4821f0ddc08783af08ce11c462843af94f20dde977837708de11cc4dd4377a5de26e419ec4871889043e62d810f08fa) (ReplayFast.packedGroup 6 0x428478742d998722f5a169c2d905a632141748c9685a70b541698c808c270494091915f004d183e3078603014d0b666698c9905b2321a2b5c32309d313a4499856b00f225222b5c66309d3297c0ae893c879f012c013419182b2257a02ec23f2426286411f885b007605ec2748191044e29cc1248093049a01720c8c85b23060644254852f079e33c467e8c7b19160fb409b8a4e89d30644254852f079e335463a891319b60fb45274191a306064429a84ad095e139c2748c83058a00ec46d41918c260644539823f007612a429783cf0ad626bc5b2456b847e089c2b54191847e00ec0bd824901262074126856f032201722b5c23f007612a429783cf135e15aa309c53518e114be29785f3895225e22d1c1e51275155e03880268a5f139426d852f10b608fc90984188a5f139426d8557016a06344e485a3083202042974557a30600ec0bd85350a6612b427284db0aae106486585a30cfe07944e482390c26286425784e70be60244013826f1fc2135a2f9c07100b9155e27284db1742104c07e852f02f600ec2578071004e01cc9b083f48a5f29ac325435595de08a41aa43a9994e08a466743558aae34520c4d183114602d42d2870f0e1a14bc0b483a902da0574954879310220d54436818886ab004c25686468313204405a85a50e1e1c34297816907524aa400987570e6a17cc008803b0d7a001c1aa818890231c3c29783a9255202d40ae816900261694386816d0f262044436873500763812436d1831921204627384e5095a235442191e510b11e4e51889eb23f21e4c408922d14da152c01d88d50a7120463c990ab10223c544368fe7198a087c65c486d94e6087c661452f8e1a1c3c05a80ff00260a9c10d91830f2614bc29c886d19c906267e5818890db29cc1118ca68a5f152c2978549021e323466c83af044632e20a6c1df0299219643288678e1e228a373cfe723f10be617c86e690cb0e9c053485181224caa3f8c4a10fe120ee20a81f3082520be6b18d4d044e34d2408c45f021e3e840ca48099e5e06a4595847f12dd1fce43c80848fb3072472c47cb9c6208bc7a3405d89d21394257805c8f231f643e542bf9ade1e4411782be8fe3043c3c2c7850fe2089c1178df08fe33a641118e328fbb344c1138d1c857f0afc6b747938c0e313c2d291f88ae715cc3c9401f803e004445d47838f0638123ecc7d9044e088c71247d99bde08bc74846c3a0da1c6415c86270d851f4636390b5004d1ed623190d28f07460c1be478184c2029a383cd5d16ce062c2c246d78136477c05346c39392295a325c8d523062b922aec60923f1151629e924a857704bc1c390e106a60d4402582bb10d914960e2891a8a07140c85342cb8a660b2a291c46d0dad0e0601683808a131a0c9224501816a24da27ec1470cd913660bf87b4899b00ec4b544c9937a02d2235c38527ba10741a88707057a16120c0c1810d7a161208bc1c5022d11860548866884b18b436143f1a7ba11aa1ecc38510210e7637b886486e70dac4c942fd873a3b62120c7f30fba0edc29f8f94823f0edc23040658f060f62028c64b1535006e0328747210e059c0af801b0646276a00dc747101201943a381670a8a057c843801b184e21445f28f0d1e82014437e835713ad01464c38715050a1a74768401b80ca15143a3908702d6057c0b380631012214400d8987227a25046ad401b8e8e421c2a28063023e2024428806502d6057c0b386fd00360ae40288d551ab60d64558405192820ae200dc6fb0dfa1be429b853510a2018c0b385490e3244f46ad931b0032006c028804b048215747cd86e50b0a16b47e58da084833d0422b846d08f22b5a08fc15f119e019619185450e8e421c0af81670aa2047c0328491012e20ec428824114c21b5417e8a2d105e02b458142fd8dfa2de48364241842611e49978a70823f154412040658e8e20243a3908702ce15444288065185629c2032c74702ce1514032938905f901962a8874702ce0dcc26680650a8a0dac26481b7023e0bf61928a60823f158c22f908702ce19942a48551042614fc1db8a6919e63cac1ea8425084241cc17e87d10fb210b408f8e63109e0fc2266cf7d14491326843816709f2133426485630922140426c850909fa059c4048a708a03421c286850b0a02202461d43738e8e0dcc27c856309221514843816710121324090836b062e136427e816f20e6299226cca4b20e629321b9c12106e61e043f88747210e057c0b3871b0aa20c5c12083d50632421c2a8816702be09045348e1314c220ec8368b8114e10dce26c85250a460dca404d08723551516191880889b3151436d84d90f0120260b5815f02ce1544331406582d6057c0b385510646198c404832302ce154403289f5042627fa032c3230e8e421c0af81670aa22224032824091130a2c404836b06461d1c0b3908702d6022c6aa8d571a86095c68580b3160629645268a9705421a741ac92c1145d2026191874702ce421c0b5808b02be24cc4e88c2713b622244048cb11ac21a7496089d706b20a82404c889236d188e15081a3101240b4311818b014d2c0e2488653170d2bbe82b8d1495cb29cc572821f044e3322572ccbf04423372404c5790ada0a944044a9f953e34f256ecd09044e341202ec05d004d1f062e087c09137420c44d4ad99592324c568cca3045a)) (q (ReplayFast.packedGroup 6 0x25d601d897513073f747c249818b3e0acc0c0835092fb4ccc16b497780ae3ada4b5c66d0e2d259e28991d71015195632a90cc92cb11fc23e81a8879f00d404883ce92bb03ec421495192a23d5c7aa866b1dbd25467ac8ee50cce19d477349499baa375c3338dd2846f4b0411b8736928f13848b449419b82368c6e290a11b8d24d601e80c492370c2405a48c39b3a36ac1118dc8817f4bec68740bd817a001405f48b98d9a1b3c2c24749845a089c6d244d98e92136242ec0a7007626bc9cd8022831f029c0c7893b0b5a008a10fc21f1a6d20de6d4821f1b6915ee2bd86771ed515ee78786751d65154e75b8f170cde3c7a011c0230e92154c2bd88a089b3260426c8ee28e932604116821f1d4519ce45c8f2089b3089c73c441f8ce619e475b415d91461c3c05a83a715b205a46528865127a0d344f08539042e05b41d288a30d7a05742cf818109b2170413c84490c96107c81387490329107e451859f1f690576451816d02d202d41d38ad9194a219449e834d13c225b43918539083e05940ae86bd093e294c0a68837204e0e9c05a816902ca05740b686c50da236343a4859f093e053454488091ed2155440187db10ba13a44fa938103d5217681b832b167120de42e8a8900f23c0228fcec30a3e19d43358f368a3f147c79a46b5806e20da004c6b500111ef62ff81168e87139425687bc83ab282460241c98e8607540e448b7946a267c0d442a982c60aa2457c58904e122b636991328a3f19bc79c451d9306147c28e48a984ce251a36ec4a9126913260b08057203d0de676392c685070e444ce421b83ca22a2008c21b02d200442648169115a2732008c21b02d2057414482830dba22bc13e891b014e329449e8379257614dc84e896d02ba05940b6816904fa246c0538ca5127a085c3c78977280a07d40ff82611282192c39a8011094a04cc33f86bf233122be45788b68dbb0a2410d815d02da05a4794421b843615440b581670f2607ac47b8285185d086e13e891b014e3294049893d0436230c810838d20de2e2c27886dd250224b210dc27d0f1e029c3a6821a927b024c49289bb0a7122b60b6815d035201e44ae44c9850213244168b4102da057445681a8899309f4053896d0e46037c32581ff04fa029c4b68723050a252400f891b194a024c4a885e50bd60acc29c89250dae11ac245889d014e329429c89250c22024c264893d20223e124a8c285050220b45a0816d165925262528bfb02ce018c0f548cf919e08ac1168e1e928319dc33888ce927b0d4455e491b95922b42467cf1f045238fa461d3c912f9230607a85f49107098c133911090c31b3c366807d0b090c2e363830a9087015c46147dd84864b023c9c289050e0f623c7c17b02fe029a3adc1e324c9192e4418a95045a08a4719442b8e2e1c4c421874c87b330cc154c9a702b2059c4a9807913450a9e02b83d8854b1d0448442a190c21a1423a896e853b1d1c38c418d9b0a10ac6bf4057854a0a840c6805680cf00ec5364057854e0a9418782a10552015c1c288a30156007c7e540578fba0564467864b0f261a6c15086a10ae6245c35287850d1e019c15482a7054a1e4413d809113ce0a741f787370eb61cfc3c785192072106c27880568f1f23041ae8bdf0f1e2a12467c2a90542007c3258251119d236e4a8926f1351233e45180ab0e6e3f2a437cb0d064a474a426c3850e6d1e4e42687930fba049c15482a1028e228c2d280ab003e00547e5479391b6192e15080931282192c350886c8eb731bc91a464b92821e4c124824d05520a84332864b12361d6a325c067012621343ee89410f26092412582a905420a9435286a30e2e252449e85ab082e233c1ae878f0c9621bc342464b9e22192c68748cf8f261a94150809300ce1f7442686a312821c5c12582a5054e0aa40ac8949127a16ac20b93370d8a23044b288cf162a2c5c2ef8b1092cb0a9c1548a4505992526049821923860b8445d49418fba0a8415480c505c2024c42690190c4e1a6c150846b0af21a8ca0e47938492092c12782a90f260a8249ec35108d61af444dc07d0da121167f392c28fbb0a9c15283f48d471bf44dd46859646259c58f429d849a279c0eb40678e8e019a0dec15f0aa224f2033c941054a0aa415081671462433c0af82a7210e1a1434e8491245a06f415f81d71136006c0338ad483af21143ee822f044634da033c29d1402019c27441bd8d0a1a8c34e82a10552421c8d590a512820a940b38a31219e0a9c12481d71292226c00d829d037a1e3a4a4cd55045e359a342c84d0ac613842718ecf05420c242a4856309b63f9c342884d11461c349618b8704a6095c7e84941907a213249ec4e91782006c5574937966211e459342cd859a30123c9c96d0f2524ce80880aa9227360c6b98add214235fa3adc1d7122608bc6b38d931cda3d543ad8f44923700f49a849139e463c747868e5f214235520ebce3d1c5e379c69090a11c8506f61178913049206f40eb81bf1a4d244e1178223030615cc0eb8d3691b70c2415048cf8f0a092473248899c321a9471142ab85562592436d2c115150da61b48367151d213615382a5061f0c3c1908325061a2c12187c30f16360c4c57f4811909a4a7a16dc2db090627ba3c9c9e704f507260e481df1a21198e5da8c2285b30b6461c8acb06da2eb2325ce551e06) (ReplayFast.packedGroup 6 0xa4c6c281650b1215fc72c4293833a03cc0198067016903ce0ce803707c63adc1c08631006612c47448603080239642dc80f303e23c5c2a982932286468478385910c0e156c3d5881514ea0c942eb4607833a180c302c03300cd0a4e1f18631033a03cc0f885531e2e100472c86031d6e12c4744860100660f9c203860481e7100472c860300960f8c75b84b11d1218040ce80370c6200cc079829307ce101c78b85530c0b3c1c2c88067022d10060ce817b07c612c430183cf009600dc75b83810066337466f81e30b124cb428c8123080245bc27b826905f63bfc1a78e7f073e2c1a301c3e309623a240ce80371d6e0e040198d85011e504472c81e3265a248c1f384071e2e3c1c2c8923d102a1e8450692428963067411c819d006e0f8c75b894f1e2e16d425881e31cb215fc6c286031e42163c40a8ff12096466a301c19d006e26ba2bfc19d15f61e7c3fe858f135e3c82258d38f033910e60f680f487c70e040ce83e303da07bc0f08d4f1e2e396402283cd249e1e743b184391e0e0fb49dd8dc688734e9c0ce43e381de06740198843047d0f3611f819c870306741c08d4f036e00cc1e68eb701ea08fa1e6c1b703ba426c78b4381833a06dc1c08eb703b63c5c1e0d09b03390e06077895d047d0bfe29c834d12790ac612f80a6854f117c98241d9807a29b2034d24f0f3a1d8c300804500da01a42368485068902f675b8d8511ea3c44338843901b2010405e4187830e3c1c20391592599072e0df90631e2d067670e82e31b8d05a619a8fca81eb210c077c3a71e4500ce07f8eb700663c7c07786710961029655483ef014a0c6418f90f1053102968c28565062e4112019c0a51cb203d40bc8eb7014a39641358eff073e3c5c07c8d4f02023c441f78eb70cf207740b480eb1b0a00cc06b8607163103d605287811cb1029600e80a50b7603d4053860f0432024c13289812599053e2cf818081eb4e6c05240ef81f2353c019816311ea07aa052cf170c7e035c0808f111b3e371a02dc1c3008a1e5202cc32303d500ce4bb80f91a9e0164783805b1e220fac01680ef0066035c0758d8501ea029479140f59a9e010413e8f071e220fac01686651e2e105c35581dd123a09ac13086510eba3bfc7448b270ece023c302836b0171029633286871e3e10e40ec891d0eba1d8c3b387b1033a0a64047839f0c063a2202dc0591e0e03e46a787431e463c5c352868d1d6e3c7c00580f51b09016602b80f91a9e0294077803301ae337c0a7805b00b204040c78e1d0afe029a0c7cfd712f2251c800414f807a053c93c81b50d5615b424c83cc829f00f40be8fef014e024c36388a322b202ac0a790fd02ba0fd2052c0eb01f2353c3a1803d0b423c8c3508eb719ba337c07793bd0066072c93881d916aa1a1c78f8f110b8205f46c28439166a0294095901d0dbe0bfc42482a704ee24f410740a5814a009c049818e83971d0c01e8f230d423adc3438f1f1e2203e46a780ef02fa00cc00c805507c6361421c81ad03b22cd4580831902d22c4a077ce590c7e03bc0e181cb1d6e0ac478b40ef80660f0407783e707023c1c9de8f1707de12c60808f108703199406b838107d63c5c3a18f10878300b401583c081df0114019866501ae01ac3b287fd01de3c5c1c089a107833c1c7f78e1c81df03bc158c6a11e4503be06b8eb714f61882019c1b705623adc0778e1d0f5a3c5c2f485ed0e861fd47888f070b3600cc07c8d4f07d603ac6c2891d0ebe1f241e084b11bca3ed495047ad81f2173415880ef014e387406b8d4f020215fa3a1c69f1e4503be00e80ef0c7f03e46a740ef8c7e3c5c33280d70e863c1c1c080ef1cb11d0e3a182b10cca035c7eb83e70c0e03ac6c246079d6e06dc30280291b8d03be31f8f1705623adc3d680ef1e46361434686068f5b00b431f8f1707da1d0c1588eb7036e199406b86ab0c0a09b46c247438c7e0ac475b866501ae1c0c72c839f1dfe040413586aa8e073c5c1c093a71e0d18fe1588eb7036e035c2f6894f03ca4ef46a78e591e0e01140168f230d0e1a7c78f8f1127c60fac81246219e3e1a1c791460780163c7a302c2992452247205ec0690eba1d8c7f887670ff61ec491b80bd0c7e0a6472c836b0c07097477f457f80563c443328f170d560fbc2c98e5d0afd160e0e082f3152515fe1308e5889cf1c0c3a08713054a16943d644cd85a647e224dc0c5192111660a38584889f139c3a143b39e1a3af46c48f1d1e4e002c6aa42d38186062430386250c06182431086050afe160c2bb856f020232347f38a7305a60ecc8558561194e088c67243b391aa139c12b873d0dba1c4c2b0842a85a7139430184cd0a5e44fa061d1830766030c30286030c0e113c2a482d310890ece3028607018615245f6857f0aee15bc1d9846b0589030e30386250c0618842b780c3220227243048459021e03fc46a8aa688b3181c3048605075e26246508fe68187460c22c85830c42180c30286070ade1894304849b17da030c37383af044629ca22cc5830c42180c30286070ade1894304849b17da030c66b85388187030c0518194889f1164227845481871efc0618194893715242a5849b0f7e272465646859c6e3c541118e9c8907015c241809d003a189c43644838f060072150c2a10d0a25a42418b2a9217242c6bd49879fba4e6c78d82e71b89))) (q (q (ReplayFast.packedGroup 6 0x11e6c2805b1e3e01c4054803300463c8c023878f1d6e18e43a686650d0e3c5c8b0826b1cb1011e3478161101100a602d8f1f0052096c75b40298066055477f8023073e0f62011c0dd1b0a00a475b80e901de08e4744808f004603646a7805b1e3e011c78b80bd1e461a34026803319ba337c25084a5242e10dc22583e71e0e16440798e5900922bec3ce876d01821f640a285b725fa488c40a82910bb64bc416640f38b8a16243ad91130d1103be01180291d6e03746c280d91a9e016c78f80e9008e3c5c05e8f230d1a0134019828105120a1441681e31cb22bec3cf87fd094a301c1f388910ac903a6014802300b63c7c66e8cdf014e183c049844701d24aec10c40e980b63c7c0148eb701ba361401180a70126111c70e80d91a9e02f4791868d0066337466f84a507ce104420385391e2e3c1c6e381d110d21c2444740dd8066016c78f80bd00463c8c34691b8817b0a9c011c04d00523adc3c7805b1e3e00cc66e8cdf1e22037406f8d851a9e024401a826f1dfe008c0b3815f228603a430592210a2a099c32f845108a6194c33080a703e23c5c209841f0b5e1dec55c402380523adc788804d00460a44243847f1809008e02d8f1f00523adc78880dd1b0a09bc01140a584ce029a011c0291d6e3c4479180dd1b0a1e3c06f8d4f079e012c026805b1e3e00cc66e8cdf1dfe0e7c05286871e2e076c329922d05b605143fc826704da0f9c0538e5905e616dc2ea8fd50f361e7c3dc87fd06ea159419a88270045029645b84510a721cac3a6404d8052016c78f8033016a01341338067014d01360148eb7016a059402d8f1f0066337466f8d8501b203746a78f11006a1cd479185370d1a0e9495d8011127a22ba014c0ef014a396402d8f1f0066093c744804d1a9e01140e383cd108606740f7803b1e2e16dc5368d851f7a371c3ce8029026e1d8c03683e707da03ca035c16703d5013602d8f1f00d63c8c1e680bd1e22016c78f824f1d12029472c80331086096412d81b703da07cc77f8d851c3a3c5c1798049011e164c2db819f0f3a1e7c3b687fd01ea11cc243848508fe03042ed88a11e4201340bc8661054a2ef2026c03526060c047e886bd02f241649e590af0b5613cc0268413010d05e639b8af681eb3c5c2c98e89011e39640248eff05e6016c78f91e71d262aa41f4846d11424c0c1808f0701823c840a285ab0d7a416439b8ab8817b017c0528e5904fa016c78f803308be096c05e856101ce3614421894b0ee21dcc0f68f17100e20d470e867b23ce383c0d440bd847e387402d8f1f049e3a24019869104b6361405e80f50116468478381cb120d03d620884071e2e251478340bd9c3a06dc97e8789030d029602d82551e3d01ae3478f2280b700cc0ce806b017a016c052819280b702f4035819d0066016c052c1e101e9016e02d80a51d6d016e05e806b00b6067431885a30d55029602d8f110ce202f41c0819d006625c40f181e50346353c0528f16817b016c78883811cb205e475b86710326065c6a78599228202f402d8f111cb205e475b867103260e040cb8d4f0b320e6c035819d0c6200cc1318e8924d21c6c14988f70aa216cc2fa4293807623ca05ec1971a9e39640bc819300b63c4475b8671070236148ea88ef0c02000c05e8e88832f39640bc8eb700d6067401b894f1e2e065c2bf8d84840b0e7c2c1419780d618140ce41939d6e01ac02d8f11033a00cc06e80671b0905e6035803301ea01ac0ce819302f2353c02d8f1103de3dbc381419382f2353c02d8f110702036c6c2824d1b8e3a240148069826e01a20bcc06b033a00cc21c40f39fae3c1a035c05b1e220e040ce823f04723adc744867100d6361406e922e80d7067411f8eb704723a24300805b1e2219c401d83810c6200cc0358d4f01e63c5c35585b502f2078c72c855b22fa1eac40a87bb052e29d47bd832508da15920bcd35d02ce2022079c19d03e20f02035c19d047e3adc11c8e8900b63c44338838101be484414b8003000a1ebc3d587610ab601ac72c83ef02f23c5a02dc19d07c63adc0798d4f00b603646c28193032e39640f282691e2e3bfc1cf8293047229d474487af0f56180440c87a10b1e081479083351cfe068c8604293833a03cc6a783e31d6e016c06c86051b09065e0798d4f07c63adc02d80d91b0a0674019806707c63adc0798d4f032e067402d803b01b23614149845f02f618c40198239080212c42908665260a17d43098898896303cc6a783e31d6e016c06c8d850802067411c8e890c020a4c22f838100660a441a28437260a02440aa86190bea3e5c24e440187c6065c318819d047209ca0c9c0f31a9e0f8c75b84011cb24f8c3cb87c9033a371c01d81931fde3fac78b8f07200a3c82200c19d0076231c790840105260e049908dc71fde2c542598f06880303cc6a783e31d6e016c06c8d8504d2450202dc0f31a9e117c1c0803300b64c144b78dc7026e13a40ac840080b70a4c02d803307b1016e1f1819d0c6212c402d855289630674258805b83ca39640798d4f07c63adc9138f071b8e00b409b805a89630f8c75b839f1dfe03cc6a78381033a00cc78b81fd04d236140058f0714d63a2404793a7242110062cb894c852702d40ce803300ce0f8c75b816501e6353c0198d8501b223d427440f387c63adc0ce8033006e03cc05a894f1e2e) (ReplayFast.packedGroup 6 0x5ec87186d108c220e447641cb8d261a540cf41c59d6634ec1f58eb083871b0435d82d6838305ac61888e1185906f621d8e0707de0d544c241ab8432029a0cfcf0d1aaa0fac78a419d816a075423e8bb0832f02d473b419386ba0e820c4c0b5160a0c9457f4187816a0c3a0c2c1371b61060e0888db082bb05741b1836b064a2fca0aec36b030a060c06b815c830b01e43bb4183816a0d7c39b82010dfa1ddc1b58367028a2f2c4e788eb06ba0a14474847d099e05c4401880d0f521dcc119823101ce185c0c1818500be16cc5a18057280905766fb8079139e0c8c0b18a7e827b002c0b240b5816a04f40ae80aa827b04f40c492c082cb061c077c0ef02ca388a077c0ef0869061e75e80ef1dc903d625c889503be03d20b6c16d002105e627c84c31b1905b678e86671e4d02d609e80b51fba50d20b2c22b002104f605a813d141e04f40b2818912350596151813d016a1e0c09e8a0f016904f605a83a7027a219480c80fc827b0e9c05a918313923f742b782190263136417380f281fb029c56c8ca5127903ce07980111b4e08846d840f581ea087c6a040f5844e08b469640f38e9220da077c22d07e503a609781ab060a1b7c2c240dd9e1e3a5c1118e30809b416402640c190de2f3a05ec123004d02ee4c483ae81733ba405c8d9905aa383205cc2e91b7502de2b685791135022e68f82071cc9016e17182df1c31013631e9110800316dc3c68755000243ba005c0431c0a406494d805b00161abc329804c80df0bfc16b400b8016016c70290192536124c026c09b2575002e70290190086002c04588cd253606245038d2b00de169416b8349069a013434182790892016c29c404d9c0a031401e804d082e0aac150801b126e0082037ce0520321824836806f04ca19340c0917e80df381430490190dfa010c005817f25361abc055834904f211242278538809b013478a40439c0a406430486fd0d021a54005808b2536368452d834904f2228c0a789ed16fe01bc2549125258634ac06382a08017022c702860902fe002c2ce85c10b0a010c35e88a28017381412f82610d5e02dc05c800b076502e615784991269002e70282610d5e02dc12f800b011b0b74704400b845238bc6908e3d1c8a002c6b8408b9c0a022c34a808d03f202de07e896c811b38143048da10346069c0468571058a120c00f408b9c0a18246d091f101160984357814f1145022e8f88da11c0a1824045808d83021b0a045ccbb090625b2037c64d16fe1f04692405b87523392026cf8d1db1010e4978da0804305b40b380210e8a06f2014c37f132d0086843816709d2057c010829d054a4b0436283d911b6006c4db89c112c22664945877f0bba23148d58942804300841ec801b02be1544014402182be3e9432886b700ae0082019cf130bf6352c7898e5500863aca011d40718110046008802300663c8c3a58167008f15ac1ec4029939e2aec4b0401180523c8c1d280330046059427483a7016a0044053803b1b8e04dc6a7858914da09c2008c05b1e3e00a405a82671b0a3c8c1d28eff074e3adc1cd80330046098472c81c105e61d647f887ab05321994008803b018900a6011803300de00a44a98159186500a60378023006600a44ad815909d20cc44e540298052011c75b828700de3c8c011805b1e3e00cc19184e906ee1a343298f1102b20132037c05b1e3e3c8c019814502e201bc77f87310052011c75b87930b661a1c78b802307b209bc13582651b0a3964744808f01160bbc57d83990f2e1e7c19a87a30ffa08242b383190745022e02d8f1f00de3bfc1378d8504ca3a240478029008e3adc01980231e460f641358e59009209fc0cc879d0eda02ec21b81451b8e05c434686871e223c5c6cf8d4f0116258c4c7808308c611a2045c13b00b63c7c3268265014e09ac0118033070a022c27883e5060e4ae441386731285022e09e805b1e3e337466f868905ee1b7c77681e71c8101be019814502e2011c75b8023073e0aa2023c0290046016c78f80331086096477f824f008e05140b8814507b201bc85793651315011e02d8f1f0066096c6c2824f1d12023c12a8e590092210c0db802301721dac3aa81308053008c02d8f1f0066011c0a280291d6e096412d8255049e3bfc6c28e591d12012404780b90ed61da43aa87a3102645b42b481a105de0d849634029808e056401481b71e4602f402d8f1f01823c5c666808b1a9e070c0e78e5904363872045cf21004600cc0458ddd1e0e023405b8942818300cc0e881dd038a030205ec05b017a3c7a060cd4f1cb2162470e404780523c8c02d8f1f008e02f634786871d6e076c78b4047806605c4014802300b63c7c02383d90b660a3475b8259049e3bfc037c73711b5011e02d8f1f0066011c7888661021d011e02d8f1f00664d4a014c05b1e3e3c8c0148f110d1a3374762874c805300cc01481711e46016c78f845f008e0654404810f117e19849f34047806600a40b88f230046016c78f86871e2e011c054903325f23c1c4a1899b07d225544d589b123ea3fcc03789ac808f016c78f8f230d0e3c5c332803302e204d401183e7008e02f44b7862f010646146a740bd87ce04d40118033243e020c6a7918500f201364ac846312ad011e0b890510bb100a6791805b1e3e01c4014804d008e3c44346874c809b016c78f8cdd2505)) (q (ReplayFast.packedGroup 6 0x2dc4cb86fd032226441c28351057a17e42748127002a1f8c2f486b3085506461d48191062e13a20c8c0b7132e21ac01489cd008e1c744e7827d139605644af903f10023db44a184a925722844193803d093502de4358029139a1c744e789cb0bf213a40ac8f3112bd011e02380b713220c341d440b7816e064c4cb8191005227341d488d7224e273a0c9c029139a272c1d490a302b2273c1d0895e816f0d741d440298c06199405b89cb0c0a20047dc8233032605644af89910752419c014423393961994302880d0f8602dc1d4828714de0ea40ac895f06ce2644857832112e5064e33280b702b2257c0c9823311c6265a119c14307520d8c4e589bf0a7a1df47964193939a0ea414690af12e502de4e782a91396273443583a90bf213a40ac895f0a76250c5b684c50d9e064c06580b7137e08cc4c8453b9396273c2fc84e902b2257c154853b24a613ec7c38997132241b496080b70b4a11aa302c545137d11be23789f3100243e2301c4e90bf30c8c1d4401780ae40ea006c17d001a005c02a86388bb73a0c74283eb07d234bc743894f0d26176a2fac5150825176e07d80a6816b02d446045d9816a2042011c0b50045011e05a80468baf02d49f34379816a0de22eac0b525490b6605a82d8885702d421543d9816a0f62166c0b50599171605a86628b3302d496c4597816a18321fac0b507e9164e05a92608b2302d444e458f816a26922c1c0b50fc915fe05a8aac818302d4060456f816a33b22b4c0b52379159e05a8ce08acb02d444644d7816a135a2abc0b51869154e05a8ce68a3b02d45a6451b816a22ca28bc0b50f9d139e05a8ab8897302d457b44b3816a23a2258c0b52225128e05a8640892702d49c64491816a278a241c0b527f911a605a929088c702d47cc4453816a2c5a228c0b5113d113e05a88fe889702d447c4449816a210a0b8c0b502e1110605a8880887302d443e4435816a21fa20fc0b5175d104605a88d8880302d460543f3816a30021f2c0b515810f8e05a8c08879b02d45d143c1816a301a1d9c0b518090ebe05a88f0875302d44d343a7816a304a1d2c0b518290e8e05a8a3e873702d45894399816a2b0a1c0c0b517490dd605a8c0e86d702d460e4355816a29021a6c0b5174d0d2605a8c16861f02d460d4307816a2a0a182c0b516350c0605a8b1c85ff02d451e42fd816a291a177c0b514850b6e05a8a1685ab02d452442c5816a2f5a15ac0b514510aae05a8bd2855302d43a642a7816a240a151c0b515950a8605a8ac6853302d45524297816a2b12149c0b5159909fe05a89d884e302d41cc426f816a30a2135c0b51759087605a8c20818f02d46114097816a2ea2010c65300ae246405a849104d61a4c3408b87018e008404b939903821a5c7d282b90ac6145c8d68067087611e4474801b147a018c57783551a2e0874697426d830202aa135c74700ae1fba021c693008506f60de84170381091e04181c0846344040e0420191561a644c241e3890a2e420e8ceaf0e623af20e0c1c103c6074410041c1828e1c740e0421b80e202a47a781e7815a18e20efc0710dad07460f1830d03c607441928bb283ab091c27341d183a207060e0821b188507460f1826b03a244a40ea823104de09b20e8d12903aa077c0f381d1274218c489481e303be30c423d8545100e20c49d5801c83a344a40ea81e303be1bdc9e181d108de09c45698bdd06c627940b18a5484e344a40ef81d503cf078c03c816303cd09be0ea86f704e22b4c13789b484e31bdc0ea81e303be1994282827112aa288c1488a03100e20c433290af270e17e482f427180f2077a136c26d03bd09be059826e846307540ef826d03aa078c0ef866502c608c44aa8a2305222b4c3888fb08463077c03c86f7136a08c437181df0a762d7c137d3c303a109b64ed807914a908c69728c3a83ab0cec056815902b615340ef86650a3608c40e884a303aa24fc87c88010fc209b466b8441275909b619d883302b609b44ca41d583c60a44332815b0a36128c118833b072a1bdc9f581d51d8109b61ab81e283ab078c148866502b6146c251823106761b8c9d6888304b639cc759833903a909ae09a82b483270a1c0c9423388f61472118c1df136645ac0e841c18462070410d8ad317ba08cc0ef91910a7a30c2119c21b03c607045ee835704622b4c00d816b1882422c4da41c183c607040ef81670569070611881e30aa20702118c1e302b20ad2035c01b00d5087e2a485611251086e19281e3816a2ff40f181592835078e05a8abf03c6077c03c8bfc83c702d40b38a3b06562ff20e0c1e3064a07045694207866207aa0e0c1c104030c9462041c1816a1c6c0ae81df0e9a41b496085a504020704618847b0a3a2ecc1c293968403051c192830d056a26d45d982910e6602dc1d08c3b06ba21ea0f1d0a3064a078a0f3c33113b5078e0ef8c4303ce2b4c0f1820102c626d2100c2011002287c423903f015a18c45d9915506422c92100c4cf1861079e0ac81e3816a3eb20efc0b517f20c9461f41dd8152155a0e0c14500f2084c0e041db85fa3cca0eac15b02b20cec056883317b6265451582911e9d074605a8bf7064a30da0e7c0b502e20e4405a8171039e16b436e8511120213f40e882391fd605ec05a86cd10f6188c3a641d18a9e451496a833a839f3fac097854f0b5a) (q (ReplayFast.packedGroup 6 0x4e9c01e80691176025453680c50002005400581d7057e036c3c2805700de158425090ab014b1984154406f807a01a4062800b061101b61c493a1049e4d92034c0ff0001019e6cb8ded00d2377a017c0570001002e2d380058002015c2664001800a00042d384cd055e4a8c8c1800b0e1e3f3a001c4190381000600280010006126c2ce86128007000400281cb038212649da80e3234e0e8493b813c800300041d080050b3a0054001800500ce00bc6608cbf0dcd019e0028c7518ee1b9a017c0df19b2335c3734003802a00143498ebd1e2a037c6aa4001802a001401780330002000c0028dfd05a647e42d28ebb05da36c2019c59d0d2a1332017d1830009000e34c8002800b00bc019806714d60012033c033005e019a002c0a51ce2242c0478d3b008205dc077803300de168c08280f5014a34ec02080ef1d6200b4019806f0b4600140c2806c820b34ec758802d075a3ad43ae875f0e9e1f240c1882081df4e9c01940a5806601bc2d1802f002a00040ec893512160364052406f80de00cc0778117274e3ad47258011020a42847584117a73600ca077c011020a00cc017801501b2242c0ec939b000101be019802f14d500ce019802f002a004439180a7126a01bc1448281045603640008d6b04ce233c2fd825f1bbe0114933871b01de1a7c051c561055101be3108dfc806700bc00a83b900de00440198ad9194a1c8c05380fd01be099c6fe856b1d72097c2fd840f1c960d142338203064e3ac2037c64b00674e9c037402f805e04040198fd700df4e6c1d0402f820200bc003816b092601bc1ed92db055101be017816300de07ac04e80a30a5e045c35183ba822f0044082813701e5028e56c80a70dae1a8c29c406f820200bc00880070f1e028c0b5856b0af616ec2f585d7092619b4247939b15b21d5a017c101005e01bc35686ab0bda028a037c117014e024c6528ad9005e04043c7860f04322d54326809b00de0e842f382b30ead01be03785ab0ef5045e0178101274e038a082cd3b044234ba071c3a1234e24ea017c101038200cc7eb802f033d00ce0e087230c9600cc1f793bd093d00ce391801109d20712017c6650382028c0db80d700221e3c309869f0d0e17a42f181c50cda08ac11085db005e00cc7818f091c2e17ec0f28e53040a475477d82631afd00ce00883eb19b2335c32581e5006610dc1dd402f845606dc68b81e501d606fa000c001005d02960088723044229ac697400181ae0e840008c7518ee355434c80110e46088401d8d2f01261a8c39a40018502035c1d080d9000e000434c80110456029403382b0814b242c5358d6a805f001c14482850b2215841d04003802a3af46aa813d01b2019c6c44001814a040405286a500061a6405380110002329424f872301fa2b6449a821706962ee40e0853b07da08ac7584001814a1a943468699000615840088665005e348c6a68d171aa216dc2fd800101c620ac082402f802200bc75a8e571e32386c9f1900d0bdd00be008802f1cb63f146ef402f8022011414a802f1c3d000e05285610005001669d82011d69000e01d80a50d32004434686a50cca29ac1ec83e707fe000c7258e5b1cae391c4fd8221102a206c6d187a10ec6498c00293ba8007000c75a8eb90b1a482a001c01501b2045c2ff8002822f005406c8e871d1635d453682948007011411081171e32360c9f1890f0fd6156c290879700061d743d1806d251e04d41b280b51df9045e110811687ff34ec6918d4d1a5e163411087bc87b307047eb849d07520f6421b85fb07fe0d1469d8d2f138e1eec110917c852b17ec2c6875102e9029602b80a50742028c0fc8fd711ba007208bc58d022d029602b83a1002a0ee401e8091014a460c0bd85af0d563f5c4bc85110836401c279810d1f9e1af432340a580ae00541dc81f90c7e029435541bf9a4635446a5861b1a1100be0df8671005e00043d78db10cea149419282948ce316dc0df91c48cd3059c1fa466388fe11cc594464185521bdc38b463f90b2219a317c6890fe5180e34c85610c06458a310c2e31b61186670c82e31b85180e951870f2661028e07c80ff0c0600740518621014e324446a8fe7028e1862310c9270c2704041d040a381fe180c00e80a30c424ebc309462182fe182430cc10107421ca415792a307ba22e49984613803a027407e8ad902d603ac08086058c0e0aa410b8ca515b21aac329834a8c07007449d86030c0a03f4306c01d127618146528ad9013a05ac0758101042e181c154868706964db441492951145181e1c6906f17164a0c6e746058d2615762ce855c8c07029c64888d50d26167437345f989c61b1c7fe456b8ad619dc3348eb88ad73acc3358f128a771c8c24f83ed1c2d13a6325822b07d6385a24dc4cd003908061f68eb08187169c00e80c323f1072e0e5820087b3354478483ed1e310ea66918e5307da395a1d0c417130a07021c2c16709ad0de67b688030fb60de21c1d06d13f20aa21bcc4750bbe0edc362873a857b3f7438b428794e633ac19c8cd6802b0f641928014846701d40e04193a61607020c8c3db038102de0a3871c808f14540e040298706070200ac3a9002a059c2b540159396011c4af8029139e00547988996802b0de400a88e28053005401489d31399011e2fc815909d1005601489cd10d60ea40238eeb0e3a) (ReplayFast.packedGroup 6 0x7047eb803a80d31124019801305a601a4342870f0e161a6c99892a3021e00d445d8469012a02ec39a410f94160374000810f014b343c0e083ed1a66088c714406985a6282c00981ed037e16a468781c11fae133434d8f4b07da3d0201dc069000100ce01d869d020613342d380330892029425284a107b6190c0b8916b09ad029634e8103099a16942d4801f09ba1584051d06d00bb0b1c16b403b80764e9c081803b007a22ec04a819500ae15843f880a510a100ee0ca8561020600ec0ca805711ca0aa43f883db08921bdc32a84ab0e2e05c432185e5029e02aa01dc10300ba00ec051854d0dee1cd2051c0570146065638c8fdd0611063e74b8f47044e3c3a016c85b0f09004e009802d031e015c0ca418f80260704016801508da11e40b381c50042063a0e2c16700260704016801508f212141e0820718ad00b607d800100ae004c0e0816b005a06a423a835d078100b623b848106ba0eca005c001001620bc01683eb044e3a5206fc4db09ca20ea009c01301bd06fe42d93a7082d043e8fc8a0b2261004e06b845f00ae004c087855102ce1454528815f033e16640df8af518ae31b41b98c5e837f035c087855102ce12f40cfc47f08e6063e6248a5901b70cc41f9401381ae117c0df801308be067c06b818f07b6015c06d8a6d03b2096c12b80d3006a1e9c39b87912222139a0dfc057037e1122009c45f033e035c02b8449002606fe4bf83db003e13342ce85a7082e01ec1e78cb51175004e243847f08be035c0c783db003e004c06d81d9079e095c000939d0b1e1cdc1ac8be081b7245c2a580d708be115c15f853701b61cd401a81d6833f09341278fa0831f0f6c2a58449033e07b40f7818f09c640e20cfc44903da07bc20b41998d4a1284126824f2655063624581c0830b178c2f482b912d50426107810881cb142c3bc84b680cb02cc84880650fd20e7c3b980e4830700843a28c60810f154428d801b191d00de0258037010a07c404392212732122c1ed85f512f23f3c384804b006e02140f881ed2442021c2459183004214bc2a4855125a60c740f583230b3105de31e84ca82eb2a245438079165d05361888096826f015c9e041178a320702084c2d3014d04160a68ef1039a346a077c5bf0b76116a076c3ed07d6127c34f864a81c70aa40b240bf8c961c8c1f581c1082e1794861408f87d601be6ff822d1bfe08a4716402f805e3d1a034cd33044e00ba033c41703821f2c017822f017d00be4458f3e805b358c1f58f4280170fbc1f48d59044e34c2004c36106da0c1a002cecb07da3b4a000c02f0002002c004885b0742040c016803b14da22ec04a90ab02ce001422481e10ac235544a0813702da07aa002c0090b520012016c00b0002002442d83a10d2200b42d489ea805b0004005800910b60e84081825904b6093c22481e1036e0044489802d1a9234bc6918d4d0bfe023c024922b0f2e1e8c3e48209066a1c044138d531a1a1ba41e18617109d00b6004802d1391011604a8446805b000412780090016216c1d081030892078412d8011122601042d6802d00120004005885b0742040c224898703c206dc3cb875f02ea0ea49dd8da2805b00444c387c9005a3c2c1738940805b428430f882080130004004825500020024127800b1bb201a4345806f0022075c3ba804500ce0eb401680ed0f0a040c248825b01c606dc15f82590ae2167c3c882f303321e5c3d180ef1bda17fc04782090ea60cd419f8109058e382a077c22505ca3a32076c0010012093c034868b00de075c005801100ce0fac0e080ff089217ac071c0010012093c345806f03ae005412d82bf01b61e140378917002616ec33687151d8a028a037c59d13d501a6000800b0209019e70b82251d050026033800104920022033c001001604140338d1705c63432033c00100d200240058057089207a4126806701c6326c64c8d97243a01bc05540e3889207a41268067114602ac1718c89190e01be35e817f127a085c33f821f0949019e00a80670aba0042033c6150c32036c6b58d87031a35fc1018d7280130024071806f00ce13342d288c305da3c92004c0e300de019c005800101da3524697859b0c0203bc1d08d4d020616d400f84dd099a16946a98117094609441298d470e6e3424164808f1a8a1c041788008822f038c000800b01de04161d0810303f6112207ac59d099903b607180ed00160e84077c59d000903b6071806f00ce002c26685a501da37041768f0a81db019c0718001020601bc26685a509ba007c07691ef058e213449640ed806603b40e083ed1b8903b60378001020600cc6e6870b0ac2180c2708519055244240b840e380ce004411282e31b4d019e70f800b1c2e019c07180011a2e03b43c2849103d21dd40db804524621e743b180ef07ce388c083800081df4eec6cb40ed8022218c24487c71ad63fc4076825308921dd40db924e81c7002c70b8067002216546f68d1700020e842b9845f02060fb42da86670892482c0db8ddf13f620543d087fb1112040c30084a304a60944554863b057e1e441b78a7c80cf002c70b8d17000201bc03383a11c36040c2da8449099a06dc2d28e211b2e1ba48c9406780ce00cc70c4067805a038c6b580ed04a611240db806681c7036c06fc0ff002901be00580010d3a1a5c1d0404d8b020aa4420804c8017))))) (q (q (q (ReplayFast.packedGroup 6 0x14441fd85f3092613dc3698173007e05ec1af872f08c60be42a8810d004e4bd4056815501d6005402180670522067c00f40678a3614742a98e4f0add01762d784fd0be6124c7af803f02f61b1c26b405b807600cc0028fef03fa068c26b404380b2159a01dc03f0b5e3fd401bc00102c100ce00289791fae14440bd8001027e2214017c12303b9004e2498cfa800b001400989791fae020c4ea40138026005e9a788a2802700040028039206601cc0a381dd095e04ec23083fd0816101c041807f02ce131426086cd002e15dc06580130552124c94b862f0586118c1f84013802a059c3228019033a0c8419280128033016c6cd82dd1b85005e00284c50d9a00e481984c1028e0064000807303ba12bc09d846102ce218416192c10c6e005a016c17508fa2a2200cc001000a00e4819807303ba12bc09d846107fa102c203808300fe059c6ee86250c5a0ae44e29331048608f443086cd0e1e0b0c1d887370c5e170c31e81b90b65005e2498177055100160168039002e0f442d583cb07fa102c0a38005000201c400c8075004e000438b8f850ae20b5c08582c324120bec0b08904803300b401c801707a216ac0198f850ae2001486f801900b9005e01680051bba00e4019802f0b5643dc25f89f107fa005c86f8019006e02ac7e590110dfa0aec2c9403780321b3425480010a9235f40558fcb20221b9417b83f0802f0004038814700ea009c00b803701560a942548001021613dc021941920d6408c01d40438d9a000416182fb007705840fb4037802e051c01384a9000205c409487f90c9e00dc960887b21b206ca01bc14700021c2401b82a90962118c3708211218100de15686ab014e0994728402f806600b400287171f0a3f3c01791468067000400e402f803225f2016d33f080e00044e28625000a051c451870f1172135c28884a9120200b404083f4805b44940b84005800209147eb85af007200144e18fd707fa00e42d7921712f217cc0bd8ddd0002002c7f78075005a1bf4384912502e2073c0ee90c10ff100b600b86cd0b12000411c817b0e2a3d7c0ee802d02be00dc13a860b0eae197c2c2402d847214440bd8171039e193c3fc90c106a60e3c15485c30d55005e2a7854902e1002e9908978800b02047fa4001800a0004005896c80272cf42388b34800b004c0028017005a1c24098402d800a004c15e80a6802f004c01780058002002c503800b000200d445d8013005a1ad4000c013002e00cc01d8043000213342ce85a70ac20012000c0430066004c46987090076005c0058549014e2b640b380010abe158449e89e100de02fc002859f08d6135a021c03300260594019801314ae005c021403b8066005c009803b1c0a283c0b280438dfa1c4c2d284cc807700cc00b800b002600ec02184cd0b3a169c00284a11b7e13845c582a8808700ec019801315b2029c65280430c224aea021c0330026029c0498ca515b200ec7c286fd002e002c02192bb13c200142238dbf09c22634071404385523f341c6814f230100ee019801300761bec38581aa807700cc00b801301fa03d401980170016004c80c8c9111aa1cd401e81bd094a12846df82a90a3212ac0b840338066460c7ee801309b2000417580f28067024c35191830579007e6d982cf1d51005e0098017003e00be38a86fb0dfa08641be401f805e007c00b80010016004c535835b06ba2174162402f803e005c4c1401f802e002c00988d315b2329438480fd13c2004c00b8723000201bc07681c10e8e029c4698709194a2b640058217258612341ed8f8b255e05c200bd1830c4e005c0108747213e1524005801f235623b436880a2802f00041ae91830016004c09e86930d32005c21d80c5007a001200bc0150bb2067420b91f32545002e0059183002e002c009859d0086126a00bc00b020203e400b82af254600f42d38729159e13ac1ed83dd028e14443368f5f200e477c5f6401781f2040400580132306001620b81c10002001400b802f07d634fc1148d1a805f2a847664005882e0704000802f00660fbc54e800480672a7c000402f87d20fb4687400b807600cc0e08013020203e404e800100ce4e9c0058d0f000a08b4017400b8026070403393a712ea002a033c64b0e460fbc24f403b80660704009810101f200049de939b0c96023c39140338066004c9cd809d01d604040b58ad9014e03f40b286070bae1832019c16b0026040407c80eb013a105c9d38ad9014e03f43028164805b324446a8f5f0e16381200bce3104523b4a009c0ff005a024c35180170e2e21b403480010026112445d8a6b007a00cc03386a10926092c126803b042e260407792c3193a08bc67b403b903a24f406f8bf0806700b404988bb007a1a8c00b871710da00cc40e892503324b248e14033805a024c00b886d0496092453584490d461c5c034817f042e0d4435e81070cfe07ea00bc02d00d2005c80c85a520da00ec0818561006501a607d896c807700b400b85a70c12282c00980011a1e105c0e080ff002a018c019855102ce057c1ae851a806700b40bf80932032005c2b885a50d46092c1a8856d085601b4496402d802600cc034805701f600b41698a0b0936030c2d48094805b01a407d803300261e14016803b031d025600080dd082e0292034c4490066004c0348785005a063c0f6803b837e) (ReplayFast.packedGroup 6 0x43634180a6808b00ec0228057021a0acc09b80df011e051c15e410d828e04dc061803b008a015c0cc845d0a6e058406f808f021a4d34096813f92ce04fa096c17121ba065a086c137018600ec0228057033211742d385ab22ad01662628967204613dc35c8584808b011494e8275001604dc07180df03fe002c05392a300b202d626283f480b3002c03880a70c2a042402081c908be0ed402c854f0a9a152c0b14059a54612a401e803b026e023c38688b9035e408c0d8810d101605c2022c147001604dc04780df014e4a8c0208045057602d2022c0a720d21c3c5ac4041801604dc04780590082029c951829b20d1010602b816103920d7c020803b0e6e039c02282b3018200249d68188808b0d7c020803b00ae066413d817d0571010602c835f0016072401d8041014e1a0c95180450332001c254854b0a6101661af800b0076081c09680a70b4e1a0c28492a3008a06648da805904b7152c33688d0825b081c1af81c9007601060b0805704b6066433081470e6e03047bc8157025a0772015cdf91a723a846bc8e49005601043384207840e0ad40a3803b00ae06641af82b9807a0ae401d813701be023c15ec171057700bc09f42b980ae0acc43842b5801604dc04780a7254641a43878df905d236b214fc3690ba9072609b80e301be002c14f81c88567034c0cc429f82fa0a7c129825105663de400681dc85670a7c09b808f01be030c01d825504a6015c0be819908ba14dc01e8171101604fa14fc13701c6037c0058104826f04dc01d4163951205d429e855910061f6c0b1842d166a2f2459b413785560a7c0d482b3055e489c1568629026e0ad4069906909be455c75f42b5898a05c2159c29f03390ac60a7865b00d10abe2d582ad807a0f22155c03d01f50a7e01e829d81f60f242d5939e825316ac1e4410d825204347bc838b21810a562268198848f153c123428b81d6009a144c38901cd0a1695d80e68503016c01342478a9205c211fc04f010908de11b8026847708bc0cc8d0e846f259424383570765089611280e6845f009c4b28473067908b6055823f1b5d000e03f80bb000508ae0c893d680531d1c0144229808e06440dc422786fe039a010c021004d08961c58a788447082c07341d9822e091c09f4125824a0762080c10101cd088604184c28307011c0af81f70036158c5738213030500be092802e843f01fc07a421b807a1e2a10cc90d0a7213bc2a48217827e05c2108c9510d52009a104c48707660c94629420786be0ce439b80e6840b08ec0f88202817f02fc013409f806a049c3638085013d080e18e82018d56009a0fec195032203c404284570a6621e20f3c15b015201c40f38baa83f720f401341f78e8a00a2073c1f7058a0cac073402980b600a2079c0f3000a03d20fbc32301cd07b60c8818d19c50716371854d0fa100e601c80fa8113013c04440e783da039c0b381c481cf07b40fd80e703de05640fb41ef800a4ae2073c0e703de07f41908b0b048e2d8c17385de81cf05647b6880d0ee6017c0f7806d03fa01e423e8c19048e039c54041fb83da07bc18681fb064a2e720c2c185004d07ee10081fb03fa4e2c08b82e716c508060fd81fd024e177c08b813e83fb05645f18079156507ee0938159261e07de5f48079156907be2a881590b2d0076000801c83db28dc19282b483d7041c367871883d3144c9c541e58322116c0f0c653004d076604084f683af0f4c86b819081cf0a2c07340b7816e009a0e7c057004d0736075819101e5072e1568026838b071451983230555071687f8159156d07060c8845a837f14f49d241bd8002086a0dcc0f525e603ba0d5c19108ad035e06b93348113035c04441a981ae1bfa0cec0d711bd021606b80848333035c25040d581ae03520cac0d7125505c606b8170802b0a7c00a416b82d6005204fc09f0029056e0ad801481d34c0c074418f80020e0a0bdc17f115105de49988a282e700042124165800208da0b1c53d0f69053e000887a827b0004358413b8906232a098c0010c6d048e000897a821f000449041078002162a081c0fd0539040600088e681ff00046db40fd80020ae2044c3e7011103ee1f383ca81f30f9c2fb40f588360702079c413038103be20a81c081db0f1c0e040eb891a0702071c4050381037e20381c081bb10240e040cb87fa0702062c3fb0381030e1fc81c0817f17b40e0407b80f6070205dc5e5038102962f081c081470f140e0409d8bce070204ac5eb0381024e20681c0811f100c0e040838a220702040c3df038101fe1ee81c080ef0004393407586e223ea039caa3053101be00080ca803b00740b8404382c60052013c0270086059c2c8405987c22852019c00111c5009e02c806f0e8200cc01381ea80df01bc38986f700b101be03780598b660162037c06f000227b48e189090c5a06048c18da080df051c00086f700ee21ec32e806880db000401d406980021ac448440678256506202ec4e5259d016e24a81c0807f1b142954033800200cc01dc01d002900ce1bb85b30b2206a419280d70dee051462b84cf10023ee40198bef20ce3eac55493c31f6d00ce000837e804f1cfc09a8042803f0004548400b800a05ec7eb805b00163fbc2f681e50bca00044bc86cd0b1616bc2c284fd10f608e4019803b00ba17cc2498f5f0c16433413989791fae)) (q (ReplayFast.packedGroup 6 0x15c0138161002a005c005808b00b202242398487166502260048041002e015c013803d012602240248015092e08d413d83d1010603d427982a9072e085a049c009002e015c0138059009200542d5822f0c82125a044c00902c20ab415585ab0169016601e801700b1012601e80170092016622d81c109be03ec1e485ab20d101260af80410012012411a827a809301640048057004e058400a827d06be0124044839b01360c1a044c049001201640208057004e058400a80170016027c6b68de1011238c42e882a301660e9a044c0f90126071c68740498012092c02c8041002e002c044809f1c6a35b46f08df10b72012480b87a50eaa0c540d0409f80b2002402b8161002e027c07c809303a6343a04fc00b002e010402c80051cc90226004801502c2059c1af805900ae009c13e8089013e026c4e8409f801200540b0835f00b2015c013827d01360cc4546409b96e202cc9c8408982ce27dc1988b3480b3002402b802702c2005400b84850382059c013847308fe0fcc239847f0cc60cb452c404f846a0022020c04f0012094c00b8057004e005402084850382059c117404f8012094c00b8057004e005402084850382067c013404180120924128817d007a015c0138161002a005c12180411ece013c04481170126032c04780e712620d3c1a9853500b2499404f901280b33d9c0be802f2045010600482430492094402b802702c2005c02080e7011e16842e0843f002e002402b802704a20924121804101ce023c0b080590be1023e92c8bd106723a6474b86671d35016e747800680b306bc02c8117032d0106004824904a21cda004c00b001201040028104808300240db80170082002c084803d1bba0f441e484a900b6023c0be85850136028c27785f9202a083493d80a6814712a40db8c732039026e35f86b905ad023e0db80c501ba002c084925f1a5649dc3c780a70b0a19b4106808f09ee1ae438b408fa4be13d4363808f024a02f2047c1b7032d016e01e801700820f4425483c91bba016c00481b7001615f42e080a524be34ac1548f9f009a1cb49c38967032d016e00481b70cd101160528026805b04a402d4009801200b41398017008a08f410140458016042400b8041005a357c8fb82ad26fa011402dc0bb1171011600b804126fa002c084802d1abe47dc6ee8009007a01142c285bd04e608344dc8d5f0fda0c2c0c4802b0275011635e80aa805b002400b804100160424016854f00e20114254803d055a020c0aa929d04ea070440b823d25860464101402d805a011600b8041269900b60028009008a00ec02d802d0f1e00aa016c167076a18540ba8a89005a10c495984ce80b7005c02082ad26fa00ec254800b021205c4123912500b61c3c053405b84c6070438492c2808b002c0fa400d8216465c0c04009800a002c00b803d0012097409680410792020c084800d00e24df402280598b82087a022c4a902fa161402281810d7206b42808e10808b05f40ee81b502560bd4263400d84d2005c005803d008209741e481c1025a12a40be81090346069c2c281df26fa1aec0c085010a71002600b804100160024084937d001a069c022400d802e01049be83d109520ab4041803b0012002c084800d008b060405c400d8b92171c2e0821f040608fc11e92730d1100260be80170082002c084835f001200340d3858502fa01c401e937d0c721af419b400d8012153c1af817d002e0104005810900e2003449080e7008a01642c281b5095a45ac961405986be171c0d7873d03120d841b78300808b153c0be853526fa00f4156934f0d76205c04190230b09002602c81af034e0624004804501cd01661af817d002e010400581090b0a016402d81a3034a15fc105834f083a0b0410d405b86be030420e802480b318f431540418b4e16841014017802e1584020404586fe0a7a020c045008204dc00b805b004e038c06f800b00b22544053826103f20fd202cc04102c20fd2022c137002e01640c68549011e011202cc4a92545011695188450e1a41a2020c167002d00ae017930e802f002c00b802b046a04dc06f80e3001601640fc803b008a0664013808f039200ac106820b014603b402080e702fe030c11e809b04c6034c068851f018200240e28188813704dc071800b011e037c01d81c90056083410580a301da010411e821102fe011402c84a9018609e404d817108c6193a04dc00b026e037c071808f00760724015820d0416028c076804102fe01140cc80c308ba14dc09f4059826e00ec02281990a96002c04780df01c60724015820f041a082c05180ed008212a40bf80c304be097422e88710a6e01640b84045826e03b4051802b039200ec07180c301be002c075820d04160104107817f047a011404d825f01ee172c27686e5235205da04dc045047a026c254820f02fe04342c281390b9613b429c4139813612a4106817f04ba18e410c410d82fe15e407bc8b90e2d011602b823d02720842020c17f049e09841328267088e07e431c80410d1a194432380c119de070c46840418332197c12d402b808a002c01d80410332197c32c8137011e00ac0a388b920d1010602b810c8057002c01d804501ee010409b80e301be04b402b825504b206643308163055239840158f3b1b16355c4538e2682c7002c121812da546029a07bc29501ee) (ReplayFast.packedGroup 6 0x14c362806d001e02dc0ae8dfb09660c941908c6118ce2d0c02ac5df056e045c05f83b50231014e036800f016e05746fd80f50002051c087871723220c941868321114631845e58b430316014433640458042009c00780450d8a131402980b7021e2bcc1ab82d10685014e0078ae90d962bc2022c021004e01144fe830d001e2bf2022c04503de07a2022c027008a151c007844301ea02dc0198af302ba050c26886f306ae0c941a185dd0022314c16787d3085212ea022c027001e2f52013c00f004e05da014c54b02320a2c0c8809d008a028c065817e804f0004014802725720a5c03683e508fa21cc400904700a60a8c40287ff09f603d405b82930de61b5438f8c190d9639ac16f83290dd6203c00840538052009c95c81cf044603d403b8090804f01b41f2847d0a7a003c013802f073218c40298421075637ac149871f0e4a1bb4379803986be0092014c05500524ae415784c48053015401c802900f2039c187405580da00e4267880d0ee611f4000811700aa009c145819103ca03bc056805f01c101560368039099e2004000802902ea088c0e7806d088a28e4318835f04e609dc02a807101a900e600782cc8053003c166853d2322003c05b85c4804f003c0f0802e804301b4007817080370c9453f400f8aa2057c0b3800f0a3601ac05b8c8e801f0cac0368039004e003c00d83e301da41c4014400f801e01b40af85510072009c259851d00ca00a2007c02700da00e4059808702ce057c010813100ae11b40318d61001e363a01cc15f007204841f24039810e057c01c82a30a1a026c02c85628137009c0af80470a1e040a01cc029010e057c00d80b7004e01b4233806300b244946b08aed0072047a013c08702be00842a8806d0136036c1cc8ad70036009c573847900c6015c8928d6115c600e499740db8042036c1d3801b031d036e04d80210aa2084c06d409b82ce057c010855113be364452c408782ce057c01085510136060c0438d9113bd021e1918086831f02dc63041838136021c00d8021016e312a090c01b016e2b8204dc09b010e006c0b3815f024202dc4f44121810e026c00d815f016e0cc457c409b85020f54043801b0aa201b405981211f12084c03287e90f0e3eac9f6816714fe026c5124121810e006c140816700da12cc0c1812103f6286a0c1c087003612cc195831703f62eea043c16700460084043855102be0e6410983a6810f057c0368281010e42440b3818283030c7c14c40878502059c0af85510fd21dcc04381810a35021e043815f016e0a4a043c28102ce057c04381838ad209fa043c7e90e36059c0af80870ee6060603680631cdd05fe897858482070f9403682970a7e0edc12084b50d8a040a090c3d50a460d9c090907314c105f6195830482ef058c1504175873201e41d3416382c60eca0b2c04305dd058e109821c827f0a8c10e8145059a4a4c2e240c181820022009c665002504ee3328294827319940ce4137866a4c32013c183004d04c60fb8026825b19940cc412b8cca08ba092c6651179027604e80268247199411d4119839a009a014c029004d021e043802681cf0de4073410f831e039a086c6650c81040e0818026820b059407340ff866a0b6207ec7dd01cd006e00d802681f72a64013405180a2009a033c06701cd03e6311802681ef360407340f581fa009a076c0e701fe009a050c0a101cd03ae19a81b281c70cd42c14073866a01ca06fc3350aad037619a84b881a30fc407340cb90ae009a03bc07701cd03160738131004d030e3238026818319943cc40bd8cca247a05cc7df01cd02d619a87ec81573e1407340a7a582039a052c93901cd028e3228026813f212c073409b804e4d6c07340938cca3bd2048c12301cd00ce01980e6804b0094073408f83aa039a045d0e101cd022608780e6810b1c1407340818dfa039a02cc747004d015e3a2802680a71944013404f866a0b0a026c6650551012e1c580e680930e1c0734041866a09c2007c04b01ae003c06a403d808e03ba009c5bd0be1003643c80d6801300bc01e829d005e15240048013007a015c0b08015002e011c006816702be03c402480f5037212a402085a100a63e7c2f840498102010604880d4801b00240098017032211540178047084614cc068803d02c200540b3808501ea08a42d0802f00261524004803d00ae058413e939f0aea21d4006822c805f00240208057004e058400a8017001600bc23f84870092169c2d08b2b000a022a024c0170012015c0138015005e121401e8049045e0f440c8808301e5012602480090026095c012802f00ae0054027800900ae004c12b81610099013e0738237000d01260048057004e00540178485018a005c29b8455045d00be004801304ae015c0b0802f009e0124026c5750099012600b80090026093412b804906fe039c02b80270486023a027c0490012004c126825700ae009c00b85a70b42023c11340498012015c154802f8012004c12682570082005c0058e371e2a399c7a88f331d3a3d743d287550335004e0028049008200f4004805702c20164044804f04f6004c1cb854f0b42005c0a985f1055233e47cf4013802a05c40a38057002e004c97984a900ae058401784c51f3e1322044c0490012015c0138015002e121423f8473090e070462240598012090c02480410012))) (q (q (ReplayFast.packedGroup 6 0xe200fc01f0046007c0b381590599007e00f806c817745ac255826b216e09ba052c0e7002e0882026c0c501820ba471e8e45009a390a046cf1505d2374203ec08d1d79014e023818d032203ca010c90900d218543188028803f0c34191801f0042014c52e807d02be277203ec07d2252298a03ec059042a00ca029c03302ce056456d805318aa016410a405382ce0564629832f215e2a22010cbb702ce286a00fc01f064a2eea00fc3230042007c01940218aa20024010805300af05c4007c6f7025e4eb419d83951c9a099c007828680a700844438551000201640048289014a3da40f381708043008401940318002022c06780528043298c0048fff14c1007e00f81590aa200840b780bd06ca03745704021828e131403e86cf0026053a00fc05900121bdc00f84c50e2e0dec30a88071062505c014401f828e1b141ce8159001205bc7b4837b094e13ec41f82b71006201c41894170062000402c8009005202ec2ca8057077e007c01090af165d015e2a087cd104a187437a85fd0fee050c02b409d82860d8c04e400f8276003a073c139001d0386096800e81bf06fc00740db824a003a06ac123001d0346237800e8197043400740c582da003a061c1e3001d03064a4800e817f151400740bd8e66003a05dc739001d02e6464800e816f0fdc00740b59426003a059d0f5001d02c62a1800e815f439400740ab823a003a051cb21001d027e601800e813b0f5c007409b8682003a04cd3c7001d02560a5800e8127208c007409189fe003a043d413001d01fe3eb800e80ef024c0074073887a003a035cb8d001d019e337800e80cb0a3c00740598522003a02ac28d001d0146319800e809b199c007403d8cea003a01bc66b001d00be232800e805b11ec007402b88fe003a014c67b001d00862e9800e803f173c0074013809a003a008c1bd001d0026000800f090e11fc008800902ce0ecc5db831918a500260078009002604ac25581708027003c004848508be011c5284011801e0024242801102ce07b401040118012003c22f8485025619849e1853704610026007848508fe00440b38021032200241d7888706622452004c00f0022117c242804701e6004c05d8095001207cc0f8810904da007a004c00f08be1214008804701e6004c04a8167004200f400481ab084602a48fb802d26f90026007848508be004401e800b008e03cc0098095017619b40b380210a9200241188029006e183a014d07f0b090026007848508be004401e885f0011004e007845f090a011c079816700421524009803d017a0302009c0a9001e121422f81fd01e2004c0d5859f0b3a455a010c19f001d007e007801108fe12cc0b3815f003e008417f83e525c60f8a010c3250646298200fc00f08be121402380f302ce02ac6598021003e02ec1fa40218af212b405c80210d7e0242010c00f015632cc242804702ce057c2a4845f02e613dc085813310f24df401e4011801e11fc104400f805600a4008800f00420f9408d80b708020f8c29690eb00660f32015c02b001e14f40148021016e00bc151805904dd00a6007801100521b1481b805080a7019c0ee40518052014436786cd0002051c008813509ae0fd41c88101034603e410780b501d101460108011008b0cac187400f801e008410e802f86560042014c02901ea1c5c37d86f90002003c03681cb0f1e0614015802f08b2030c028820101f606a403f402f8002062c2d88005275100ae008813509ad00a6008813507e9008619180108037363c78a815503b50046015801109f2006c022806d00420bf4530847d24062004823802f216e2894190802913fd0086022801109f201b419282ff08fa480c40187db1002411c29e843500361b540008021005e1bcc06f91150e3e0d7c8b583a303ce108431a8f650866165428b8fc0802300840ac8001028e006c022802100da004402982ff05fa14f423e85050daa155440287ff00aa1b1436786cd0dd60fd426b85cd025e072c061839103460a0c3834055a0d20042029c325002212a407a80010042153c1fa84d7025e00a4055809f050a012404586cf01320b2c0684029804204bc022806d14c2133c400904700361bcc1b288ad0e41004600d80450042003c0368f691b1a00440148a6108fa04041868365144a47241fa812f115900a60298801208e006c01087b70201004602988050ffe200c2ee8801208e1f840078d8d01ea00040a3801b008a008403682ff088210e41aa82fd08fa0ef436586d50292159460c83470dd6145c16f8115022204bc1da80110052203c1d1871f179a43cc05786f10dde02c48e84053801e36342c38044803700ac00d80b705a9006e0108159016e006a022c00f005629dc19282ee805f0404010402b82b20082013c0d306e900860108027008a00ac1ab805500a500ae017806d004e000407a80b7002200ac7b4805708fa133c4008805208e1f541908325116222d457c8aeb151a014c217807306ca1bcc0938721235e134c36c881f0a060762029c0b7001e014a02bc32515bd00ae000814703de00aa029c065021d00be0a3800f0002014c95c84c50a264dd436680c3005d015695c800b0189014e036800f004e02dc0ae8dfb1ed2014c362805700a9019606290e301210156192830d030e2eec5df80551785015e7b4805700b3464401940579ed2) (ReplayFast.packedGroup 6 0x9ba008c0110016000c00b82930dee006413f93c30301006600880170002000c149845100160c4c14c8019052e010c26292b905c21b343678861014a04a433e822a8033007c008801706260a6404381930045005e00584ab003e056c015800b0006031c15380130a7a3fdc0ac880505aa005c00c84a901062db418f841f025e44340f5806e8033007c00180c702b6056416a802b221e0daa00bc01f0faa000c03180b701220daa008c0030aa200440af851c8023007c0b3815f054609fc008850f008e011401f807e8023007c0b3800b0546114413f82a50a561d045288cb30d8a0634158807f0089002e005815f0016059c0b58011002e10d4195844e802f1544001851d054a0b4c659808f0dee44a43a0816700d218f4318800d05460a6418f827e8023002c2a880030a3a44a41c08313074d003600f84210056050c5cc84d50f89002e036800b000600342258177018e153c0008101072e23b405480710c72013c19b400d802e002c0018159001a09bc16a831f083d003600f8017072e003405f88030fb6037c0ac84210a7a00ac00580a900e23e5421983b50c2a05e448480cb00320bf422780110c7200dc2134019803e1b1405f88030fb614f4210802b072e10cc40287ff06260b6c2088011007a00dc1d586ea802f007c006800b0006171405f80011002005c9788a3901fe089a00bc00b05460c4c14c400d874e002c18983808017007c001800b074a0dd4016817502b6003c019400b801a002c019801f005e015c036400d803e00bc00185c50026056c00080e11e2a0e4408080191d1d002e00580170019008e1518329060d005e00f802f0006056402185c505420a8c05f8807106242bc9d683070c62024a006c1590731002e00f81630a7a051400180430b8a05d437186f716bd001e00f836d20aa02fa001c01f001a0564005802501c61c6c020800302ce001c0218001004e3ccc00b92b9004614fc09f86a702ed009e006871b02ce004a012c01f001a049c0a38025022e000c0b3800702b2002c379871b027e004c0bb86d500f214147d8853d003a47241cc880106be152c0c890470e3e18c459d80270dca06bc88684af026d009e083806f0e3228142d6804c804b007c001800d02ce001c021815900161c6c073813f002605dc36a80790a0a030c29e842f2392281414c835f0376036a006c003004a057c0064025803e002c001800705de14f400e9191085e0e8c13f916b05b5008e0b3800b0692027c0ac8296803b007c29e842100e500362a8851a8017000c080800b0aa2059c28d400b803e1c6c019808906be04040018177000e004c29e80bf0016029c4018615230d002e00f80bf1002411c29e85290a4e40bc39086db0531001e00f802b005a0592002c1010039000e036801f0e36000c015800501ce0034003800b00a2154a003c01f000604d40b88007000a039c015871b0722437413380131e2a3a3c011400d800604d40b8916b000d002e0098f50800f007c001800501ce018c2858135048e05c401580070de6009c012800b0a7a480c6dc88050faa41e406980350c62017422d84df09e2075c0068fa7069900d600f80050a16001c379800b0a7a36e401592031002411c88f826a804f007c0018051028202ac04b4025803e000c1ba83810a7a36e2003c003026a001a011c01f000600ac00280e70002018c09a81711ac2012c0128225010a03dc01a80cd01ad001e0808170800b007c001813502e200ac0028007004614f40138189085e0402013c00706360ccc1354023800e002e001814c800f007c0028003026a05c401590dd22d602b4003845306ea019403080b32729001e05c80d10735001600f871b0006004c002813502e200ac000810102c2002c00385cd23fa008c01388530fce00e407080d506ea3b6406c80ae8073000c09a81710202002c002871b0026001c00081610b9a47f4011916b0c91009e85b809b012e45ac1ba4023803e1434379802b0a7a480c824880106be411c0088067223d002e00f86f3000604d40b8802b043a14f428392031b72200413580b522d60e9a003c01f000604d40b881010002001c015831f0016025c1c8916b01c2016c00ccdd104723aaa005c01f0daa1434000853d2406472440283390ffe1bac45286c5047a1c62002c23300be000c09a81710e36002c002801906be012c011801f000604d40b8802b004e445405d402790aa418487c814c804700040b0817104660064025815300ee004c0758460803300047bc814703b9001600f8003026a05c401580ad02a20554002876f0ee202cc40390f9004d002e00f800100f6000c09a817100561c6c86e810122d60e440b080c90026038478a8e8f011a05ec1028e36800b007c015830302ad000e0af8569003e00140af8003008a14fc253816b005604d4978802300160c1403280610636343c1358195006606441b8807514ce30f2005c01f02d6057c001804525e2008c0028039008e014c0c88019001607c40774019803e05ac002802b003100e63d9801e800b057c2b4801f02be000c022853f02d64bc408d8023031a0edc08980e4800700040b5850f028e001402f806100c600e42b0801716da23f4037800302f900e600f816b0a1e00ac261800b0031001600f816b005600e46878005259100e600080172591008e00f800105460e9c05880950102)) (q (ReplayFast.packedGroup 4 0x94510400582be45ac0028013001a04bc0ad80e10722056c0048f15006a3b640ab824d1d1d00360ad8009014200c4045804901c202b4082801a800b056c004800b02be003c002400b8006002c0b3815900462bc2005c00d0066051c036803700d605644038831006a00ac0b3800b0a9a1bdc9e19387072600843188657005246a430a80cb02d240a2005c0370046002c57c8019007900360ac802500462aaa001c00d0006000400a806d044e00d400980a701fa091403e401580da002c01f4003801a051495e80250002007c0a280030dee089c5e2802d02864f0c857938718ba2a24005802f007200540e840038002007c0a28af3178a00cc01d803500050036000855102ce007c0208741054a224c65982d3027a18f4021803b0c621bdc00686c88087023c020c001008200d401d4041808215440b381450006323a020c0330709000e10a8002807f0274001401b8036000a01ec0a3000500e604c8002803f084c00f40378a7a007a01ac059000500be02a8002805b0d8c001402b805a007a013c32300050096186800280470c94001401986ca000a00bc9110005004679e801e80170d5c0014007803e00b429e81e68007007c00192f10021000e005800304de3ea41c2801102c60004135800304de001c11340118016000c00882a30956) (q (ReplayFast.packedGroup 1 0x12ac0068037001e079c1af802516ee2892007c00b10ee004444b4007801a00940008101000a056c01a800b10ee2874003801d072e289a006c0050016) (ReplayFast.packedGroup 0 0x4e000c005801702be0004002815b006a00240058101000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30245 : (runProg 6 (evenMask 217) (s30245,get4 s30245 0) p30245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,Z4951,Z1042,Z1042⟩,⟨Z1870,(R Z5761 u102 102),Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z7428,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z186,Z4083,Z186,Z186⟩,⟨Z1213,Z5197,Z1213,Z1213⟩,⟨Z2066,(R Z6174 u74 74),Z2066,Z2066⟩,⟨Z2867,(R Z7597 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u70 Z394 70) 80),(R Z4580 u124 124),(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨(R Z1407 u92 92),Z5356,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2246 43),Z6694,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),(R (R Z7775 u64 64) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4807,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1607 87),Z5490,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2516 113),(R Z7139 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,Z4997,Z1099,Z1099⟩,⟨(R u45 Z1892 45),(R Z5780 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2762 126),(R Z7459 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4216,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1231 87),Z5221,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2099 u102 102),Z6332,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2884,(R Z7626 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u43 Z531 43),Z4680,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5384,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 Z2306 45),(R Z6792 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3234 u64 64),(R Z7792 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4862,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5663,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7201 u64 64) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,Z5015,Z1134,Z1134⟩,⟨Z2020,(R Z5811 u124 124),Z2020,Z2020⟩,⟨(R Z2812 u23 23),Z7484,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z326 u23 23),Z4280,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1299,(R Z5269 u102 102),Z1299,Z1299⟩,⟨(R Z2202 u110 110),(R Z6460 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2937 113),Z7661,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4743 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1478,(R Z5412 u124 124),Z1478,Z1478⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6825,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3293 126),(R Z7822 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u28 Z994 28),(R Z4882 u102 102),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z7258 u74 74) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,⟨(R u87 Z1187 87),(R (R Z5033 u102 102) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R Z5851 u124 124),Z2050,Z2050⟩,⟨(R u87 Z2833 87),(R Z7545 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z4504 u124 124),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5291 u102 102),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2229 107),(R Z6594 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z7682,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z808 80),Z4783,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1573,Z5466,Z1573,Z1573⟩,⟨(R u80 Z2481 80),(R Z6873 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3353⟩,⟨⟨Z1016,Z4931,Z1016,Z1016⟩,⟨(R u107 Z1827 107),(R Z5727 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2660,Z7405,Z2660,Z2660⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1068 u23 23),Z4957,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1877,(R (R Z5765 u102 102) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2714 113),(R Z7433 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z190,(R Z4092 u102 102),Z190,Z190⟩,⟨Z1217,Z5203,Z1217,Z1217⟩,⟨Z2072,(R (R Z6200 u74 74) u94 94),Z2072,Z2072⟩,⟨Z2872,(R Z7601 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z406,Z4604,Z406,Z406⟩,⟨(R Z1411 u92 92),Z5368,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6739 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3185 126),(R Z7779 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z921,Z4812,Z921,Z921⟩,⟨Z1611,(R Z5496 u124 124),Z1611,Z1611⟩,⟨(R u113 Z2520 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,Z5002,Z1106,Z1106⟩,⟨Z1949,(R Z5787 u124 124),Z1949,Z1949⟩,⟨Z2773,Z7468,Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4232,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1237 87),Z5254,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2888,Z7637,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z551 107),(R Z4700 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5390 u102 102),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u45 Z2310 45),Z6803,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3238,(R (R Z7796 u64 64) u94 94),Z3238,Z3238⟩⟩,⟨⟨Z970,Z4867,Z970,Z970⟩,⟨(R (R Z1673 u92 92) u94 94),Z5667,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2555 113),(R Z7223 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1175 87),Z5020,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2026,(R (R Z5820 u102 102) u124 124),Z2026,Z2026⟩,⟨Z2818,(R Z7500 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),Z4324,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1306,Z5273,Z1306,Z1306⟩,⟨(R u43 Z2212 43),Z6478,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,(R Z7666 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R Z747 u16 16),(R Z4748 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1503,Z5445,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6849 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3305 126),Z7834,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u28 Z998 28),Z4894,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1778 u102 102),(R Z5702 u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z7262 u74 74) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,⟨(R u87 Z1191 87),(R Z5039 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2054,(R Z5863 u124 124),Z2054,Z2054⟩,⟨Z2843,Z7557,Z2843,Z2843⟩⟩,⟨⟨(R u70 Z380 70),Z4536,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1324 26),Z5298,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2234 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u28 Z3067 28),(R Z7697 u94 94),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4791 u102 102),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1579,(R Z5470 u124 124),Z1579,Z1579⟩,⟨(R u49 Z2495 49),Z7069,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3384⟩,⟨⟨Z1022,Z4936,Z1022,Z1022⟩,⟨Z1849,(R Z5740 u124 124),Z1849,Z1849⟩,⟨Z2667,Z7411,Z2667,Z2667⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z4963 u124 124),Z1076,Z1076⟩,⟨Z1882,Z5770,Z1882,Z1882⟩,⟨(R u113 Z2726 113),Z7442,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4108,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1221,Z5210,Z1221,Z1221⟩,⟨Z2083,Z6300,Z2083,Z2083⟩,⟨Z2876,Z7608,Z2876,Z2876⟩⟩,⟨⟨(R u26 Z469 26),(R Z4632 u102 102),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5374 u102 102),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2270 107),Z6779,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7783 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z932,(R Z4846 u124 124),Z932,Z932⟩,⟨(R u87 Z1615 87),Z5502,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2525 49),Z7164,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u6 6),Z5006,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1966 u6 6),(R (R Z5793 u102 102) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨Z307,(R Z4241 u124 124),Z307,Z307⟩,⟨Z1246,Z5259,Z1246,Z1246⟩,⟨Z2155,Z6404,Z2155,Z2155⟩,⟨Z2892,(R Z7653 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z558 107),(R Z4728 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1432 28),(R Z5396 u102 102),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 Z2320 109),Z6811,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,Z7805,Z3246,Z3246⟩⟩,⟨⟨(R u87 Z981 87),Z4871,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5672 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,(R (R Z7229 u74 74) u94 94),Z2574,Z2574⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1179 87),Z5024,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2038,(R Z5828 u102 102),Z2038,Z2038⟩,⟨(R u87 Z2822 87),Z7517,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4350,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5281,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2221 43),(R Z6492 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7672 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4773,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5451 u124 124),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨Z2435,(R Z6853 u94 94),Z2435,Z2435⟩,⟨Z3318,(R Z7841 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1002,Z4921,Z1002,Z1002⟩,⟨(R Z1782 u102 102),Z5711,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2646,(R (R Z7282 u64 64) u74 74),Z2646,Z2646⟩,Z3652⟩⟩,⟨⟨⟨Z167,Z4060,Z167,Z167⟩,⟨(R u87 Z1195 87),(R Z5044 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2058,Z5976,Z2058,Z2058⟩,⟨Z2850,(R Z7569 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z384 80),(R Z4558 u102 102),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u28 Z1361 28),(R Z5304 u124 124),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u107 Z2238 107),Z6638,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R (R Z7704 u64 64) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u80 Z828 80),Z4795,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1588,Z5477,Z1588,Z1588⟩,⟨(R u113 Z2508 113),(R Z7081 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩,⟨⟨Z1031,Z4942,Z1031,Z1031⟩,⟨Z1858,Z5749,Z1858,Z1858⟩,⟨(R Z2676 u124 124),Z7417,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,Z4993,Z1093,Z1093⟩,⟨Z1887,Z5775,Z1887,Z1887⟩,⟨(R Z2756 u62 62),(R Z7455 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1226 u23 23),Z5216,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2094,(R Z6314 u94 94),Z2094,Z2094⟩,⟨Z2880,Z7619,Z2880,Z2880⟩⟩,⟨⟨Z512,(R Z4648 u102 102),Z512,Z512⟩,⟨(R u28 Z1420 28),Z5378,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2277 107),Z6786,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7788 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z957 u23 23),Z4858,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1621,Z5653,Z1621,Z1621⟩,⟨(R u49 Z2530 49),(R Z7194 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1127 70),Z5011,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2006,Z5801,Z2006,Z2006⟩,⟨Z2808,Z7479,Z2808,Z2808⟩⟩,⟨⟨(R Z321 u23 23),Z4252,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1280,Z5264,Z1280,Z1280⟩,⟨Z2178,Z6428,Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z7657 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4739,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1468,(R Z5405 u124 124),Z1468,Z1468⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6817 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3261,Z7812,Z3261,Z3261⟩⟩,⟨⟨Z990,(R Z4876 u102 102),Z990,Z990⟩,⟨Z1743,(R Z5683 u102 102),Z1743,Z1743⟩,⟨(R u49 Z2588 49),(R (R Z7239 u74 74) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1183 87),(R Z5029 u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2046,(R (R Z5836 u102 102) u124 124),Z2046,Z2046⟩,⟨(R u87 Z2829 87),(R Z7535 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z359,Z4474,Z359,Z359⟩,⟨(R u26 Z1315 26),(R Z5286 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2225 43),(R Z6580 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3011 43),(R Z7677 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4777,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1521,Z5459,Z1521,Z1521⟩,⟨(R (R Z2459 u16 16) u64 64),Z6865,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,(R Z7850 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u28 Z1006 28),Z4927,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u43 Z1802 43),Z5716,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2651,Z7398,Z2651,Z2651⟩,Z3671⟩⟩,⟨⟨⟨Z182,Z4076,Z182,Z182⟩,⟨(R u87 Z1199 87),Z5050,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2062,Z6012,Z2062,Z2062⟩,⟨Z2859,Z7576,Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u70 Z390 70) 80),Z4570,(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨Z1399,(R Z5311 u124 124),Z1399,Z1399⟩,⟨Z2242,(R Z6670 u64 64),Z2242,Z2242⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7722 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4803,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1600 87),(R Z5483 u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2512 113),(R Z7106 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3433⟩,⟨⟨Z1038,Z4946,Z1038,Z1038⟩,⟨Z1864,Z5756,Z1864,Z1864⟩,⟨(R Z2680 u124 124),(R Z7422 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1063 u23 23),Z4954,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1874,(R Z5762 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2708 113),Z7429,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z187,Z4084,Z187,Z187⟩,⟨Z1214,Z5198,Z1214,Z1214⟩,⟨Z2067,(R Z6182 u74 74),Z2067,Z2067⟩,⟨Z2869,(R Z7598 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u70 Z395 70),Z4586,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1408 u92 92),Z5358,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2247 43),(R Z6708 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R Z7776 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z883,Z4808,Z883,Z883⟩,⟨Z1608,(R Z5491 u124 124),Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R Z7140 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,Z4998,Z1100,Z1100⟩,⟨(R u109 Z1930 109),Z5782,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,(R (R Z7460 u64 64) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4220,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1232 87),Z5247,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2100,Z6334,Z2100,Z2100⟩,⟨Z2885,Z7628,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z542 107),(R Z4684 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5385,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u45 Z2307 45),(R Z6797 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3235 u64 64),(R (R Z7793 u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z4863,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u80 Z1659 80),(R Z5664 u102 102),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2552 113),(R (R Z7206 u74 74) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u70 Z1137 70),Z5016,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2021,(R Z5815 u124 124),Z2021,Z2021⟩,⟨Z2815,(R Z7485 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z330,Z4296,Z330,Z330⟩,⟨(R Z1302 u90 90),Z5270,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6470,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2942,Z7662,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),Z4745,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1489,(R Z5416 u124 124),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6828 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3294 126),Z7823,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z995,Z4884,Z995,Z995⟩,⟨Z1756,(R Z5695 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R Z7259 u74 74) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩,⟨⟨⟨Z159,Z3988,Z159,Z159⟩,⟨(R u87 Z1188 87),(R Z5035 u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,(R Z5854 u124 124),Z2051,Z2051⟩,⟨Z2834,(R Z7551 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4516,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5292,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2230 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),Z7683,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4787,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1575,Z5467,Z1575,Z1575⟩,⟨(R Z2482 u110 110),Z6874,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3357⟩,⟨⟨Z1018,Z4932,Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R (R Z5729 u102 102) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2661,Z7406,Z2661,Z2661⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1070 87),Z4960,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1878,(R Z5767 u102 102),Z1878,Z1878⟩,⟨(R u113 Z2718 113),(R Z7435 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z192,Z4096,Z192,Z192⟩,⟨Z1218,Z5204,Z1218,Z1218⟩,⟨Z2080,(R Z6218 u74 74),Z2080,Z2080⟩,⟨Z2873,(R Z7602 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z4608,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5370 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2251 43),(R Z6747 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3186 126),(R Z7780 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z922,Z4838,Z922,Z922⟩,⟨(R u87 Z1612 87),Z5498,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2521 113),(R Z7151 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨Z1955,(R Z5789 u102 102),Z1955,Z1955⟩,⟨(R u126 Z2775 126),Z7469,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4234,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1238,(R Z5255 u124 124),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6356,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2889,Z7638,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z554 107),Z4708,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z5392 u102 102),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u45 Z2311 45),(R Z6805 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3239,(R Z7802 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z971,(R Z4868 u102 102),Z971,Z971⟩,⟨Z1678,Z5668,Z1678,Z1678⟩,⟨(R u113 Z2556 113),(R Z7224 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1176 87),(R Z5021 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2028,(R Z5822 u102 102),Z2028,Z2028⟩,⟨Z2819,(R Z7503 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z342 87),Z4326,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5274 u124 124),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2213 43),Z6480,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2962 26),Z7667,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4750,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,Z5448,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3306 126),(R Z7836 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z999,(R Z4895 u124 124),Z999,Z999⟩,⟨(R Z1779 u102 102),(R Z5706 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2626,(R (R Z7263 u74 74) u94 94),Z2626,Z2626⟩,Z3635⟩⟩,⟨⟨⟨Z164,(R Z4038 u124 124),Z164,Z164⟩,⟨(R u87 Z1192 87),Z5041,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2055,(R Z5867 u124 124),Z2055,Z2055⟩,⟨Z2844,Z7558,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u70 Z381 70) 80),Z4540,(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨(R u26 Z1326 26),(R Z5300 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2235 107),Z6606,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3073 u64 64),(R Z7700 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4792,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1582,(R Z5473 u102 102),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R Z7073 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩,⟨⟨Z1025,Z4937,Z1025,Z1025⟩,⟨Z1850,(R Z5744 u124 124),Z1850,Z1850⟩,⟨Z2670,Z7412,Z2670,Z2670⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z4965,Z1077,Z1077⟩,⟨Z1884,(R Z5771 u124 124),Z1884,Z1884⟩,⟨Z2731,(R Z7443 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4110 u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1222 u23 23),Z5212,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2085,Z6302,Z2085,Z2085⟩,⟨Z2877,Z7612,Z2877,Z2877⟩⟩,⟨⟨(R u26 Z475 26),(R Z4636 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5375,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2272 107),Z6780,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7784 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4849,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1616 87),(R Z5503 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2526 49),(R Z7169 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u6 6),Z5007,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1967 u6 6),Z5797,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2795,Z7475,Z2795,Z2795⟩⟩,⟨⟨Z309,(R Z4242 u124 124),Z309,Z309⟩,⟨Z1253,(R Z5260 u102 102),Z1253,Z1253⟩,⟨Z2175,(R Z6414 u94 94),Z2175,Z2175⟩,⟨Z2893,(R Z7654 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z559,Z4734,Z559,Z559⟩,⟨(R u28 Z1433 28),Z5398,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u109 Z2322 109),Z6812,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,(R Z7807 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z982,Z4872,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5677 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R Z7232 u74 74),Z2575,Z2575⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1180 87),Z5025,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2041,(R (R Z5829 u102 102) u124 124),Z2041,Z2041⟩,⟨(R u87 Z2823 87),(R Z7532 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4352,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1312 26),(R Z5282 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2222 43),(R Z6498 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7673,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z756 80),Z4774,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1516 u77 77) u94 94),Z5453,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R Z2456 u64 64),(R Z6854 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3319,Z7843,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z1003 28),Z4922,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1784,Z5712,Z1784,Z1784⟩,⟨Z2647,(R (R Z7286 u64 64) u74 74),Z2647,Z2647⟩,Z3653⟩⟩,⟨⟨⟨Z176,Z4062,Z176,Z176⟩,⟨(R u87 Z1196 87),Z5046,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2059,Z5984,Z2059,Z2059⟩,⟨Z2852,Z7572,Z2852,Z2852⟩⟩,⟨⟨Z386,(R Z4560 u102 102),Z386,Z386⟩,⟨(R u28 Z1365 28),Z5306,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2239 107),(R Z6650 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),Z7707,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4796 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,(R Z5478 u124 124),Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R Z7086 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩,⟨⟨Z1034,Z4943,Z1034,Z1034⟩,⟨Z1859,(R Z5751 u124 124),Z1859,Z1859⟩,⟨Z2677,Z7418,Z2677,Z2677⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z4994 u102 102),Z1095,Z1095⟩,⟨Z1888,(R Z5776 u124 124),Z1888,Z1888⟩,⟨Z2757,(R Z7456 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z4190,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1228 87),Z5217,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2096 u102 102),(R Z6316 u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2881,Z7620,Z2881,Z2881⟩⟩,⟨⟨(R u43 Z519 43),Z4656,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1421 28),(R Z5379 u124 124),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 Z2299 45),Z6788,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R Z7789 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z958 u23 23),Z4859,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1625,Z5658,Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R Z7196 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3858,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1128,Z5012,Z1128,Z1128⟩,⟨Z2008,(R Z5804 u124 124),Z2008,Z2008⟩,⟨(R Z2809 u23 23),Z7480,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),Z4266,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1292,(R Z5265 u124 124),Z1292,Z1292⟩,⟨Z2179,Z6434,Z2179,Z2179⟩,⟨(R u113 Z2924 113),(R Z7658 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 Z596 80),Z4740,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1469,Z5408,Z1469,Z1469⟩,⟨(R u45 Z2330 45),(R Z6820 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3262,(R Z7814 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R u28 Z991 28),(R Z4878 u102 102),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1744,(R (R Z5684 u102 102) u124 124),Z1744,Z1744⟩,⟨(R u113 Z2602 113),(R Z7240 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3962 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1184 87),(R Z5030 u102 102),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2047,Z5843,Z2047,Z2047⟩,⟨Z2830,(R Z7536 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z360,Z4476,Z360,Z360⟩,⟨(R u26 Z1317 26),(R Z5287 u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2226 107),(R Z6582 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),Z7678,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4779,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u26 Z1524 26),(R Z5461 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6868 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3328⟩,⟨⟨(R u28 Z1007 28),Z4928,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u107 Z1815 107),Z5720,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,Z7399,Z2652,Z2652⟩,Z3672⟩⟩,⟨⟨⟨Z183,Z4080,Z183,Z183⟩,⟨(R u87 Z1200 87),(R Z5051 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2063,Z6014,Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R Z7577 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u70 Z391 70),Z4572,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1401,Z5317,Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R Z6672 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7769 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4804,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,(R Z5484 u102 102),Z1602,Z1602⟩,⟨(R u113 Z2513 113),(R Z7109 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3434⟩,⟨⟨(R Z1039 u92 92),Z4947,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1866,Z5757,Z1866,Z1866⟩,⟨(R u49 Z2682 49),Z7423,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1064 u23 23),Z4955,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1875,(R Z5763 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z7430,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z188,Z4088,Z188,Z188⟩,⟨Z1215,Z5199,Z1215,Z1215⟩,⟨Z2068,(R Z6190 u74 74),Z2068,Z2068⟩,⟨Z2870,(R Z7599 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z398,Z4588,Z398,Z398⟩,⟨(R Z1409 u92 92),(R Z5360 u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2248 43),Z6735,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3150 109),(R Z7777 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u26 Z894 26),Z4809,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1609 87),Z5494,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2518 113),(R Z7141 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R Z4999 u124 124),Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R Z5783 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2769 126),Z7464,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u70 Z285 70),(R Z4224 u102 102),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u87 Z1234 87),Z5248,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2101 u102 102),Z6336,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2886,(R Z7629 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z547 107),Z4696,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R Z5387 u124 124),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u45 Z2308 45),Z6801,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3236 u64 64),(R Z7794 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),Z4864,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u80 Z1661 80),Z5665,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2553 113),(R Z7215 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1140 70),Z5017,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2022,(R Z5818 u102 102),Z2022,Z2022⟩,⟨Z2816,(R Z7487 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z333,(R Z4304 u124 124),Z333,Z333⟩,⟨(R Z1304 u90 90),Z5271,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6472,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2946,Z7663,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4746,Z724,Z724⟩,⟨Z1490,Z5443,Z1490,Z1490⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6830 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3298,(R Z7829 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z996,Z4885,Z996,Z996⟩,⟨Z1771,(R Z5699 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R (R Z7260 u74 74) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩,⟨⟨⟨Z160,Z4012,Z160,Z160⟩,⟨(R u87 Z1189 87),Z5036,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2052,(R Z5857 u124 124),Z2052,Z2052⟩,⟨Z2840,Z7552,Z2840,Z2840⟩⟩,⟨⟨(R Z378 u16 16),(R Z4524 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5295 u124 124),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2232 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7684 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4789,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1576,Z5468,Z1576,Z1576⟩,⟨(R u49 Z2490 49),Z6875,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨Z1019,Z4933,Z1019,Z1019⟩,⟨Z1833,(R Z5731 u102 102),Z1833,Z1833⟩,⟨Z2664,Z7408,Z2664,Z2664⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1071 87),Z4961,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,Z5768,Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z7436,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨Z1219,(R Z5205 u124 124),Z1219,Z1219⟩,⟨Z2081,Z6296,Z2081,Z2081⟩,⟨Z2874,(R Z7603 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4612 u124 124),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5372,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u43 Z2252 43),(R (R Z6755 u74 74) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3189 126),(R (R Z7781 u64 64) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4839,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1613 87),Z5499,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2523 49),Z7152,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,(R Z5004 u102 102),Z1110,Z1110⟩,⟨Z1964,(R Z5791 u102 102),Z1964,Z1964⟩,⟨(R u126 Z2778 126),Z7470,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1240,Z5257,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6384,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2890,(R Z7642 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z556 107),(R Z4712 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1430 28),(R Z5393 u102 102),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u45 Z2312 45),Z6806,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3241,Z7803,Z3241,Z3241⟩⟩,⟨⟨(R u87 Z979 87),Z4869,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5669 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7226 u64 64) u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1177 87),Z5022,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2032,(R Z5823 u102 102),Z2032,Z2032⟩,⟨(R u87 Z2820 87),Z7507,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4346,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5276,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2214 43),Z6488,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2978 126),Z7668,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4768,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1510,Z5449,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3315 u124 124),Z7837,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4898 u124 124),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1780 u102 102),Z5708,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2628,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨Z165,(R Z4040 u124 124),Z165,Z165⟩,⟨(R u87 Z1193 87),Z5042,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2056,(R Z5870 u124 124),Z2056,Z2056⟩,⟨Z2846,(R Z7563 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u70 Z382 70),(R Z4544 u124 124),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u26 Z1327 26),Z5302,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2236 107),Z6608,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R Z7701 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4793,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1584,Z5474,Z1584,Z1584⟩,⟨(R u113 Z2506 113),Z7076,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩,⟨⟨Z1027,Z4940,Z1027,Z1027⟩,⟨Z1853,Z5746,Z1853,Z1853⟩,⟨Z2673,(R Z7414 u94 94),Z2673,Z2673⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1082 87),Z4991,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1885,Z5773,Z1885,Z1885⟩,⟨Z2734,(R Z7453 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4112 u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1223 u23 23),Z5213,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2092,Z6304,Z2092,Z2092⟩,⟨Z2878,Z7613,Z2878,Z2878⟩⟩,⟨⟨(R u26 Z479 26),(R (R Z4638 u102 102) u124 124),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u28 Z1418 28),Z5376,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2273 107),Z6781,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z7786 u64 64) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z934 u90 90),Z4850,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1617,Z5505,Z1617,Z1617⟩,⟨(R u49 Z2528 49),(R Z7191 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3832,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1124 70),Z5008,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1969 u6 6),Z5798,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2801,Z7476,Z2801,Z2801⟩⟩,⟨⟨Z315,(R Z4243 u124 124),Z315,Z315⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨Z2176,(R Z6416 u94 94),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z7655 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z565,Z4735,Z565,Z565⟩,⟨Z1466,(R Z5400 u124 124),Z1466,Z1466⟩,⟨(R u109 Z2323 109),Z6813,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z7808,Z3258,Z3258⟩⟩,⟨⟨Z986,(R Z4873 u124 124),Z986,Z986⟩,⟨Z1731,(R Z5680 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R Z7234 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1181 87),(R Z5026 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,(R Z5831 u102 102),Z2043,Z2043⟩,⟨Z2827,(R Z7533 u94 94),Z2827,Z2827⟩⟩,⟨⟨Z348,(R Z4358 u124 124),Z348,Z348⟩,⟨(R u26 Z1313 26),Z5284,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2223 43),(R Z6574 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),Z7674,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 Z758 80),Z4775,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5454,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R Z2457 u16 16),(R (R Z6855 u64 64) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3322,(R Z7845 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u28 Z1004 28),Z4925,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u43 Z1789 43),Z5713,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,(R (R Z7289 u64 64) u74 74),Z2648,Z2648⟩,Z3654⟩⟩,⟨⟨⟨Z177,Z4064,Z177,Z177⟩,⟨(R u87 Z1197 87),Z5047,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2060,(R Z5994 u94 94),Z2060,Z2060⟩,⟨Z2853,Z7573,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z388 80),Z4564,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1397,(R Z5307 u124 124),Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R Z6652 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3125 45),Z7708,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4798,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1593 u23 23),Z5480,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2510 113),(R Z7098 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3417⟩,⟨⟨(R Z1036 u92 92),(R Z4944 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1862,(R Z5753 u102 102),Z1862,Z1862⟩,⟨(R Z2678 u124 124),Z7419,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,Z4995,Z1096,Z1096⟩,⟨Z1889,Z5778,Z1889,Z1889⟩,⟨(R Z2759 u62 62),(R Z7457 u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4212,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1229 87),Z5218,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2097 u102 102),Z6326,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2882,(R Z7622 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z522 43),(R Z4664 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1422 28),Z5381,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 Z2300 45),Z6789,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3222,(R (R Z7790 u64 64) u94 94),Z3222,Z3222⟩⟩,⟨⟨(R Z959 u23 23),(R Z4860 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1627,(R Z5660 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2549 113),(R Z7199 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3859,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1131 70),(R Z5013 u102 102),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2017,Z5807,Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R Z7482 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z324 u23 23),Z4270,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1293,Z5267,Z1293,Z1293⟩,⟨Z2180,(R Z6448 u64 64),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R (R Z7659 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z609 80),Z4741,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1471,(R Z5409 u124 124),Z1471,Z1471⟩,⟨(R u45 Z2331 45),Z6822,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7818,Z3263,Z3263⟩⟩,⟨⟨Z992,(R Z4879 u102 102),Z992,Z992⟩,⟨Z1748,Z5688,Z1748,Z1748⟩,⟨(R u113 Z2603 113),(R Z7246 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,⟨(R u87 Z1185 87),(R Z5031 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R Z5844 u124 124),Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R Z7537 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z363,Z4493,Z363,Z363⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5288 u102 102),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2227 107),(R Z6586 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),Z7679,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4780,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u26 Z1530 26),Z5464,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u80 Z2479 80),Z6869,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3351⟩,⟨⟨Z1008,(R Z4929 u102 102),Z1008,Z1008⟩,⟨(R u107 Z1818 107),(R Z5722 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,Z7400,Z2653,Z2653⟩,Z3675⟩⟩,⟨⟨⟨Z184,Z4081,Z184,Z184⟩,⟨Z1201,Z5053,Z1201,Z1201⟩,⟨Z2064,(R Z6028 u64 64),Z2064,Z2064⟩,⟨(R Z2865 u64 64),Z7583,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u70 Z392 70),Z4576,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1403,(R Z5324 u124 124),Z1403,Z1403⟩,⟨(R u43 Z2244 43),Z6674,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7771 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4805 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1603 87),(R (R Z5485 u102 102) u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2514 113),(R Z7117 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨(R Z1040 u92 92),Z4948,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1867,(R Z5758 u124 124),Z1867,Z1867⟩,⟨(R u49 Z2687 49),(R Z7425 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1065 u23 23),Z4956,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1876,(R Z5764 u102 102),Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z7432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z189,(R Z4090 u102 102),Z189,Z189⟩,⟨Z1216,(R Z5200 u102 102),Z1216,Z1216⟩,⟨Z2069,(R (R Z6198 u74 74) u94 94),Z2069,Z2069⟩,⟨Z2871,(R Z7600 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z399 80),(R Z4592 u102 102),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1410 u92 92),Z5363,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2249 43),Z6736,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z7778 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z906,(R Z4810 u124 124),Z906,Z906⟩,⟨Z1610,Z5495,Z1610,Z1610⟩,⟨(R u113 Z2519 113),(R Z7142 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,Z5001,Z1104,Z1104⟩,⟨(R Z1939 u102 102),Z5785,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2771 126),(R Z7467 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4228,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1236 87),Z5253,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6346 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2887,(R Z7634 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z548 107),(R Z4698 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5389,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 Z2309 45),Z6802,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3237,(R (R Z7795 u64 64) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z969 87),(R Z4865 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u80 Z1671 80),Z5666,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2554 113),(R (R Z7218 u74 74) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u94 94),(R Z5018 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2025,(R Z5819 u102 102),Z2025,Z2025⟩,⟨(R u87 Z2817 87),(R Z7492 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4322,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1305 u90 90),Z5272,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z2206 u74 74) u110 110),Z6476,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u26 Z2950 26),Z7664,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z746 u16 16),Z4747,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1492,Z5444,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6848 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3304 126),Z7833,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u28 Z997 28),(R Z4891 u124 124),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1772,Z5701,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R (R Z7261 u74 74) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩⟩,⟨⟨⟨Z161,(R Z4020 u102 102),Z161,Z161⟩,⟨(R u87 Z1190 87),Z5038,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2053,(R Z5861 u124 124),Z2053,Z2053⟩,⟨Z2841,(R Z7556 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4532,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5297,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2233 107),(R (R Z6599 u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3047 u124 124),(R Z7686 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4790,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1578,Z5469,Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R Z6880 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3382⟩,⟨⟨Z1021,(R Z4934 u124 124),Z1021,Z1021⟩,⟨Z1837,(R Z5735 u124 124),Z1837,Z1837⟩,⟨Z2666,(R Z7410 u64 64),Z2666,Z2666⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1072 87),Z4962,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1880,Z5769,Z1880,Z1880⟩,⟨(R u113 Z2720 113),Z7439,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4104,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1220,Z5207,Z1220,Z1220⟩,⟨Z2082,Z6298,Z2082,Z2082⟩,⟨Z2875,(R (R Z7604 u64 64) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z463,(R Z4630 u102 102),Z463,Z463⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5373,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2269 107),(R Z6758 u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3195 126),(R Z7782 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4844,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1614,(R Z5500 u124 124),Z1614,Z1614⟩,⟨(R u49 Z2524 49),(R Z7162 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,Z5005,Z1113,Z1113⟩,⟨(R Z1965 u6 6),(R Z5792 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2783 u102 102),(R Z7473 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z304,Z4240,Z304,Z304⟩,⟨Z1245,Z5258,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2891,(R Z7652 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z557 107),Z4720,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1431 28),(R (R Z5394 u102 102) u124 124),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2319 109),(R Z6809 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3244,Z7804,Z3244,Z3244⟩⟩,⟨⟨(R u87 Z980 87),Z4870,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5671,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7227 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1178 87),Z5023,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2035,(R (R Z5825 u102 102) u124 124),Z2035,Z2035⟩,⟨Z2821,(R Z7511 u64 64),Z2821,Z2821⟩⟩,⟨⟨Z344,Z4348,Z344,Z344⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5277 u102 102),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2216 43),(R Z6490 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2989 126),Z7669,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z750,Z4769,Z750,Z750⟩,⟨(R (R Z1513 u77 77) u94 94),Z5450,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3317,(R Z7839 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1001,(R Z4902 u124 124),Z1001,Z1001⟩,⟨Z1781,(R Z5709 u102 102),Z1781,Z1781⟩,⟨Z2645,(R (R Z7271 u64 64) u74 74),Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨Z166,Z4056,Z166,Z166⟩,⟨(R u87 Z1194 87),Z5043,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2057,Z5972,Z2057,Z2057⟩,⟨Z2847,Z7567,Z2847,Z2847⟩⟩,⟨⟨(R u70 Z383 70),Z4556,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z6628 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3117 45),(R Z7703 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u80 Z822 80),Z4794,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1585,Z5476,Z1585,Z1585⟩,⟨(R u113 Z2507 113),Z7078,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩,⟨⟨Z1028,Z4941,Z1028,Z1028⟩,⟨Z1856,(R Z5747 u124 124),Z1856,Z1856⟩,⟨(R Z2675 u124 124),Z7415,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1083 87),Z4992,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1886,Z5774,Z1886,Z1886⟩,⟨Z2750,(R Z7454 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1224 u23 23),(R Z5214 u102 102),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2093,Z6306,Z2093,Z2093⟩,⟨Z2879,Z7618,Z2879,Z2879⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4640 u102 102) u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u28 Z1419 28),Z5377,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2275 107),(R Z6784 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7787 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z936,(R Z4856 u124 124),Z936,Z936⟩,⟨(R u87 Z1618 87),(R Z5507 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2529 49),(R (R Z7193 u74 74) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R Z5009 u124 124),Z1125,Z1125⟩,⟨Z1996,(R Z5799 u124 124),Z1996,Z1996⟩,⟨Z2804,(R Z7478 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z318,(R Z4244 u124 124),Z318,Z318⟩,⟨(R u26 Z1255 26),Z5263,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2177,Z6426,Z2177,Z2177⟩,⟨Z2916,(R Z7656 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u28 Z579 28),Z4736,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1467,Z5402,Z1467,Z1467⟩,⟨(R u109 Z2325 109),Z6814,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z7809,Z3260,Z3260⟩⟩,⟨⟨Z989,Z4875,Z989,Z989⟩,⟨Z1742,(R Z5682 u102 102),Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R (R Z7237 u64 64) u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1182 87),Z5028,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2044,(R (R Z5832 u102 102) u124 124),Z2044,Z2044⟩,⟨(R u87 Z2828 87),(R Z7534 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z353,(R Z4360 u124 124),Z353,Z353⟩,⟨(R u26 Z1314 26),(R Z5285 u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2224 43),(R Z6578 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),Z7675,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4776 u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u26 Z1520 26),Z5458,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6862 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R Z7847 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1005,Z4926,Z1005,Z1005⟩,⟨(R u43 Z1801 43),(R Z5714 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2650,(R (R Z7291 u64 64) u74 74),Z2650,Z2650⟩,Z3656⟩⟩,⟨⟨⟨Z181,Z4074,Z181,Z181⟩,⟨(R u87 Z1198 87),(R Z5048 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2061,(R Z5996 u94 94),Z2061,Z2061⟩,⟨Z2856,Z7574,Z2856,Z2856⟩⟩,⟨⟨Z389,Z4568,Z389,Z389⟩,⟨Z1398,Z5309,Z1398,Z1398⟩,⟨(R u107 Z2241 107),Z6658,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7711 u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4801,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,(R Z5481 u102 102),Z1599,Z1599⟩,⟨(R u113 Z2511 113),Z7103,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3432⟩,⟨⟨(R Z1037 u92 92),Z4945,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1863,Z5754,Z1863,Z1863⟩,⟨(R Z2679 u124 124),Z7421,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,Z4996,Z1097,Z1097⟩,⟨Z1890,Z5779,Z1890,Z1890⟩,⟨(R Z2760 u62 62),(R Z7458 u94 94),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u70 Z276 70),Z4214,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1230 87),(R Z5219 u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2098 u102 102),Z6328,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2883,Z7623,Z2883,Z2883⟩⟩,⟨⟨(R u43 Z530 43),Z4676,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1423 28),(R Z5382 u102 102),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 Z2301 45),Z6790,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3232 u64 64),(R Z7791 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,Z4861,Z960,Z960⟩,⟨(R u28 Z1630 28),Z5662,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2550 113),(R Z7200 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1133 70),Z5014,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2018,(R Z5808 u124 124),Z2018,Z2018⟩,⟨(R Z2811 u23 23),Z7483,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z325 u23 23),Z4276,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1296,Z5268,Z1296,Z1296⟩,⟨Z2195,(R Z6458 u94 94),Z2195,Z2195⟩,⟨(R u113 Z2934 113),Z7660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4742,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1477,Z5411,Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z6824,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3292 126),Z7819,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z993,(R (R Z4880 u102 102) u124 124),Z993,Z993⟩,⟨Z1754,(R Z5690 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R (R Z7247 u64 64) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3617⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨(R u87 Z1186 87),(R Z5032 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,(R Z5847 u124 124),Z2049,Z2049⟩,⟨(R u87 Z2832 87),(R (R Z7538 u64 64) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z372,Z4496,Z372,Z372⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R Z5289 u102 102) u124 124),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2228 107),(R Z6588 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z7681 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4781 u124 124),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1572,(R Z5465 u102 102),Z1572,Z1572⟩,⟨(R u80 Z2480 80),Z6870,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3352⟩,⟨⟨(R u28 Z1009 28),Z4930,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u107 Z1819 107),Z5724,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,(R Z7402 u94 94),Z2654,Z2654⟩,Z3679⟩⟩,⟨⟨⟨Z185,Z4082,Z185,Z185⟩,⟨Z1212,(R Z5055 u124 124),Z1212,Z1212⟩,⟨Z2065,(R Z6168 u64 64),Z2065,Z2065⟩,⟨(R Z2866 u64 64),Z7584,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u70 Z393 70) 80),(R Z4578 u124 124),(R u80 (R u70 Z393 70) 80),(R u80 (R u70 Z393 70) 80)⟩,⟨Z1404,Z5353,Z1404,Z1404⟩,⟨(R u43 Z2245 43),(R Z6688 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3143 109),(R Z7772 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4806,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,Z5489,Z1605,Z1605⟩,⟨(R u113 Z2515 113),(R Z7138 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨(R Z1041 u92 92),(R Z4949 u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1869,Z5760,Z1869,Z1869⟩,⟨(R u49 Z2688 49),Z7427,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30245 ok30245)
