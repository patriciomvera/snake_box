import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s34293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 109961766567966) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 747685508469276684) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 96768029491236) (lf 876647) (lf 876647))) (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 122606285078542) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246155) (lf 104463000387596) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404841) (lf 6789194546121779052586) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87420906365063) (lf 10939924496) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292645) (lf 122608164470840) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 6789194534027151147028) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452495) (lf 127555160834096) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944596496403) (lf 83572547584016) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174686377) (lf 6493992579054663139336) (lf 16174686377) (lf 16174686377)) (node (lf 1843417) (lf 801737501433020464) (lf 1843417) (lf 1843417)) (node (lf 16577798329) (lf 134153572876356) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 9298059825442386935848) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 7010501415318493364236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 1044938478649671716) (lf 1597603) (lf 1597603))) (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 116010423418930) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611341) (lf 846770197963816974) (lf 15906611341) (lf 15906611341)) (node (lf 7315742763) (lf 8560118005998136262698) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 116559171977244) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304812884133) (lf 1062965523690389572) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 882808890990297108) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 9002893911361545863218) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080579607) (lf 131951059927056) (lf 2080579607) (lf 2080579607)) (node (lf 7852204069) (lf 846770197561163784) (lf 7852204069) (lf 7852204069)) (node (lf 1810635) (lf 882806692772347960) (lf 1810635) (lf 1810635)) (lf 2072827))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 123159127523406) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 8560054939110678544396) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 134151425392676) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289417) (lf 950356289404665892) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912858267791) (lf 12617629710) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091627) (lf 130853293113386) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417992841) (lf 11543273516) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819243151) (lf 6493884492663606050824) (lf 12819243151) (lf 12819243151)) (node (lf 974937) (lf 747687708834709540) (lf 974937) (lf 974937)) (node (lf 8892402629997261095088) (lf 104465953177656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560988168) (lf 123155503644696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416524441) (lf 101164197019656) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 1099005863165591656) (lf 8389369941) (lf 8389369941)) (lf 139104127525053))) (node (node (node (lf 11208302727) (lf 3178801) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 1004392885984198664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668971721) (lf 9002812825677532119052) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 8707691956389057855526) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997286160605188) (lf 3449251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611234443) (lf 1062972119015325738) (lf 11611234443) (lf 11611234443)) (node (lf 53331750363153) (lf 6493992585651732906004) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574823) (lf 1044938479454978096) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6493974569610265067656) (lf 16107044899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1071961176731336846) (lf 7674512142180183867400) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1826967) (lf 828753601639153702) (lf 1826967) (lf 1826967)) (node (lf 7852564565) (lf 1062963873886077008) (lf 7852564565) (lf 7852564565))) (node (node (lf 119309428007049) (lf 15033171996) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845791403) (lf 6493893502061884063756) (lf 16845791403) (lf 16845791403)) (node (lf 1826975) (lf 6567806592340562624548) (lf 1826975) (lf 1826975)) (lf 1148553160883421374)))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 131951999451166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042054213) (lf 103364831576076) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 9002812838871671652388) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454791) (lf 3539279) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061861) (lf 116011094409236) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906463941) (lf 129751768203276) (lf 15906463941) (lf 15906463941)) (node (lf 16175145189) (lf 8560081977201117233194) (lf 16175145189) (lf 16175145189))) (node (node (lf 113810124972175) (lf 10939990040) (lf 113810124972175) (lf 113810124972175)) (node (lf 95119232770189) (lf 116011631607876) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 96766955749396) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762366017742) (lf 130853695766576) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704458261) (lf 1008885487810871312) (lf 5704458261) (lf 5704458261)) (node (lf 132503030833297) (lf 8707601867903835865096) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777817) (lf 936845490254381104) (lf 1777817) (lf 1777817)) (node (lf 15638143161) (lf 8781713142954398154832) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 872488965) (lf 3391773) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 116559775957036) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 9002749775282748817420) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 12617809956) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 116011631378500) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472298791052) (lf 7674638246268285353998) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15906726091) (lf 882808892466692138) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 138551552344092) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707709976289488486564) (lf 15571083368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726246480931749908) (lf 7674701299961603538964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 8781713126461723738162) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 188423) (lf 9298059812248247402512) (lf 188423) (lf 188423)) (node (lf 4228325427) (lf 7231916385199915925512) (lf 4228325427) (lf 4228325427)) (node (lf 2056415) (lf 107764757299268) (lf 2056415) (lf 2056415)) (lf 2056435))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 123159530176596) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 6567833600744187363340) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 8560054953404329705510) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560081976655523119240) (lf 950373881590972452) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8191291231262545068174) (lf 747685509006147604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 8560090987698906873904) (lf 15906726061) (lf 15906726061))) (node (node (lf 114909770817679) (lf 13825064995) (lf 114909770817679) (lf 114909770817679)) (node (lf 16040419495) (lf 8559919828922833928200) (lf 16040419495) (lf 16040419495)) (node (lf 974871) (lf 828752502127525924) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 8707908139066776682552) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462613) (lf 7822320290746845429784) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819341467) (lf 1062952875280138248) (lf 12819341467) (lf 12819341467)) (node (lf 1843421) (lf 15973220462) (lf 1843421) (lf 1843421)) (lf 1139548160517701820))) (node (node (node (lf 13355835527) (lf 3326257) (lf 13355835527) (lf 13355835527)) (node (lf 10847144904496058220550) (lf 1044951121154342920) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769540) (lf 8560117989505461846028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 936852087726800934) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131685) (lf 116011094638640) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540187664) (lf 8707601874500905631764) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13503521126143666995278) (lf 12617908272) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7674638256168252850312) (lf 16912449571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62125695672337) (lf 738678308946083848) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002143725928598) (lf 1062940782262845478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 1071984267280367720) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822186296669536392) (lf 927851479636181020) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004373065121946) (lf 78074720927756) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457348696) (lf 8560054952304818077732) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 109962437656616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 1098966279404814348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 8560118002699601379364) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111943) (lf 3391829) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999397) (lf 1062972117538930708) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513093) (lf 765699907113009166) (lf 15906513093) (lf 15906513093)) (node (lf 128108474212521) (lf 6789203553321033809962) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 1080971123154092056) (lf 10671480967) (lf 10671480967)) (node (lf 130303739125901) (lf 129756533588076) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353681) (lf 8560090972305744085012) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946225) (lf 7674674294856513683506) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 8855193839290336739344) (lf 117108257235077) (lf 117108257235077)) (node (lf 133052920774802) (lf 6494001586253917896712) (lf 133052920774802) (lf 133052920774802)) (node (lf 680011) (lf 1098975076840013872) (lf 680011) (lf 680011)) (node (lf 1108019664322756792) (lf 8781713156148537688168) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954577) (lf 139649520484396) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893165191) (lf 846767998806310924) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 8560226089090658467876) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716705222821) (lf 127558315409512) (lf 101716705222821) (lf 101716705222821)) (node (lf 61028331806735) (lf 846777894545326094) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1071960076816597034) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 900827138461597726) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8707709976289488437388) (lf 15973638254) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134705007206549) (lf 107762072190996) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074417) (lf 134152364916786) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546515) (lf 92369177608216) (lf 10671546515) (lf 10671546515)) (node (lf 4228276263) (lf 6789203534629336137736) (lf 4228276263) (lf 4228276263)) (node (lf 1728667) (lf 134153036365940) (lf 1728667) (lf 1728667)) (lf 1711436586065756252))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020234789) (lf 131956428636256) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035271) (lf 8560081960708442816524) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 7674638259462424887334) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888523) (lf 3244399) (lf 24740957888523) (lf 24740957888523)) (node (lf 1342096881098178570) (lf 11006533668) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1712209) (lf 828750302298963988) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 846777896827027504) (lf 16175177901) (lf 16175177901))) (node (node (lf 114908697043081) (lf 14227767331) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819161231) (lf 6493893499862860808200) (lf 12819161231) (lf 12819161231)) (node (lf 1777863) (lf 1044925284241702948) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 134152767569976) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954912905) (lf 1134999473395925020) (lf 88520954912905) (lf 88520954912905)) (node (lf 16845873331) (lf 8560226073697495678984) (lf 16845873331) (lf 16845873331)) (node (lf 2072797) (lf 6789149506826970382372) (lf 2072797) (lf 2072797)) (lf 14093884496544902529118))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 14966390792) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769480) (lf 101164465455116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 107763280150566) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 14161412144) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448465) (lf 6494019607249497178132) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735783) (lf 8560172052492199690288) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 828750301493657608) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510288969) (lf 801734202898137130) (lf 6510288969) (lf 6510288969)) (node (lf 1040503) (lf 15839232108) (lf 1040503) (lf 1040503))) (node (node (lf 2080612379) (lf 1008919572671741980) (lf 2080612379) (lf 2080612379)) (node (lf 16912982188) (lf 6493920523659648335884) (lf 16912982188) (lf 16912982188)) (node (lf 123709622460577) (lf 6567833613938326896676) (lf 123709622460577) (lf 123709622460577)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 1597575) (lf 1597575)) (node (lf 88521357615247) (lf 131952670539816) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490495621) (lf 6493992581253686394892) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 101166076067876) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3424599) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 122606553661476) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906513037) (lf 90169483231246) (lf 15906513037) (lf 15906513037)) (node (lf 15638012073) (lf 9002812842170206535722) (lf 15638012073) (lf 15638012073))) (node (node (lf 1187857) (lf 1335324) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 1540179) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 846777894947979284) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 1098981675117740082) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 109960827043856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3422855189) (lf 8781397851398063046664) (lf 3422855189) (lf 3422855189)) (node (lf 614427) (lf 1044932980823097394) (lf 614427) (lf 614427)) (node (lf 8523849851) (lf 130857722298476) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 4630683653) (lf 4630683653)) (node (lf 123156108132504) (lf 131954818023496) (lf 123156108132504) (lf 123156108132504)) (node (lf 40136939708425) (lf 6567806579146423091212) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 127554355527716) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3342691) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160357) (lf 1826976) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465358) (lf 936852086116188174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 114360618450986) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040468651) (lf 720652915320127496) (lf 16040468651) (lf 16040468651)) (node (lf 9003002018649834406036) (lf 9003074038853966594068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 1062952878501363768) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31337759285257) (lf 7379472332187444281368) (lf 31337759285257) (lf 31337759285257)) (node (lf 466985) (lf 97865662087176) (lf 466985) (lf 466985)) (node (lf 9224371956932425629850) (lf 1044949473497514064) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139105067245757))) (node (node (node (lf 2617368583) (lf 3309867) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035269) (lf 6789203536828359393292) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 9002812839971183280166) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1342130965958639626) (lf 1004399485067329574) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192783) (lf 1062937482922655764) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 9002839867066505691184) (lf 16980484269) (lf 16980484269))) (node (node (lf 97317584773257) (lf 15033172003) (lf 97317584773257) (lf 97317584773257)) (node (lf 855780697633505422) (lf 6124985639985762959368) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2023635) (lf 11007164452) (lf 2023635) (lf 2023635)) (node (lf 8389566579) (lf 1044942878306795588) (lf 8389566579) (lf 8389566579))) (node (node (lf 119309428007061) (lf 1080958476085461020) (lf 119309428007061) (lf 119309428007061)) (node (lf 16845889715) (lf 129751499767816) (lf 16845889715) (lf 16845889715)) (node (lf 778271) (lf 8707610890496253411364) (lf 778271) (lf 778271)) (lf 115457101795695841518534718))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 116011094343692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695947) (lf 1062952875548573708) (lf 1695947) (lf 1695947)) (node (lf 13282128667113555558440) (lf 127554489745446) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 59926672416781) (lf 1062972119552196658) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353743) (lf 8707628896098669903892) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 8781587024572645507120) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 11879686313) (lf 1062937482117349384) (lf 11879686313) (lf 11879686313)) (node (lf 14564368585) (lf 1044928582776586282) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 114362363281476) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 1135030259721961500) (lf 10671579275) (lf 10671579275)) (node (lf 2089151) (lf 8707529812508821061644) (lf 2089151) (lf 2089151)) (node (lf 1013431976714698912) (lf 7674638258362913259556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227913))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 113260301500446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 765699906978791436) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 6789203550022498926628) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869320014209030) (lf 3359055) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 116009215361044) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027415749) (lf 107761535320076) (lf 14027415749) (lf 14027415749)) (node (lf 15638257865) (lf 846773498377797674) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956871) (lf 13087408144) (lf 9731956871) (lf 9731956871)) (node (lf 97318390292621) (lf 936849883133509688) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 846773496901402644) (lf 14027399313) (lf 14027399313)) (node (lf 17114718439) (lf 8781713125362212110384) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704425491) (lf 7822104113566684741648) (lf 5704425491) (lf 5704425491)) (node (lf 16174686353) (lf 846766899026231304) (lf 16174686353) (lf 16174686353)) (node (lf 15101272217) (lf 828759099197292592) (lf 15101272217) (lf 15101272217)) (node (lf 16443580633) (lf 8707908152260916215888) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 8191075032088930599054) (lf 8855446054063609479208) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 7231862344203410636812) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1062952877159186468) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 122607493185586) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298791108) (lf 9002776797980024717326) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449960491) (lf 8707691958588081111082) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 116561319460892) (lf 44531361898505) (lf 44531361898505)) (node (lf 130303739076749) (lf 14966882372) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 936852086518841364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 107764085456946) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 204823) (lf 138548129792016) (lf 204823) (lf 204823)) (node (lf 7852204053) (lf 8560054936911655288840) (lf 7852204053) (lf 7852204053)) (node (lf 2056413) (lf 1044936279357980728) (lf 2056413) (lf 2056413)) (lf 17114816755))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 131955220676686) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 8707628891700623392780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 6494019617145101828134) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 128105521160329) (lf 1004399484933111844) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967695) (lf 129751902421006) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177963) (lf 134151828045866) (lf 16175177963) (lf 16175177963))) (node (node (lf 97316511015049) (lf 13087637548) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583345) (lf 6789032397843495747592) (lf 16040583345) (lf 16040583345)) (node (lf 729111) (lf 765702107344224292) (lf 729111) (lf 729111)) (node (lf 1085498367919390896) (lf 8707746009480191049784) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330573028832560971784) (lf 131951596797976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416516248) (lf 882808890184990728) (lf 12416516248) (lf 12416516248)) (node (lf 6241820701) (lf 15570567272) (lf 6241820701) (lf 6241820701)) (lf 1139548161054703836))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (node (lf 1026913085091496068) (lf 1004399483054063624) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 119311039013001) (lf 97865930522636) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 8781478932684030279718) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400971) (lf 14161362986) (lf 1400971) (lf 1400971)) (node (lf 62127843385361) (lf 6567779561946705330196) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 1062952877964492848) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674566190327676371080) (lf 16107462768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1450033) (lf 8707529810309797806088) (lf 1450033) (lf 1450033)) (node (lf 2023623) (lf 103365234393126) (lf 2023623) (lf 2023623)) (node (lf 16980549875) (lf 1071971073140834384) (lf 16980549875) (lf 16980549875))) (node (node (lf 6789122479188201341064) (lf 16107044892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855787295240175770) (lf 6789041407241773760524) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 6789167521225479897124) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1138821) (lf 1138821)) (node (lf 1279072873654419468) (lf 138549069316126) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734143692805) (lf 882793497290637324) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 97867541135396) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499207) (lf 3244369) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786647049) (lf 122608164175892) (lf 26940786647049) (lf 26940786647049)) (node (lf 13624713357) (lf 130851279847436) (lf 13624713357) (lf 13624713357)) (node (lf 132506789388457) (lf 8707655929791062081578) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892722831) (lf 13087473688) (lf 13892722831) (lf 13892722831)) (node (lf 130303739125925) (lf 116012436914256) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353737) (lf 6789203541226405904404) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 134152230699056) (lf 1974385) (lf 1974385))) (node (node (lf 1946329093) (lf 86871082516496) (lf 1946329093) (lf 1946329093)) (node (lf 132503030800529) (lf 8781388844198808289288) (lf 132503030800529) (lf 132503030800529)) (node (lf 761931) (lf 1044931881311469616) (lf 761931) (lf 761931)) (node (lf 135256306680024) (lf 129756331606096) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 90169349013516) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 8707718976887310499876) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 116012436684880) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970471896088716) (lf 96766553096206) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726059) (lf 936852087995236394) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 139651063988252) (lf 44533509398541) (lf 44533509398541)) (node (lf 8707655931444491223180) (lf 1099008065611399276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704738771141) (lf 8707718968091217477652) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 9003074055346641010738) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 8855446040869469945872) (lf 10268893331) (lf 10268893331)) (node (lf 3825623079) (lf 7674638242969750470664) (lf 3825623079) (lf 3825623079)) (node (lf 1826971) (lf 114361827065936) (lf 1826971) (lf 1826971)) (lf 2056427))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 131955623329876) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 6789194529629104635916) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 93469628776486) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 1044951123033391140) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8781650092566125297806) (lf 765699907515662356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 8707664940288851722288) (lf 16175177957) (lf 16175177957))) (node (node (lf 114910844559503) (lf 13825761358) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819193999) (lf 8707493781512778776584) (lf 12819193999) (lf 12819193999)) (node (lf 103367511432038938879508502) (lf 103365100175396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 127555697705016) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954929289) (lf 10603446300) (lf 88520954929289) (lf 88520954929289)) (node (lf 16845889725) (lf 1071960074534895624) (lf 16845889725) (lf 16845889725)) (node (lf 16980386013) (lf 16375873652) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700))) (node (node (node (lf 11208417415) (lf 3375413) (lf 11208417415) (lf 11208417415)) (node (lf 11342766215) (lf 1044957718224109576) (lf 11342766215) (lf 11342766215)) (node (lf 7969930299079227113608) (lf 8707691942095406694412) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1044938478783889446) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940485) (lf 3416479) (lf 9731940485) (lf 9731940485)) (node (lf 26941055131661) (lf 122608164405296) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 9002749779680795328532) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735787) (lf 8707718983484380266544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252833928) (lf 16912769148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695639569) (lf 747685508200841224) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288981) (lf 1098969579281874982) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 15570796648) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161576584) (lf 954873077803057180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126003272882405530) (lf 720657313635139596) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1585320401457348688) (lf 8707628904894762926116) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 113260972589096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940565910645915652) (lf 10738565132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 8707691955289546227748) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 14161182740) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027366541) (lf 792721504877281294) (lf 14027366541) (lf 14027366541)) (node (lf 16175145161) (lf 7231925411090868355114) (lf 16175145161) (lf 16175145161))) (node (node (lf 13892706439) (lf 1135014318682636312) (lf 13892706439) (lf 13892706439)) (node (lf 103915728511141) (lf 129757338894444) (lf 103915728511141) (lf 103915728511141)) (node (lf 8855446076609906933904) (lf 8707664924895688933396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913489) (lf 8707691962986127622194) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83572884127876) (lf 9297915697060171284496) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825623077) (lf 6567788562548890320904) (lf 3825623077) (lf 3825623077)) (node (lf 1007699) (lf 11812470832) (lf 1007699) (lf 1007699)) (node (lf 135255501242552) (lf 129757942218856) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 113263120072776) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486430125394151096454) (lf 8560036924712169029644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 114360215797796) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 97318121808009) (lf 129756533358700) (lf 97318121808009) (lf 97318121808009)) (node (lf 43435743043599) (lf 101164599672846) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 12617859114) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879669927) (lf 15973736558) (lf 11879669927) (lf 11879669927)) (node (lf 134704470204565) (lf 114359142055956) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 882808893406216248) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546503) (lf 7822176175558769311768) (lf 10671546503) (lf 10671546503)) (node (lf 7986372647) (lf 8560090965708674318344) (lf 7986372647) (lf 7986372647)) (node (lf 2056395) (lf 1540256) (lf 2056395) (lf 2056395)) (lf 1711436586065690716))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 55528357437477) (lf 138553498501216) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 8707655913298387664908) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 8560081975002093977638) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559941) (lf 3342703) (lf 15944059559941) (lf 15944059559941)) (node (lf 1342130966025822242) (lf 14161313828) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 53331750412361) (lf 103364831641620) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484325) (lf 7674674293757002055728) (lf 16980484325) (lf 16980484325))) (node (node (lf 97317584773261) (lf 14228414548) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040583335) (lf 846754804398145544) (lf 16040583335) (lf 16040583335)) (node (lf 2023641) (lf 1062939682751217700) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 882809993186279486) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349909) (lf 1144006672784883740) (lf 101715631349909) (lf 101715631349909)) (node (lf 12684976283) (lf 114358336749576) (lf 12684976283) (lf 12684976283)) (node (lf 794719) (lf 846768000416923684) (lf 794719) (lf 794719)) (lf 14093884496544902398014))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 122606285062156) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 882808890453426188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040712) (lf 8560226090190170095654) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 14966718512) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573321) (lf 6567806583544469602324) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 107763951239216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 17047249022) (lf 10403094675) (lf 10403094675)) (node (lf 1369155862660481040) (lf 103364831543304) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6510288921) (lf 828755800662409258) (lf 6510288921) (lf 6510288921)) (node (lf 2023667) (lf 15973449838) (lf 2023667) (lf 2023667))) (node (node (lf 1946378259) (lf 1080977167783411740) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 6567707499954620760076) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 6789194542823244169252) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 1204363) (lf 1204363)) (node (lf 105014166282395) (lf 138549740404776) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111478853765) (lf 6567779557548658819084) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 855787294299766820) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3473751) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 122606687879206) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611397) (lf 846767998940528654) (lf 15906611397) (lf 15906611397)) (node (lf 8855486620552901755048) (lf 97867943788586) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9346855575561) (lf 548892) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304812916909) (lf 1728700) (lf 130304812916909) (lf 130304812916909)) (node (lf 1990867) (lf 8707691946493453205524) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 12617924658) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116558232961156) (lf 113259361976336) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852154917) (lf 91268592222216) (lf 7852154917) (lf 7852154917)) (node (lf 1007643) (lf 1062947379332612146) (lf 1007643) (lf 1007643)) (node (lf 17114833147) (lf 134156257230956) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 123156108132496) (lf 138551887888456) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874309) (lf 6789167508031340363788) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 9003074047650059616292) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 950350791846445092) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 1044938477173276686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 127554758180906) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520417992845) (lf 13087604776) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819243175) (lf 6051162634893771505672) (lf 12819243175) (lf 12819243175)) (node (lf 9002984002601856041108) (lf 129752305074196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 1071960077756121144) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330428896601853558792) (lf 109961363914776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466969) (lf 846777894142672904) (lf 466969) (lf 466969)) (node (lf 6510321749) (lf 13959954512) (lf 6510321749) (lf 6510321749)) (lf 139104664527069))) (node (node (node (lf 4765048839) (lf 3326251) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 139654889193596) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 7231925394598193938444) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 846777896155938854) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417387) (lf 116011094556710) (lf 1417387) (lf 1417387)) (node (lf 53331750412305) (lf 1071944682177413140) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 101166881374256) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114909770817673) (lf 15033720928) (lf 114909770817673) (lf 114909770817673)) (node (lf 1071961176731369638) (lf 6567707497755597504520) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728663) (lf 765703206855852070) (lf 1728663) (lf 1728663)) (node (lf 7852679253) (lf 1071964476071067716) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715631349897) (lf 13422362652) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819194011) (lf 130851011411976) (lf 12819194011) (lf 12819194011)) (node (lf 1843423) (lf 8781397866791225835556) (lf 1843423) (lf 1843423)) (lf 1148555360443678942))) (node (node (node (lf 79790579942186610048679940) (lf 3375433) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 1062972117002059788) (lf 57727112241189) (lf 57727112241189)) (node (lf 1925323) (lf 1071960074803331084) (lf 1925323) (lf 1925323)) (node (lf 13282160193960348811304) (lf 129753513033766) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9961593097067841052678) (lf 3473791) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 59926403915789) (lf 14161428530) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573265) (lf 9002776801278559600660) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 114361021104176) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 1144030866671910996) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 10738532360) (lf 11879686289) (lf 11879686289)) (node (lf 1777877) (lf 1062942981286101034) (lf 1777877) (lf 1777877)) (node (lf 17114783975) (lf 127556503011396) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 1144037459110920220) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 9002677717688710758412) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976446263456) (lf 8560081973902582349860) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293449))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 90119) (lf 90119)) (node (lf 1279072873654468628) (lf 116558836432926) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 792721504743063564) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 846774597486788644) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869320014209028) (lf 3457359) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 122606285127700) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513099) (lf 114358605185036) (lf 15906513099) (lf 15906513099)) (node (lf 15638257833) (lf 7010555475006696325162) (lf 15638257833) (lf 15638257833))) (node (node (lf 113809185431687) (lf 107212584484888) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577771) (lf 14161477688) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079633) (lf 8707655917696434176020) (lf 16175079633) (lf 16175079633)) (node (lf 16040911055) (lf 9003074054247129382960) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946361877) (lf 9663905808) (lf 1946361877) (lf 1946361877)) (node (lf 97318390276241) (lf 7231862342004387381256) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777865) (lf 103365905481776) (lf 1777865) (lf 1777865)) (node (lf 16443580601) (lf 8781695128555888640080) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 109962706092076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 8560027917512914272268) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1071960076413943844) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 14161510560) (lf 101716705222823) (lf 101716705222823)) (node (lf 990906280788394124) (lf 93468018163726) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040960235) (lf 9002839863767970807850) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 123158389325852) (lf 44533509398543) (lf 44533509398543)) (node (lf 130304812884109) (lf 14966980688) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762089264516544363790356) (lf 1098981673104474132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 114361155321906) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 188435) (lf 139647641436176) (lf 188435) (lf 188435)) (node (lf 7852040213) (lf 93467615510536) (lf 7852040213) (lf 7852040213)) (node (lf 1810587) (lf 1062950677867495480) (lf 1810587) (lf 1810587)) (lf 17114816747))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 138552290541646) (lf 352291) (lf 352291)) (node (lf 99135754491495030974873608) (lf 9002776796880513089548) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676901) (lf 6789167522324991524902) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 6789194545579406164104) (lf 116011094540324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131405532684431) (lf 130851414065166) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 6789203556619568693296) (lf 16980484331) (lf 16980484331))) (node (node (lf 114908697059465) (lf 13423108168) (lf 114908697059465) (lf 114908697059465)) (node (lf 16040468623) (lf 846753704886501384) (lf 16040468623) (lf 16040468623)) (node (lf 974919) (lf 792723705108496420) (lf 974919) (lf 974919)) (node (lf 1085498367650955440) (lf 107764488110136) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88520954929301) (lf 138548666662936) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819341491) (lf 936852085713534984) (lf 12819341491) (lf 12819341491)) (node (lf 8389369885) (lf 1071986464424575084) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703804))) (node (node (node (lf 10134610055) (lf 3244337) (lf 10134610055) (lf 10134610055)) (node (lf 1026915284114751620) (lf 116011094310920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 846777894411108364) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940491) (lf 3219847) (lf 9731940491) (lf 9731940491)) (node (lf 1925291) (lf 14966669354) (lf 1925291) (lf 1925291)) (node (lf 62128917192721) (lf 6789140490831622602772) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324303) (lf 1071960077219250224) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26941055115281) (lf 9002677715489687502856) (lf 26941055115281) (lf 26941055115281)) (node (lf 1630359) (lf 936839992696242214) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 13960183888) (lf 16443662549) (lf 16443662549))) (node (node (lf 7969714099905612644488) (lf 16912449564) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004373065187498) (lf 846754804666581004) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944728738600517712) (lf 846770199440212004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 1044923083876270092) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876131) (lf 846777896021721124) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325703) (lf 3293521) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128485) (lf 950367283447365652) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906463885) (lf 134149814779916) (lf 15906463885) (lf 15906463885)) (node (lf 15638241481) (lf 9002803834970951778346) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480971) (lf 900827138058944536) (lf 10671480971) (lf 10671480971)) (node (lf 103915460059277) (lf 122609506680912) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085524113) (lf 846774596413046804) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946281) (lf 846777896961245234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704491029) (lf 92368640737296) (lf 5704491029) (lf 5704491029)) (node (lf 1080961228892078224) (lf 90169080578056) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1007709) (lf 1062946279820984368) (lf 1007709) (lf 1007709)) (node (lf 135256306679992) (lf 130855843250256) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 131952938975276) (lf 88521357598865) (lf 88521357598865)) (node (lf 13490512007) (lf 6494001588452941152268) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 104464611000356) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 122609506451536) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970472298741900) (lf 8707664921597154050062) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16846282987) (lf 1044938479052324906) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 10940039198) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709976289488486540) (lf 15839518828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704738771093) (lf 104463537258516) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107185) (lf 129754318340146) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671562903) (lf 10200776728) (lf 10671562903) (lf 10671562903)) (node (lf 4228325415) (lf 8560081958509419560968) (lf 4228325415) (lf 4228325415)) (node (lf 1728715) (lf 127555966599272) (lf 1728715) (lf 1728715)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 138552693194836) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 846773496364531724) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 6789194543922755797030) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944059559947) (lf 3342701) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560118009301034107016) (lf 1044957720103157796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092566125265038) (lf 792721505279934484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 9002812845468741419056) (lf 16980517101) (lf 16980517101))) (node (node (lf 88520417976457) (lf 13825065027) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040583339) (lf 76974940848136) (lf 16040583339) (lf 16040583339)) (node (lf 1777875) (lf 882795697656070180) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 9003074058645175894072) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715631349911) (lf 11274616860) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685041835) (lf 12617580552) (lf 12685041835) (lf 12685041835)) (node (lf 1810645) (lf 6272640672762163413028) (lf 1810645) (lf 1810645)) (lf 1139544861982818492))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 1098994316682887176) (lf 15503532199) (lf 15503532199)) (node (lf 8560226109437932765320) (lf 8781478918390379118604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1071960076548161574) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611021453) (lf 3441021) (lf 11611021453) (lf 11611021453)) (node (lf 59926672416811) (lf 1044957720908464176) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206735) (lf 90169885884436) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090831) (lf 104465416306736) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (node (lf 1369121227708629008) (lf 765699906710355976) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5973385289) (lf 11141382182) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980628) (lf 1071986466303623276) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969822190145161560200) (lf 1008916274136809500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004372394033306) (lf 6051198665889813790732) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457315920) (lf 9002776810074652622884) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 116559507521576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14295834821) (lf 6125057699778824273932) (lf 14295834821) (lf 14295834821)) (node (lf 1892515) (lf 8781478931584518651940) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3490133) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061833) (lf 14966489108) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611409) (lf 10738581518) (lf 15906611409) (lf 15906611409)) (node (lf 16175145129) (lf 8560090984400371990570) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892837519) (lf 107212987154460) (lf 13892837519) (lf 13892837519)) (node (lf 97318390243469) (lf 130856045215854) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 9002812830075578630164) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 9002839868166017318962) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954846693886673028) (lf 94567664025616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825623061) (lf 846767998537875464) (lf 3825623061) (lf 3825623061)) (node (lf 679963) (lf 828760198708920370) (lf 679963) (lf 679963)) (node (lf 134155989614776) (lf 130857453863016) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 4630618117) (lf 4630618117)) (node (lf 88521290481808) (lf 116561655005256) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 91268860657676) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 8707908128071660404772) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 128104984289445) (lf 134154579869812) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 855787292823371790) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 8707718980185845383210) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750792) (lf 1080971123556745246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819243179) (lf 16376291444) (lf 12819243179) (lf 12819243179)) (node (lf 9003002018649834406084) (lf 8707908119275567382548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 936852088934760504) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 711652314142883974) (lf 9297915701458217795608) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228177943) (lf 8707664918298619166728) (lf 4228177943) (lf 4228177943)) (node (lf 1663131) (lf 1062957274937262148) (lf 1663131) (lf 1663131)) (lf 1711436585663037532))) (node (node (node (lf 2617319431) (lf 3195179) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 9002803818478277361676) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 96768163708966) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994736873683535806474) (lf 11006631972) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434569) (lf 855771900063236116) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590573) (lf 8560118009296671146032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114909770817677) (lf 14227767363) (lf 114909770817677) (lf 114909770817677)) (node (lf 16040386703) (lf 78074452492296) (lf 16040386703) (lf 16040386703)) (node (lf 1777815) (lf 1071946882005975076) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 12752224318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094446217) (lf 11543085084) (lf 101715094446217) (lf 101715094446217)) (node (lf 16845873323) (lf 8781695088973470040072) (lf 16845873323) (lf 16845873323)) (node (lf 778319) (lf 7674593222366639472676) (lf 778319) (lf 778319)) (lf 14093884496544365527102))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663461) (lf 1004392886252634124) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 936852085981970444) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 114360350015526) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055082509) (lf 116011094655026) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595529) (lf 6789167512429386874900) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 8560226095687728234544) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 954873085252239432) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660448272) (lf 936836692550746120) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5973286937) (lf 103365502828586) (lf 5973286937) (lf 5973286937)) (node (lf 2089207) (lf 16376103028) (lf 2089207) (lf 2089207))) (node (node (lf 1946378251) (lf 1008922871206674460) (lf 1946378251) (lf 1946378251)) (node (lf 8523341855) (lf 6789068428839538032652) (lf 8523341855) (lf 8523341855)) (node (lf 8302034753247350751392) (lf 846773497975144484) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178761)))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 1335435) (lf 1335435)) (node (lf 88521357582479) (lf 139649252048936) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369674949) (lf 6789140486433576091660) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 882808892064038948) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3490135) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824421) (lf 116010289201200) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832672909) (lf 6567806580245934718990) (lf 14832672909) (lf 14832672909)) (node (lf 1925227) (lf 846777896424374314) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854093) (lf 1597468) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304007577741) (lf 1540191) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 9002839851673342902292) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 104465550524466) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116558434312324) (lf 116557896908816) (lf 116558434312324) (lf 116558434312324)) (node (lf 7852154901) (lf 6494019600652427411464) (lf 7852154901) (lf 7852154901)) (node (lf 1827037) (lf 11946688562) (lf 1827037) (lf 1827037)) (lf 16980599027))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837821472912) (lf 139651399532616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 846770197829599244) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 129753378816036) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 101716705222793) (lf 1004393987374891044) (lf 101716705222793) (lf 101716705222793)) (node (lf 100949364644899552838074382) (lf 1062952875682791438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144620) (lf 9003074050948594499626) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 97316511015053) (lf 11543085091) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879637135) (lf 6124949611188743929864) (lf 11879637135) (lf 11879637135)) (node (lf 9003002017000365523092) (lf 130851816718356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 1098981675520393272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573011789929414664) (lf 113259898847256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825541145) (lf 8707691939896383438856) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 1062977066146562152) (lf 8389402717) (lf 8389402717)) (lf 139104664527037))) (node (node (node (lf 9597689991) (lf 3391789) (lf 9597689991) (lf 9597689991)) (node (lf 774711505958748292) (lf 122606285029384) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119310502109321) (lf 8560090967907697573900) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 7674674288259443916838) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605194) (lf 3506545) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11611234443) (lf 1044957720237375526) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434513) (lf 10738630676) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 882808892869345328) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 15033172035) (lf 114910844559497) (lf 114910844559497)) (node (lf 1071953479747289230) (lf 6789068426640514777096) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1827015) (lf 792724804620124198) (lf 1827015) (lf 1827015)) (node (lf 8389566565) (lf 13154877508) (lf 8389566565) (lf 8389566565))) (node (node (lf 119307817394313) (lf 13825064988) (lf 119307817394313) (lf 119307817394313)) (node (lf 16845889707) (lf 134149546344456) (lf 16845889707) (lf 16845889707)) (node (lf 1827023) (lf 91270471270436) (lf 1827023) (lf 1827023)) (lf 1148555360443547838))) (node (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 1098994316951322636) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663115) (lf 12617613324) (lf 1663115) (lf 1663115)) (node (lf 13282160193960214593576) (lf 134151559610406) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068532859376786292772) (lf 14966734898) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132505178595473) (lf 93468420816916) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 8707908134668730171440) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 6125057697579801018376) (lf 16174686381) (lf 16174686381)) (node (lf 14564368537) (lf 1098971778305130538) (lf 14564368537) (lf 14564368537)) (node (lf 16577896681) (lf 129755526299716) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269907) (lf 92369580261406) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 81373255860236) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 8707655926492527198244) (lf 843877) (lf 843877)) (lf 3326217))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 123155906297886) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 828750301762093068) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8707664933691781955620) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432583) (lf 3490127) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 950356288330924052) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027415693) (lf 127552744914956) (lf 14027415693) (lf 14027415693)) (node (lf 128108608430249) (lf 7231916403891613597738) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671497359) (lf 878288798956634136) (lf 10671497359) (lf 10671497359)) (node (lf 103915460059301) (lf 14966784056) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206673) (lf 9002803822876323872788) (lf 15101206673) (lf 15101206673)) (node (lf 17114718415) (lf 129754184122416) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 927820693310242832) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 8560027915313891016712) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564270233) (lf 882802294725836848) (lf 14564270233) (lf 14564270233)) (node (lf 16443449529) (lf 127557308317776) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1089541) (lf 3375389) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104910) (lf 113261241024556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899528711) (lf 8707601870102859120652) (lf 4899528711) (lf 4899528711)) (node (lf 7315726437) (lf 1098981674178215972) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 14966816928) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062963874826322060) (lf 846773496498749454) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16846266603) (lf 101166478721066) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 131954482479132) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936768500368374268044) (lf 1099005866588143720) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 12617678868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 8707908135768241799218) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 253975) (lf 7822320286348798918672) (lf 253975) (lf 253975)) (node (lf 1387139474911428628) (lf 846773496096096264) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1827019) (lf 12349341752) (lf 1827019) (lf 1827019)) (lf 2089211))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 139651802185806) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 93467883945996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 846770199574429734) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 8560118009301034123428) (lf 122608164306980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297862) (lf 738678309751390228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 7231925414389403238448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97317584773263) (lf 13423370312) (lf 97317584773263) (lf 97317584773263)) (node (lf 11476983951) (lf 7231754255613330292744) (lf 11476983951) (lf 11476983951)) (node (lf 581655) (lf 801730904363253796) (lf 581655) (lf 581655)) (node (lf 1085497268139327664) (lf 114361557975096) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819341483) (lf 1044938476770623496) (lf 12819341483) (lf 12819341483)) (node (lf 15101305045) (lf 15839002732) (lf 15101305045) (lf 15101305045)) (lf 1139548161054572732))) (node (node (node (lf 11208351879) (lf 3309873) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 122608164077576) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 7231952416195958210572) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 882808892198256678) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3375485) (lf 11610988683) (lf 11610988683)) (node (lf 1417261) (lf 950357389721616432) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 846766899831537684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438291535) (lf 1098981674983522352) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695672361) (lf 81372987424776) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023575) (lf 1044926383753330726) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 1062977068025610344) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 17046683676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004373065187482) (lf 7674485122781442850828) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 12986944728738600517712) (lf 7010528450110397169700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 94569274638376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940559313576148996) (lf 1062937482385784844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 7674674287159932289060) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3342673) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833158153) (lf 1062965520469164052) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832771269) (lf 738678309348737038) (lf 14832771269) (lf 14832771269)) (node (lf 15638241449) (lf 96768432144426) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124955787) (lf 954870333587488792) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812884139) (lf 127557510332520) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178546321) (lf 7231925398996240449556) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 7231952437086679138354) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235091) (lf 7822176171160722800656) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 6272640657369000624136) (lf 16308920467) (lf 16308920467)) (node (lf 761883) (lf 1071953479075741744) (lf 761883) (lf 761883)) (node (lf 135256306548920) (lf 134154378182736) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954585) (lf 138550008840236) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 6789149493632830849036) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 107763145932836) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 3539297) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 127557510103144) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 97866064740366) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1062952877561839658) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035244958226898321416) (lf 13087522846) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8707709974640019669132) (lf 15972810835) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510330671253) (lf 8707745989688981749780) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 130853829984306) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 86871619387416) (lf 10268893319) (lf 10268893319)) (node (lf 7986470969) (lf 96766150443016) (lf 7986470969) (lf 7986470969)) (node (lf 2056403) (lf 129754989854828) (lf 2056403) (lf 2056403)) (lf 1711436586065756268))) (node (node (node (lf 13221798021) (lf 3309863) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 7674638245168773726220) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 846773498109362214) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740152582155) (lf 3162479) (lf 24740152582155) (lf 24740152582155)) (node (lf 1400875) (lf 1062972118612672548) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 801728704534691860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 97868346441776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316510998665) (lf 13826023502) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040419471) (lf 720654014831771656) (lf 16040419471) (lf 16040419471)) (node (lf 1827033) (lf 936838893184614436) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 954855485616750620) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685041819) (lf 104462731952136) (lf 12685041819) (lf 12685041819)) (node (lf 16980353237) (lf 6494001601647080685604) (lf 16980353237) (lf 16980353237)) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 9127485448) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 9002839847275296391180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 12617826342) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 3506557) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 1098994319367241776) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948559) (lf 8560036929110215540756) (lf 16174948559) (lf 16174948559)) (node (lf 16175194347) (lf 7674728336952530599984) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 16913031292) (lf 3422724115) (lf 3422724115)) (node (lf 1369155862660481064) (lf 792721504474628104) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 5973385241) (lf 792727003643379754) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 1099008064067895404) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 954876376337989660) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 6272559594774731063308) (lf 16980091053) (lf 16980091053)) (node (lf 123709890896033) (lf 93469494558756) (lf 123709890896033) (lf 123709890896033)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 1335431) (lf 1335431)) (node (lf 88521357615255) (lf 123156577386536) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369576645) (lf 6272631652368769122316) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 9002839860469435924516) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3359063) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728186064937) (lf 116009483894820) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832771213) (lf 846766899428884494) (lf 14832771213) (lf 14832771213)) (node (lf 132506789159081) (lf 8707664936990316838954) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600770206283894702214) (lf 286748) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 134154580099188) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 97866467393556) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 101167015591986) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 116558434312338) (lf 7600833256674315042832) (lf 116558434312338) (lf 116558434312338)) (node (lf 7852204083) (lf 8560036922513145774088) (lf 7852204083) (lf 7852204083)) (node (lf 1007691) (lf 103366039699506) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 134155988795496) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837821472912) (lf 123158724870216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259987013) (lf 6494019602851450667020) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 8781695104366632828964) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 101716168319113) (lf 1728672) (lf 101716168319113) (lf 101716168319113)) (node (lf 100948774286038799349235726) (lf 882808890587643918) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 107763548586026) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 1144021518340046878) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879669903) (lf 5239505895649074839560) (lf 11879669903) (lf 11879669903)) (node (lf 8117540287063797563540) (lf 127553281785876) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 1044938479991849016) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 9002812823478508863496) (lf 1515577) (lf 1515577)) (node (lf 2056347) (lf 13154648132) (lf 2056347) (lf 2056347)) (lf 139105067245805))) (node (node (node (lf 4764803079) (lf 3244331) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 138554572243056) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311039013061) (lf 96766418878476) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 8560090982201348735014) (lf 7986798631) (lf 7986798631))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736873683535806474) (lf 14966620196) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523123217) (lf 1044923084413141012) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676909) (lf 8707691961886615994416) (lf 15906676909) (lf 15906676909))) (node (node (lf 114910844559501) (lf 14228676692) (lf 114910844559501) (lf 114910844559501)) (node (lf 16040583311) (lf 720657313366704136) (lf 16040583311) (lf 16040583311)) (node (lf 1728711) (lf 1098968479770247204) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 936856487249707076) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 900814488306286620) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819259563) (lf 127552476479496) (lf 12819259563) (lf 12819259563)) (node (lf 1040479) (lf 8560036937906308562980) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 1004396184787566604) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181295691) (lf 1044938477039058956) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 8781695105466144456742) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961376916589078724614) (lf 3408255) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926672416805) (lf 1062965522482430002) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858284177) (lf 846770198366470164) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 8707800048277673082928) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 1135017070347386952) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914660876304) (lf 1044923083607834632) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272277) (lf 882798996190953514) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 134153170223166) (lf 2023655) (lf 2023655))) (node (node (lf 10671579283) (lf 1144030862041055260) (lf 10671579283) (lf 10671579283)) (node (lf 1564831) (lf 846758103201513484) (lf 1564831) (lf 1564831)) (node (lf 1013431976714764448) (lf 7010555471708161441828) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211529)))) (node (node (node (node (lf 1597579) (lf 3424537) (lf 1597579) (lf 1597579)) (node (lf 105014166282383) (lf 7822320299542938452008) (lf 105014166282383) (lf 105014166282383)) (node (lf 14295801989) (lf 846766899294666764) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 936852087592583204) (lf 1990819) (lf 1990819))) (node (node (lf 92919001391241) (lf 3539287) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 122607358967856) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906414733) (lf 6789167509130851991566) (lf 15906414733) (lf 15906414733)) (node (lf 7449976939) (lf 7231952432688632627242) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 109964249595932) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915460010125) (lf 1827004) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 101165002326036) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 8707746006181656166450) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 123154966773776) (lf 1237015) (lf 1237015)) (node (lf 3825508373) (lf 6789167505832317108232) (lf 3825508373) (lf 3825508373)) (node (lf 1810643) (lf 103366442352696) (lf 1810643) (lf 1810643)) (lf 16980599019))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 123156108083344) (lf 116562057658446) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259970569) (lf 7010528436916257636364) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 130852890460196) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 128105521225897) (lf 1004396186398179364) (lf 128105521225897) (lf 128105521225897)) (node (lf 131405666967751) (lf 1071960074937548814) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590572) (lf 129753781469226) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114908697059469) (lf 11544059948) (lf 114908697059469) (lf 114908697059469)) (node (lf 16040468647) (lf 6272523563778688778248) (lf 16040468647) (lf 16040468647)) (node (lf 729159) (lf 134150351650836) (lf 729159) (lf 729159)) (node (lf 1085498367919587504) (lf 12617973816) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573028832560988180) (lf 116558433779736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825541145) (lf 9002839845076273135624) (lf 3825541145) (lf 3825541145)) (node (lf 6510321693) (lf 1071984265401319528) (lf 6510321693) (lf 6510321693)) (lf 139104664395965))) (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (node (lf 1026915284316102818) (lf 950349690455752712) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128106595131529) (lf 8707664920497642422284) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8560118003799113007142) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772000427) (lf 122608164356138) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192777) (lf 6272631656766815633428) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 936852088397889584) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114910844690577) (lf 15033983072) (lf 114910844690577) (lf 114910844690577)) (node (lf 1071961176731369614) (lf 846758102933078024) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2023647) (lf 801732003874881574) (lf 2023647) (lf 2023647)) (node (lf 8389566549) (lf 1044949475376562256) (lf 8389566549) (lf 8389566549))) (node (node (lf 119309428072601) (lf 14227767324) (lf 119309428072601) (lf 119309428072601)) (node (lf 12013887643) (lf 720654015100207116) (lf 12013887643) (lf 12013887643)) (node (lf 2089183) (lf 6494019616045590200356) (lf 2089183) (lf 2089183)) (lf 1148555359906676926))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 14966423564) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197963) (lf 8707718963693170966540) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 6567833617236861780010) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 11068532859376786243596) (lf 116011094704184) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101206729) (lf 6567833605142233874452) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 8781695110963702595632) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 1144052856904466556) (lf 1220629) (lf 1220629)) (node (lf 11879653521) (lf 6272631650169745866760) (lf 11879653521) (lf 11879653521)) (node (lf 15101272265) (lf 11409817642) (lf 15101272265) (lf 15101272265)) (node (lf 16577896633) (lf 130855037943876) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 738678309214519308) (lf 565315) (lf 565315)) (node (lf 876645) (lf 9002803831672416895012) (lf 876645) (lf 876645)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p34293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42da89ac5db0a1615fc2f9513391f6221646d8884a2631664103512f830e06fa87ac5d907ea43d2896c479098d43063e990c10bd144ae2f083fb1f5117962b884df0bc944a60848fbaa24f146c2dc51258cc21a6a891c07517a544867ce8024a23f172428285f2a2271a248898622a23b068c0de511b8a8e06f288cc5db0b02429a88bc075037944560c28204a2271b043cf87c2a22318fc12f50f58f3243d47d0510f8ae213842f3510d8b9e14e2885c10b1f7544262df90b2a20f041c11f505d8a2e4172882d0b3034222bc108883d90de20f2881cd9f1b620e846a551018b92141c2fa50ff87e236ca87ec5bf0ae642cc0df90fb914e43e6470881ea1ef1ddc3b98622a1eb0f9485b50f391d623a43d950f18a96206c47a8896a1df17841fb8fa8a1db1784875c3f720f143a63d287a30c45439e28d87a30ea9439631c869a9fff145c7ff50cd8bbe4332871c1090991438628b85cd0a71437e28b85388a6b105429a50dd89e211e425250db8c721b6a86cc5170a6922ae45688aaa1af068c0df50d5a116207283ec1f1034241f410850d39f6206fa058c5df07fa1be43f040af815e002405850d18f4e177c1fe87dca19f172c3e350cd87fa1f82849c68921251e5632d86390f29432e78d8e291a4e0e4c0e98f3ea1931bfc3818622a12f061c378c515212d1bae37586f10c45431e2e98fa3114623d44198fa0a18b16240f350b18bb642c207ec1f901fa088a84ec56f0a2a4272861d09b0a4d42e62dd90b8a183228c85fc8f511e542f63cc8fa3114623d447990b6a1771e842e886cd0f9142e60c490a0a16f175c3b883f50fa542d61728622a16715cc2f450b18af6171c2fb50af8bb64262856c42908e13f067e087b0a15723ac47448ed91da224c29350a9912a22b447787b0a14f17242fb50a5831a149a851c7b11f823e8a449c8e11125428628a856b0a4e3f247d1509f91d223ac47b509d8a4e06fc84dc89111d6207284cc5812111425e293889311c220ac10250958f6217a47e0cfc111d1424e3ba85df0cfe188c3d286eb0fb5424628b876b0d5a188a847c7570f6142363b187670c45422e4758828a113172c2fb50878ace1e3a842c7a721070fe4840c5df0eea1f7283fc7990f6141f6102907b906623d44135079835a3ea27f4c5db1fd141de2bd878e84ab00ec12a50758b9a105429b507380fe212642488e30fe941c633586690ad101b6124866b00d941be16f8622904722b4411506d817e03c2835c13d01e141a61b69067919a2102832c56703d1418e2c487750f21418635182d4a0bf01942b44fdf8aa2154c7ef42d581720b5282ec5c70a71416e2c286990f21104e1ff8412a0b3122c2dc5057895a20fa82ac24d0e9e0e4243bc8a110ed414e80e883ea0a3123425085b8a09f1ef41f8504d854a09c2825c0450325412624e85b88d7f1a8435f442d885a0092823c0b701bd41161ff85210821308e1268c22a08702d408e80d6a0830134299819a8f2b1ca434d406d80da09c23c6c78d0aa61e5245fc8df117d40fe35286daa07b07fc0fe802490032394400503b8ba21f1a81cc8570fd63f9a3f2c7e5000d40de08e836ca06b07f41f350339092238c818c86106d91f9e3f38006a05f237c464502da01e0dd2815c3ff0c6a14842095029848e012c1324825893612242dc47f38fe620923e6c5b309511f163e285a30f99409e0368568a04b196c34d5023919a231a810c247008e0c7c12e501b8d42091480d485390a6238c438501f9002233647288628fdf1fbc466501d91c6212280dc0b71fda0b5a80cc247009e192c131484d918a1af23f5c7eb109922e680a86a110b6180c3f788b8a02f100c03484c50cca10ca80ac6a105a5404e35386a90b7140461b7900f9092238c430500d917619d2805c0b705d60b42804c2470e9e1924132800d0721401e425900591ca2152801c4ad0ffd4006200804f0c9610827ffc57b0a7512b64718852894f12b42d084a69ffb11f42544ffb81be3fe64658805914220127fbc8031feb237c43a4ff3848e013c32582609fe32324421c8df10853fbe3ff887101be063420948b58fd622d43014fed8d7a3fae42988e311893fa62e385770be93f9e122805904d13f9647a88329fc7015432882689fc3153c2a680c3018f031c2dc4fdf8bb617c43ed85b3098d220646d88809fbb176c28b85770ad12e1e1408275170d3f6e2ed85810bed3f662ed84ed08f213227ebc5c9047513362ee84cc9fab02fc18180f09fa71ab43844fd18f561ea43114fcf9f5608ac239c1f9004911b6239855108d91ab635786ad0b713f362c381e89f97161c0f54fc9914a19f647588908cf719f42fe867a9f8f07e40644fc58b7e080c2f38fc390523f0647588a49f7f11fc2674fbd9a9a0ac46c3488797fe0ac460247f18fe2221a7ddc5dd085211e427584c89f731e8416d83ef07d1133621484cc9f6f1e9c3ef4fb58bb613fc2e485f29f6711e42514fb1906623d440d4faf8b1207aa41dc7d307cb20ec45688fc83db1acc2dc41e383da15540f143e387ca16dc1f14fad8c9e1a8c3744fab836207dc11546c58d8a1b4c3114fa983f608927d3c5630aa602942374fa58e261c3c7b34fa38ba615ac2dd85e89f43069c1084f9f8ae617927cec0bd018216e2611c17507212e161208254968f2e14019802d168d2e1661180291709) (ReplayFast.packedGroup 6 0x176410851c78ae6179e2e985e682f31d3c0bc83908a6b15e42e68534a38b06b411247d78bae1f5a880c5db220141e62f09078a05700e48155061848a41827dbc5df1f6d3efe2ee8fbe84cb091c1324263848e098a210c40108411d5628d875482fb14740be425f848e097a130c24704c10976123825c84e3092413845f98bb617e22fbc5db0bed17d62ed85f48be7176c2f9453d8a2e14f229bc5170a6d14ee28b853a8993177426445fb8bb617ea219c4030865132e2ee84ca898f177426344cf8bba133a3f1c5df0fc51f6e2ef87da8fbf177c3ef4391849a0e42114c5e10451088e2f08222844b178411242278bc2089a3eec5df0fb91f862ef87e0a30b15fc8c251c38f3642027d5c5e11f5546de8db8a2ca383010c05651bf8cde1e32889c78f0f1a456c3b99112a37b161434987908457178411551bb8a062f4a8dcc20f0b3212da8dbc4d922da042c513509d89b242748b651b5802a06627cfc1a30ae6174c0e090fb1f3d46ce23c84a8a3631614349878aa35f03f401251ad807a029a8c5c15b015d3ed640f857b1f6941d650781c320ea462a8d3c5dd085215a283ac1c307e2469c40f857b0a2e36cc0e99074a35719bc22451a987460e9470651a7944a43fc0e18a0f23170fc41dc8f3ea1ff43fc0e18a2f07e2469c4ff81f121ea462a8d3c1db141e08b44ca8077179943fe0e190fea34b079c0f5818f227d03f62f080fca34711542b451a1a1ea28c2476c75f11d946162ed85c909fe17d240fc81f230a467e2c28fb4a33b176c2c2850b0bf54666281846aa30f079c0d69186a30b28ac0e18a2f0bd228a2817c6bd10eb40bc43a45e9831a17a2448c5670f2517a62b585c50ba617a445288eb1122459628a875f0a4d207e51481c3145e17145078a2522ca16242c089b71456061c03c85d3103d45965149185233242cc4dcc5c9145a176c50785f30a0e26541c6836b137121f643e881d037a151c0d0844713fe138c8b2519994524614512856d038628bc8cc822f233727fc0f886f18ebe1bc28ccca29214e46128cbc1f121e923b628a85c511d9465644a88eea14f176c853511f8eae1e32859c5db223d207e85988a711c2207c8c9c3bd037546460f88204a31f1d7c517518d8c7e1a6a8c2d1852317421451851898f3217143d85185838628bc512875f2309461e85e89fea25b15b422384230a8a10943e88a270dba13bc8965185838628bc3cc8a2b0ada171484ac5d3212923b63d8818d11d944262e99108a30713fc7f446f18b8a1bc28c0c1ad225545fe2e985e8905323ac414820a91d323ac47487b0a2fb17640d08210a2f7134c8ba5111848e44428bcc17f21bd1e7e3cf879d0c4521fe27884a290df238443f483190de20c28bbc5cb226923d60f8916891e723d42eb88f30fa542262ed9088a2e701b42b451518a8220ea883c17f031a441c51450e38bc210a427b90e2a13b0424513509981d60092292c5150a492e662f085cb0b0608bc2fb4539830e427227dc077026d0efe03b8bae838714e42e585db038608345079173136e068484c8581046a17cc2868511077e289451685750ce213ec5cc915089f726dc2ed85f70be608d4268850d09f62894513807922eb109422351738a72172c2ed8a0f0b0642642f982330a0a0e342ed9099046626542e585830be61414516836b1f6a289403b8baf03a2441c684818d145145c62bd910690671e4c32f85688a73070c0f885d90f4228ac2df8539136e42cc41988a28a73070c51581f10f42162429c883391ea20cc7d0516f831a081229cc5bf104e228c7d18a290a2e1da429c4fa18bb245a47d08a3107e642028b6c4df09b228947dd8a268de3063437847ed800e22843f6516b8f42452a882c5d92209452e1fc914a8a73173c29c51698bb20fd47d050a585362e3229cc20502fe14e20e1d0a5038627fa8b3cd0903a63b6a5ccc881104122564568894903321bc40c49b9941e02bc4dc8bae97172f545c5827b1731220e47a8882937301cc03b89b88d5300f407841c38bb6283c84c822f136e0ef42ed9099045e26dc5078231132a01cc2e58581127e250c0fd87a121861f0c1e186a88377070c2a181ba8d531e3c3c685590eee1dcc31c85b90d52188a861c7570ed228a40c285150b8615bc86181c2a2cb08c44ca50eb8bb608bc87550a5a14a27fa873c78b21ce424a8a5c5df2295458e2cd858d0409441e28b91068a6b145c29a51578a2e41d2852d1532149452e37c87de91b3236c46c50a5946228ac2e98a0f07720fdc8529156a10f155484350a58ee216fc2e981fb0bc206b483c822b045a03cc4ca8115144e136c85285eb114623d444188f322c228b4371914aa2c31e848afc5d122bb1b343e1515b8eee19fc3c550a58b7e174c3b48a290a2a15ac8528fc90bcd45662b4878b0d2610ca8abc9b7030a068c87e51558ba21f0a852c7570ed2429451450838f42420a8a9c7a107f642028a8c185037d44360f78204a20f1da48864fa98bc23ea4883822aa25f15bc897514f8ba21f228a6c5c5030a445486a81be9077175c41d514b8fa2165c25c514988f216e28a3c5b5095545162298568a183174c2de87992181233641788ad11dd20ee41d821090ab2154466836ca28705fc10251418afa438289fc093010e009289ec6ff227144ee212889791ea225c2a551398ef21dec31151378b36)) (q (ReplayFast.packedGroup 6 0x44563cd87da827704ec88a91a4a23b422c4715115a22a27544db857320fa229c87c9183237141f62df91c6827704ec2bd907d13aa04ec88e9115136e15cc8e388a721f2472e8e591b9a37206f28e5c9b7030a27528e0c5630f21445688a90fda1fa46927d0cfa122d21e6c51851bb8d321e328dcc1a3136d43f64ea9183136e15cc2df91c7114e43e40d190fca1af26dc1db90d6a30706144db511593aa04ec88e8071077a26dc4148a250aea445288ec57b0b7e41f288ac13b0af641f44db81a313aa26dc8e388a721f2443e0c290fd877606fa694c479099120a620a8828827734a409d89d5136e28a40c385c30ade141c84b8a2a9a5334a409d89d5136e28a40c385c30ade425e8e388a721f2447209dc9d5136e28a409d85070a0613c45158239144a289c21281a3030e170c2b791c7114a422c45188830ba6145484b8896a14312142dc50978ede1dc451890cd0dba12d47dac599040904ee09d8d29945610e62c083af8b9217ca09dc07113aa26dc51481870b8615bc28a83bd0ba6178c8e3823911462294453867d21f214942038829144a10e47da80eb0276068c8978897075e1dc451883fb1f5606546944fb593aa26dc0c3856f0b86471c452867d0a4a0ef403884071052289421f84a70d6e27544db85c3238e22a446c85e304720ef4083816506c60e2c3938a2c90531a64236450b908a201407043bd93aa207c2bd83bd132a20a428584d11fd228ac27084e509b6289420a8a2d144e1a4c4dcc42908d1142e50789b7077a265403989d5038628bc2e2881f13723ed42858a250aea173428284ef1456289c8e38425114e21bc87c8443080e4282285c99500e6142c8e04fb59052283c4db83bd132a01cc4ea81c3145e171440f8a2d071a0dac5b780af230646ec87e49b99052283c4db83bd132a01cc4ea81c3145e171440f8fe916ea28ac057910f238d20a61de823f105214144ea8fb5103e15ec4dc482993aa207c346c57b212d0ef688a89d5103e15ec1de8a2b0b8e17da1dec9d5038626dc5078a2f0b8a1a345128079105213441de4829a22a283c4db868d144a01e44ea81c3145e171440f857b1fd228ac8dc84d3144e173423c91cb094a428429b80cb103a05fc41451cba22a275440f8fe914561a3451291b909a6289c23c8a0f136e01e420f8b7b015a017403184c8a37344544ea881f1fd228ac50789b70d1a289403c81c3145e17141de5115936e1a345128a0f00f227540e18a2f0b8a445426891b90a22470651583bd877a3e7a8dcd115136e1a345128575141e01e44ea81c3145e171440f8a2d0ce246e420384d10b9a141c85091bb945643e445391c6a3731344224886f114e179c8d2c507145544564db868d144a275440f857b038628bc88a91a5212e28ac11c84d3144e042423c84cb0dba1bdc51887992212228c85f9090a34b44544db868d144a15d4507807913aa070c51785c5103e15ec8d2814102b2425c51591c7114e21bc87c91b90cde111c2248423084a101c51390a10b4213228dcca250aea01e43a391b90b9a42862bd90a10a6d46e651284070886108c21284890992289a8d2c07917a5445650789b70d1a289403c89d5103e28b488a8141029a469426a84df144e28ac7ec85cd08f2018c8e084a4a34b27540e183f11ec9464e01f80430a6d45b60318568a22b2894516881f0af62f4c26f907da12e28aa826c41d21b11a36281868d13aa207c50789b71fd228ac83e8693209a01c4884910f914e43e487ec57b22ae42860bf9192a0fb207c7f48a2b038628b48508dbb145a45b409c907ca1433fa4515857b1b7613645138415085211aa346c50313aa207c2bd893f12861a34349909d02b21d143a386a52142105429a84690eca428e2158622a1431904321878b0ac611a284ec69320991a364ea881f0af6425c0e1868d029a41f284bc5c70be51a3651689d50386207c5078a2b047242748dd904d0d1a425c77d815320f9425e145825f1c6542463b887d0a0fb173420a8535094e1294320847b0db5413620a846ca0371d948484fef87fe3fba80ac5d52371402e2be91a49173091445c4fe38b7a428a7e7c5d321f917662ec907c9f8b170c84b4b878bc23f3a475c5d31f8923962dd90a091c7171488a48e185e6406a46fc5d3221d095631b825485ab090c16a48db8c62104a469c2492099233e13f8b86918f0a1c7f148c3848a402a45bc245202922b611789ca8427176410945ed8ba617b2134c24304d10b4612282d085af091416b42d3848a0b4a16cc24505b1103e1ff840e88230ffc208440d87fe103225bc5d5096d149e28a85268a47145429145298a2a14a22f5c5d30bd51f4e2eb87d2841f176410742158bb208523eac5d70fa91f462eb87d08fb3175c3ec44bd8baa12f225dc5d5097512d62ea84b48973175425c47e9915a1fa2417c8ad105d001e46f80068ff3237c3fc489b91ca226a3f3c8e50fcd21ce47288729083239442048b391ca231a42fc8db10bd205e46d88169133238444c485d91d62172436c86d11a5228643688c2911f21b4447487990da21e2446c8a11119203e450880e8ff722843fd460391c6180a3f2c8e30fc922c647188ce9013238c40446039162180a44fc8b70c05226e45986028a97226c2a5489d913e152a44cc8990a951fa644e854a800f1fa400345e58ba617928e4c1a70423) (q (ReplayFast.packedGroup 6 0x220c8e5919113fe08b487e817f07ee0454886822aa1fb26545158a25145a137c2898a2717a6109487e843f23d312ec0908724a39728a451585bb0bde289451684df0ad6179c452867d21ae463e0bf918f0a4d435e09789d5103e47a404f823b011a02640e590d7127e250c8e591b9945617bc5128a2d09be28a42b585bb0bce228c441893f1286289c21290fd097603cc8dc51e9a1ae275440f8a2b0bde28945168a29025e47a408c823b035a36e28f4c4df0ad616ec2f388a31fca04bc4ca822d13fe47660f88fa0a23715442b281e8a1af275440f812f127e250c86b81cb013e0264046823b2236289c8e5c11523730fdc5c3519b8ee21f4a88dca2b145a28bc2f78a2509be28a42b585bb0bce228c85f8883127e250c212911b14621e64848c6e32121446e3ba83fb219a2e1c36e80f30975435e4ea881f025e36e486b81ad2233046411d50d793aa04bc5178a29145615ac4ca822d2335430634786229b7316241e081e89acb36e46b2827b1a9d41f63ba90c107ea28c27cfc56703d526e644288a8936f06b40f545ef945628a44ea881f025e02942dd856b07821a648bf88a50cfa17bc0bf85270a4a1d5c20391d8902b1b8c25d84b90a8e1bfe2cc820e8be342fc44187990dc61f442a284ba8bdf47a47e643bd8e061bfc846412f8bde4464097413b8af2173c366850122ae105490b412f825e28a409d85f1136e28ac2b989d5077a1a543b4857b030a1e344dc90d721f641f209dca2f136e275409d8995145617c42b9920320fa229c87c8815144a01d48e54815945617c490188148be304bc51485f10b9e26dc4ea813b132a28ac51684e520fa229c2b987690a6a289403a91fa8be326dc09d8995145628b42728a2f102a289403a812f145217344ea907d114a16fc2b9857b0be23e7c20390d8902b26dc4ea8a2b20fa22940978a290a6a17c63ab90ab2116275451585bf136e06148ed412f945646e488d89d5136e061c2df813b132a0ef434a85f1102a229c83e88df09a2136c5128a270b0a1b342e884291f7611e43a384a908e203cc1b180cb00e204ba8dcc9d5136e28ac2b98a2f2236480c83e88a50cfa47f288dc9d5136e061c51585bf0ae604ec4ca83bd145a139483e88a5114e19f443790f92372149c3ab91bb144a01d488d866f0be126e609d8995077a134427084db144a289c34b8415137147ee43790f923f51fa62eb81a30ee21fa447e87d0a407134409d899509c2136c5128a27085211e437d84c6a35712d489987d0905314044144f9f9456179c7cf88a70f1a21bc8d5509ba136149a88dc449088e148488d51e98b0a15942b3846f23d21e428fec5c10312459288fc76921b117be901813b047e14142f750c38b6612aa43ec0f3045517c64db856f21f2224c86b911f0a4d17be90c920323fa17c42f7887d14521da486c84910f421f0a43ec9b723fa27540c2920309fe28942768a27084a17542ba813b132a01d428a887d0ede068c904487da3fa27542e189b7030a480c27f8a2509da289c21285750276265403a92190be228b4268887d076e435c86188210f16220490e523180ba02a2912c0f52029486691291fd240626dc4ea81850be217bc90c8a29136e04ec4ca8a2500ea0fc45e68d27232648be054922d802a064a90cd225144a26dc4ea8a2f0aea4864518922b8f3223b243ec5750f1e1e4c3ab866f10fa149a90cd21924531dd486852278f4e1f72912d20309fe47f2911c885107148863cf85b8a43f1e643e8521d8cde111a90dc5630f25486609d8234a42f128c253847d242b0114078521388f6188a908c47b0945483e2cb87d0a41b0b8c1f4520b9fca42fc89bd13722d1152e2a58881088d482687881bca40f1a7c31386770d7a22cc45e520587c216e2901c43923f921f633e887ca40307ec11551ff8036064a8fec13b047d47ee2bd91710ed205fc86c81bd080e151c22151f9880e129a8bcc75722f147de21484c8a3eb456c8f9c79f0f8d47c621184ba8383068c1dd81c0a1831dbc3ba90c1146147a63ab91e8a3df11f42524f9f936e0edc7cf51ed884a12da44dc675113622f28f5c6410db547a62038522a3cf11ec2dc51e18b96473a37bc581220104ee37b85c9027613448e7c5810be53ec608584ca8def0ef47d8838b145604ec26889b7239e28942698a2708f2479c4ea91e100e21bdc51786cd0ba212a409c91e48def11e40c286f6a3c316fc2b9816901e604244ff81a123c1479e09d8a2b239e28942698a2708f23ec426882390212479637d84caa39f0ef47d88a2b027613444db80a30d2e11b42038415145216ec2b98fa3114a19f48e78524a3c716fc8f0d17f03e246de4518fe5041d3ec651591b702751bde2de85730dee03cc08489ff034207c40de8fb1041d1bde26586dd0dee28c43cc917f1146229c85f90f90fa215240de51df8cfa22948bf50fd8dc6454c51847f1896a1c843f888dc827743f409d51dd836200923e9c7990fa5476e8b187b091d707c48ed80cb11d5476e80a80f306fe05828ecc5850d3247068e0846ea3af228433a50978ae6425a09dc13b1b75058e0f888eb041e032c0798162a3ab1b748e9c479098d47462c085faa39f061c4ea5067970a419c1bb51cd8b3212da7e4c5e71f92149a8e3c1b102f946e64db85730b7606242f390fb21ad426e84d81bca34b013c8c1c64b04c9) (ReplayFast.packedGroup 6 0xb6c1f4521d85b60faa90cc57f0bed485e21f8db6a41340144314bdf97be2d3c0938c92a40713942f551918b7e46428fec3bb229947ee3f786bc81631dd405848f391e6228a0cec5d10d9a128a0cbc19d001a065a8f2c6cd0e8d478e08a8fbaa3bf43e44538fa2a3b726e425d51d98b0a1a4c23451ad8b8646b47d151cb8a1205927e7c1a3030a0eec7e746df8fda1b7a8ddc04701e103160628024a3730454267489f8986144a36fc6df113d46b6452908b232146862c090b2a31f3e8c8c3d20b1145459627784caa26f01848d6510d880a16e283ec6f90fc141d637c8fb6a01b01dc09a47d78b76179a1f2c3e50fad3e8632d90e8945f23e489b4a2d808e0992348c6870d22188a514c26b0589289e3528622944b227c43b840e93ff11e41a284c693ab3fdc20746ff81ea1bfc25c49958d321e4a4a1c2e507d124fe07a820e9053198400482708fab0a2c76d470190f2211a37ec7010dfa188a0e1c6e30f3242fc2f887d501e60fcc1144163886615a2097c1c3025e058c2c190a6903f10c40898fd88387058c0978583216628b40b181c30b9604bc2c185f313aa08bc4ff81f1046626548cf84ed144a289c07a842502c6172c09785830be6134488684bb111220f47d041c3825e058c11789ff13aa07c451791a1025e058c11789ff046626540e1868d09da289c07a919f13aa160c3ba83f11982207c8068793038a3f7432f80690865207e09783c120e919f60d3820e838728bc0e1812f02c6275440f8a29045e27fc0f891a1025e058c4ea822f13fe07c42c187750f261a6451284378ada1bc20e1c437025d058e0e1812f02c624fc4a188290cfa41f2518c47d095519f62e787690cf928ae05d80f0905328bc51585bd105228942b8917f114a42ac83e81c3025e058c2be83c10d2a06a45188799211e1e32414d07d025e02940e1882902c53e9e21484c6838704bc0b189d50afa3e9c2e7876921b2070c1e0893f128610743c787730eee44b636291138f3e1f0a86bc08d035e07927d3ca2d025e058c5158a2f0b7a435c0bf819113aa0fc483a83c11f4e28942f288a5211642ac889875723b5444e79f878d1eea1a3c1d082651c51441e45290fda11642ac8ed4fa78afa0f0434c91bb0f2614cc7d350d7825e275483a816307824036097857d0b9a438429b876b083e0fc41328d271e7e0e7c7144fb3811a06bc6dc49418ee61d52475c5530ace0792426c5890782148c0f3c56703cd19f62c483c1222517be02486470841148e2c4869507821e4a0b1c8eb0bde28ac0b1884d145e05fc5128a290b7615ac4a087570ece149c33e88a50bce134c51386cd0ba2148c0268420928304bc4ea881f127b1a541e0878c909b05fc51485bb0ad62134474d1df0a4d22462108643095121363af8a288ba71a543c641a58456043608681110049058e2e981a511d617bc5128a2b025e1b342e8816309a213842698995144e11e429184a90092108431e864b13aa207c04f838b05921d041aa81688ba728bc0d288eb0bde28945158a29025e058c26884e109a6265451389d5103e435c04f838b13fe04240b44163834a23ac2f781631455102e277847923c9058e514856b0b76179c4518a25025e16240b18995081627fc0d681e7086f27541e0881e881715ac2dd85e71146220c7f281a71b7613bc51384252449069647585ef144a28ac51485bb0ad63e8c45288a70cfa21bc8b2899509c206940978589081610dc20385d10d9a148c5138425088e01c403b8a0f0d2a0f044488db88a4713bc7d9440b825e16243378437087e148c20585268a471d5c290878d03b62d9a21bc12f0b121494205d10713a906960d28a2e8813180c42641a5945617bc51288eb22ca26542708a291f46229c43788a50cfa228c85f85bb0ad604bc2c490fd20fa09cc34a89d5047606b46dc8071011a02640d48a31034a148a0d4c7750f2506962f084e11f46229c43788a3217e1c2c2e98799225a1e64204840b025e06b42c484e11f4622bc40c88a3217e22942dd856b0a2a174c4a0893f127a250c21b83f7170e03cc09880cd11d21d5c3c8876f112e1f440d481a50c9e1f948064523825e162429184430eae108c2a284250f22289c3ba84ef08f2131c51886dd243d41f683e812ea1fb43f4097516594523e8c4518fe5025e08b44ea89ff21ae476451750d783e215ac378507da0ea2752475c12f0b1223ac86b8a2b0bde28945168a290b7624fc4a185e5114a422c83e817f13aa207c1e0919113fe06b40f5808d007e46e408a822303f205cc012510d8dba1b8c51890ff8f361f6e3ba87daa0fb28b451485bb0bca228c7f2812f0b1241f44ff81ad03ce43f61e090ff13a941f67d081f113a923ae5168a2b145216ec2f78a250bca229433e90d70ad604bc2c488eb13fe06b44ea881f0782463c0f348eb945617bc5128a2d09be435c5178a290b76179445188a50cfa15ac0b18995025e3f944ea881f078223ac0bf916491d707c42b5907d025e16240f39187033e28c48e491e30f4e0fcc07a87e30e0e289a0b1c12f0b12058c4ea89ff103e06b41e0809f03d5058e09785891fca28a42b589d5103e0f0404f81eb03c6067c0bf88eb02c613c451348eb825e027c4418fe5084a23aa86bca290bde2894515856b145a137c2dd85e7114a19f486b817f0a4a04bc0e281d113aa22a446c908b1146)))) (q (q (ReplayFast.packedGroup 6 0xacc1304b9797aa39dc13c8e36919f2df499b88cf1bae0a2c5cb52a9a5523aaa1edc3db0b714d0e9a08ea305ee3a029a0c2e905e23b5a99fc7a10f9106762778401080a067299ec401080602842c3846aa677312c63582ed18754ce628780a6a66f2df45d68dfb04f2394a8ecc4010806476299ac2b5157d4cce2bd8536a66306b42b4532f8b8e14da860c53308413f1634290c08f6b15bc7e247af8f5e16343da467d81ea19f2996c8a31fca19f2995c0a50d320b328c3c5bd220b461c2f54aeb8b1a166c8824adf8842128a563caeb158e2b7a994ca1d07ea27f2993c6f50dde188a992c3f5149d4c8e2d3859d08ca117c2525321866619b298fc24d04960faa89bc6b50c45403e02c900e918f090c4634a63829e44da530ca6114c54a960a880f0958f0ba45634b1396262bac17b8ac695c3011c9524acf8ad645fa55fc63f14f7011c1304a77957e29dc1788a7a957f0bbc17d8ae094eb29d455f82f3159d29fe57282ef14fd4c7631f82bb263701041305309855e4c2298cc7fb10894b5617592d4959b0b0439d838c94d71cdc1c64a6194c229ac1458acc94c30a34530531786b2199c38453158cce09c2989c4650d354c4623280aa95db400c8304ac383a608e2137c61304de0092531cac314c60a4c576530f8cc209c2986c06100ba0d72985cad703b60a2c53848e18c622382984c661260f0184138521d8d420b5a530c29914c12b7634f86bc95b312c47d64abd95b2487455e828d15b94876140827515992b665618aed04f62b622d5c571146916a62d585a924394c1602a92f0a607176c2f0815904754c0605c82d6a5ff04841b652fd8d460b5a97dc71525f3193c33b52f780b24bc297ac05904d14bce32d85dd0bbe1a943948708a5e3195413452ef8d92188a976c0590ca209a23ebc56b0fad4bae2ed85e104754ba6134867725cf228442852e581724b4e969836ca5c7160c2fb52e18b121e4a96fc39f1c4d02b62c2858901594b7601a840f1fee036296dc2e925b300b45c24ff18c664b5c7f886bca5ab02dc96a52d780662e1296ac6a306e24b4e90482d6a5a30164328900f86e2403c13452cf8bfa180435e52cd80fe4b2e43c87fca59302dc16b52c78b0608cc88052c5884a134c25b52c38c76196c35887650c454b0666e8d59073e369a7a3cd331c660e7c7a352bf80be071c956511f8af6173c88f46f38de610bc26352bd8b9a11e427786cb083a128a087c10f1f8d48862e89220a577108c36e84cea573117c31e8043084147062c291c0a56f15c426985e6818705cc0618024a56b15c494152b38ae217b26e2c4d90dc637143e885410a8a179c4dcc9b90969371647d88fd110a22ac25a853f0bcd36fe6268df505f63b8a6c7cdc51b1e1c6c6df52b186164a32957c8d911512e46007801d01e12e0632186470f892df65c0828d05020a645be4b8197020a4c13d8b909c0f4abc7744b819c0e2e02957ce2905ea31f272bce2118ee0bd47704bb396ee359c13c8d5097272ecc149827b17252ece72b827917654ab601f80aca557351c6af827b1b314a7e94f8e28a553387c1778c74a5334aa494c8c3d05e2307a94cc2f325314aa663c8e2305de3aba953c2f31ec14a9632282609f9315ac7e452a3903222ba950c4ed0be54a7e63e82ef1d654a76324825ea537387c63a82f51dbd4a6617d8de4a52f011c12e52959f3a4852949cecf1db60e5c1ca83931e1634249218e009c7737b471d82ed1bfd4a461cd8d3e9e2b380461582f91c7938261c98d589c0f0a1c6e74e038566097268acd151c063b2c1748e069c070bb41788df09bc3006c0cd4d159d2e39fc17b8de09a173e7493c80f099c7342c68a8e090746338a68ac3a1073e3452685cf151a160e947014c1ba522306c1748c48a5230bbc1758df0a51f30e473f82f51bc14a36322825ea51701140cd420ba49a2e12100c2010b1e082a944c58b0bcd4a1e0908c94a50b012c0278536a2ff461c8bf51e58a024792941c5bd0bcd49fe86c927f21bd4a0686f90d902ea49fe026819287cb0fd41f288f4a4fb1a5c238527b8af2144a8abcfab22ae08ac5c385b5086213228abc5650366132423f80248af315e48ab5279808a012429b44738c720b22113d2630452089c0d98472a4ef44e43f0527581fe040c0125273812a02240125237808e48da938d0e9227b1f7489e87dea4df15cc8bf526d9142211a935c5b3094549a60fd8226a4cf103c439880a820b10c408284c8a4cb0bdc6f3524b8146492a931c1f703620892474c5bb11d14986380840ea38f07dc8e3525f85b60cb292ec5d10db21f2292dc67700fe49663fd88c0a4af0b6c1f152558f420f9a929c1fd072147760d991dc88c307c42305251830a337289dc5d52275152e2ea84250a9514e62e181a30a7142a6854852698ab31541778e8ca49f3e3c792839b1c6549364218802a4971a5c287846ca48b4914926924b1d05493617482f51879492e1778c4ca48b37d49228de4a4930ba417b8eaea48f0bc4771524585d6307a622c2e905ea31128dac0092369490e02591df8c9209928bed1df037d434e28080a888c30684869917c88a311842288568a483197c32e8568a47f13241ab84c6a47b1c14265523b848a0ba412a52399eea3c6c1cd8e2891e723cc2f352378c8a0c8c1325195a32a41fa91ac751184548ce05c82d0a44b) (ReplayFast.packedGroup 6 0x4c9c39f4f05830a17623eccd3f1ea20e7c72045ed82e6064a2a3c5170a361db22a2c699014a3c1225ec4bb09721514907421589b64ea4451942f0bd9084e10a82130a8e15242cc859b097a44cc3ec543f801a00241c8861104e150f64258873081d3fbe3188feea87700a43139439887e103a8dac06500d215a40ec857b236950de08c93f3146e138c52845118a2247423cdc79b0e0e1f6a9f0c5010d261b3439e53a991063f949f045ed8bd617b42c593a8a44716f42f551cd89b647344519222a09b1dac2bd904c924304e449053498b0e4d228acd15b22b147a626e91e89a17145c6854fef806a3fba961c24b258547f60d191fca13715bc84d5435a03614d29d3d3a7094950ce38291d2a8631da429a54298d3211baa05c74f0ed9486e2a8921aa6bf069ca05522381ea136ca1485ed0b1e162c29f821324464d7a9d4c543275150be2c785eaa75303d49d484b8a85b1dd4a15c7070fc11bfe07a84db285217ac1f988a30fc63f9444186dd0dfd4ace27092b2a853136c2f591cd1145509e368850109515096341842b08d14a262ca8896a02b136c07a857111be10944519289110640523f0c3f90fc1508e324876ca84319c43bc541f85f2307aa0ec7770f25506e3af9392a83316f42b58f82943f228c2f5498f931e01d450f541784da0b2aa0ac6830f2543ee87d81bca82719043b65399a3be4e6413254118f521eac7e28fd10eee1e42a07c405080212aa654c7990f652f9e5f381271951503628e851b07214f7623e82e385c603229a8cfbb068a3e9a718c47926a12bae5758e3114712bae26f93dc907715cc0d083f50ee245fc575858f1075502e3b8883aa81315ec87054078d2611b2a02c6890f1947364418fe501ea0854109854723994e462ee847909de4e448e9540388fa0322886c519221950060e882caa7ff210c96b53fd93324fee26d8a32a7e74fcc4cc84e514714fe625584a708f2144a9fbcdef1c7a0bcc61553f589c2134c4cd53f389c2137c4d053f18b7a41fa9f7c10b27db13c49f5c47909954fa636c87caa7cf1aec3d952bd8d763dc28b2c47922c91bce28b85dd08f213bc37992bca29317748a453df883e14da27ac47909e9205607a88148dff4f7c37f53e5881e4f8e43988bc8dff136c37f53e181ea1bfc9efc54709754f4e3838fa788f213ac7d3538187f244f2944c8391fca22144519289096d4af695e9380a24f188c7e891269ce7094471c4e3189be4f4a5e8cbd11c6209e473953dd89b228ca890c55b035e44829edc42f0ad14f6696f89da9f3f154c7cf520da07a483401253d78dc627729eac00f0042064a9e9c4d314854f461788d74a79f356413a8d6ca79b012c0cd53cb9d1a0582860c04d21814f2617d8d8ca78f192c21053c590da21429e1c04b04b94f065bd8d5904f235b29dfc37b05b60d6220dc5870322106a957d14321bd1c969578724a77b09fc98253bb849a092c1f153b9910222a29dbc6d107120cc29dac10520794ece452908b23214ec61fc8fb6a75f019c13853ad808a06529d5c37b025d4ea6444883d041d4e9e32186da9a5313c469453a58c1e1b6a30dc61b0db54e8e80c84aaa7431adc99d82f305f23a029bac5c126e9417e034905ea73f01740124891912212929cec5071fd14e6e28484a6a733107429e537da6fa22929cbc0d5040d4e562cb87b0a7271aec3d7441b8836464c93c928500a14e462ab85b88beb13b42fa538fa07a16e29c6c6230d864e2e23d82e50d6926e621284d313714e2625f8568a70f0b6c1954cab98ae2ebc08d8caaa70b3c7469683991c594e0e3f58802a7033f442dc507587f241d282ec57720b94dfe2bf842909e611aa216c40308594df685587aea6f720043fb53798df61d029bbc379025d4dd60c48f82a6e70ba47145371918e0154839536f814611c29b6c04726a54dae838827093672b5c54a839915f9260e4d9807713054da60258262a6cf012c9aa5365848e092c193536382ea0f9a9b0c64504c54a1e5bd92871b254d7e07a84b6a6bb01740534da59b4a33640dc8b78a6b709ac16553599b92364c38a8dc2a6af153c2dc4fc98eae3f229aac64504c94d4e3248262945f20dc51753518862133a9a7c2db06b54d2e3258a2ca15b0944714507d885619b2375c6eb20f913d627a934a9e0b15fc27990ac9d7b100c28c85689d1b038c07480249c7738ec74682f705d23af2746cf0505e23a329a6c1ab02f9079e2a981e692474a3412f86490f85248602e803d0155021649089230049020e041800101094d2e37d8fa6a69306bc04781e4a4d30fdc93451f789ee47da997c70906b53fc617d8ff0a5a30a0496852df8b7e45fa887c1a3221d3f8e3af8fe284df09241374acd82ba2b3296dc2eb25913f262dd8fc8a5430a2c96d524787464b7a8d6c2e9248d42a62ef90a8a183191c8604a63854e298a23fc5c92541043e23f810e9c07010470142558482095246dc03511b543a62bb932e8fbf06348d647798bca137c45488d90e4d1bae3bd877921d21bac3ef534789a6109425a46f18de2166c476534583f617843d085d10b714cf60fd8222a66f08b40d681eb01fa44fa854c519080616243ba85689f0b157c2dc4f838ebe42a25cbc5770b8e43625c5cb9717160a1c1498dda9cef140c99e4e37838e15a268ecf831dea1c447c24ceb99c634741c98cea97ab)) (q (ReplayFast.packedGroup 6 0x54dc13982a11ab6194433a88bb203a4bd46489539827228aaa9bc2e72a6b010412e551d99b2350c1738e02a9c75234078543b80be073c05352e984f6194402c92e8a24b194402c94e2a0d70aa48924db58ca20154a714d9b817641aa6b4c0810106014c08c8a2b192133661788d7e980f35241788d7296f30b9c94e92430c92477c5168273004e013c0208c072a2e2de4a61829d056250ec6bd8cd91b6a54746d28d69048a02dc1ff805501021fd43f2816f2012366aa1dc2f3199635dc6bc8d731ab610fca1d81b900aa21e43fe8080980f09cc1738beb1806303c6058b3929860a741588631181a3004603843f00aa06e4a2f8080aa6714846db5531a0a64c129e8d3d11b5d54be32894e296f32de41798b6c97ab01045ea552d9afe0bbc6ac552b8ac61e2aa94c78b0ee60e42a93c6170ed95496158928caa474b9c33c5521a03a231aa5ec6512979547e158878caa3b36f421f8db4aa374f8c33d5519886a02a2a8bd51705f20bcc6b755179af60bac6c64c03980a303c1768c02aa2b027ca8648ff8f2e423a25ec83d11fe20e444280f50dc612f2380c70104a9544e11f823b035a4802a88d1dd0ad154362c4950caa1f109426b84baa96752cc3eb550d878207aa873c77521cd542e2e886d9295954262e785170ed2447c41287c2a44f1dd4913520587be4812a83c17f040154162e484ed0949080e2e18187040553b634c94ecaa07135c8f6550191723ae2889c5830b9617cc3b4911f29ba511c3c687770c7a124488954ff846642baa7ec1fb035a08b4112533d835a08b499e54fb835a0fdc90044fb86ca13ea951d2a30bd553e6151835ca9ef1d5c9f84f838b8215b47c154f5820e49a2a79c6050cb61db43c554f183564312a77d4ef0af247bc2f654ef8b6a1694281841901d61292a76c58508e153ae3249368a87318aca1c54e983f61e9c1fd83e8a8fb1954351947ca9cf40742568fe70c020b52a72c55d0aa215942ab92410582115434d4bd1857e1a6a127c24f1baa0a1c5e8424f849e0a4c5e854e384d24b9c33a4f7f97b63e5421f8f7e968f00bc5a346cf8d9e52b2a70c41529be129435283250db5537e2e6841509451f8e1fe81150fc616cc2db84cf0aca08aaa6ed0b103a64172a6dd40d18461d4c2dc4fcb814a3f2a193d245064e04baa6cc4910f89535e87c910ea9ab00cca69c6a1016e037ca68d00305ad533e126824b07d9533616081e2a99704bca64d4c914320da44c654c986ca0d9c4d054c7980a046c5b754c590f21ff403e53a59fee037a924c43f25b945d60d7916c9bbf0bcc6ef51218c0a4e92229c45300c610ca84dc1ab22411dbe21285d50aea14540c385c3213606f43ab881b1042225c440876f22ea19bc3c54fa58af610827b6cf6d1f4a3d7c3868f609edb3d8c7b487191ed946b60a9813d0445388e7119249235a3a0a711cdf51c460bb46f251a99e7e38a413b8e6e9e7b07e41114f0d8ba23e7268ccf3d1a313816786839707423812786ce0d07363c3279ed1a91e79530e15a9110a2df170c8b75181845a4602a60c22f0bf526562c483c1132952fe156930ea97b4f8c33c54bb8626380aa5cc63305f64b5a2fac5c90be94f9e2e293e6a96f1db43c84f058b8a3c127dcc1fb1f7152d68f386229f730fdc7dc5093a1261e8c3ed43bd8eea0ef488a54b3a892228aa58c7c70f1a1e3c32e879ea95f3dc471482f11d6552b63d083ef0f9152ae2b9910ea9530fdc11551378d96188a81cc6390f19289607380ef0049269e1ff8a248d6b0dbc43287eb25ed120681c82d48193120435a85b70191263e28c851b0b5a16bc89b49839306263c03c8073134d260e4c189c8a94f18f421053018d424c02a52c43d081d528e25688b68bf7160c2fd44e98e1e12c427454a18aaa524aa4fc399073a355aa4ec60f0d35526ea1f8262a93302dc90e54978cc2524aa4ac6d1094d524e036827100d615a2a48c7111b91523e51b84d714815236009800b01553c66185931c9a1b34346738e27073a3812686cf191a1a0e6c6924f19874a0e6478c548b8026002c05354898e222b72a43c70f15b952160a7803d1fa9520e0f08467015d4c66017931900fd520607c880f10b151fe428885b28fb09a400282d68a1b1434a3dc57f0be551e611992e2885b161c2168025011e11aaa3bc1f7044504060d7822d0202088a8f7c0a10b0e173420a85790a06106c235818f085a03948f746bf85e21afaa3ad475073e0e6478b54759a3e0e4c68b547384f20a2c72a547199ba0e646ce405780ae0202a37ce291a4e0e6478d546d979a10fc7ae546b885611baa34c8a328cf1b8ca2451b783e246dc2f5532d8b7e07c499685eaa6334c6412a5465a11622942f552a3a54604caa31d08f20b95186315843f0106517e965840ea8bb4d84196825ca8b70104a2cc63f04c5515e28e851703355156a2a8f010e263beaa2ac7170e2a3e1aa29c0530052046c03f54518c4e194422087190ced513e315943d118d5136439884aa83f0af40ed80a69b7f36fca0f4aad9e32389c1c98f3c95572aac55685b8a897503457d5449910642fc25e54058eee1dcc311908d2809511e2c4878ea88b4ccc3b65443851a4b5aa20c0b501b538466f98e1105023742672cce5073a385a6dfd4411b7e0bd463c544185f60bdc626541f9c46507c6df542fa0e2058a9d4c37d241f) (q (ReplayFast.packedGroup 6 0x1ddc3b985ed0c461e7c3e14d6f8f3a40ea6b5c4e11f91357e01f922e9abb43548974cd98032008c0da8ebc99af15ec3c94ccd9cbe0a347264c938a0612a23eec7751f6e3e843ee4c118eea424c9704c0d807e0662379c5cd0de52e0688f87690b9e2e048fa4c0ba51a4a743e24b6d846617ea3b7c0750edd2d3e0f881a122991f0e80987c294c718e439486da8cf7014c21f807f24b219ea1e5c3c907964142443c6a50e5a47aa339c0b90962520416c40b399b2356433980b316da0bcc1768d691b0e302c173804723be4cd43c6486d837200ac040467381662db417982ed19b20b9c3398d4b1b5236141588ff28ce719cc4368c0b110e3fca436ca2d2042192c7de4673969e35145ff8d4d0ce6124c6a74673981a012454c8a9710da2da415e943b0ce635040308a6303c307849b54673857a356c02487190c4e1a8460888bb0ce610d4a7146738ca219ca608cc8f017212b416c4c078ca2301a436c7190c4e11044368c8f18220cf46a08c91068a3552648c64f0cee548445d4c11850e35da436c07101e602e4029812310d930363138119029e04f40ab8b69191e353c05c80530e3221b66068d5509623eb443680f8981b2da46478441181a0cfc6a04c0d8ca20a1c603c67725ce3f9a5a7cb4f1ab1300e3878655096203e4374886d90da2042600c04907e203c424e87a11f392d3e6008d8726963012059cb6d05e60bb466c82e71b6602cc5a78d5918023014a9e8d8a98030ac4a61902118192fae39d815707192dbe029802f0c6210f4a52812329892d3e66c8d59016636cc5b682f305da0b9c5a78d8b181a368c5b790290c12408414e8d6718460eac6cc4b6f85ce011c8ef8dc11b460e8c66b4b4f96da0bcc35b82e704ce530c601426785ce54f2122c8b10dd105be3c09174816736cc2038b6d05e61a841768cd905ce05bc21a843f087602cc1338245169e408412e804116712d3e15882b716dd09166a28bff16d2091415e803d29c502ce5a78d4517fe2da4122804501e228ac059948d191e09cc6b880590ca209a45bcc84b200a0b625a7c04b24862d3c6028b6f1b12054407884970026006c054819b03ae43625a7d243009652ec59c8b75048a03c424b801b0336064c4d3c57d21b11f961d58cc884cf33645b6826702de0b9c1798bff087610fc1768d45048a2da421a866f007a03c400980a90cf3079c97042678d6e2de48df4245829e055c5ba416f9b662db417982ed19b219e40b78d45204230120b7c6791b6605bc8108b6d1b6619e40b7863105e61adc1738b7904ba52ec12f8c110012012c59c860517d64114438901d118e09c4600416f99b219e45b682f317fe05bc6a08a99152e18c419f8d55048a103c013802f00722da4663814f00c2298c05581c70b0e4daa122c64f0e1a21dc648416f99b205bc6658b6882df2d3c3288cd916da0bcc5ff86790cde18c435082e7029e00f46038d491ab6323c078948b02de0754663416f80b202e413383ff048a269c207874910e240743f28fe702da05bc1c892aa980f0bcc5ff803d0ca20b9c1428d6f1fce28ac6474b4f8ca233645b682f317fe19e431882e7004e00bc01c8b69198e053c0788a2b2916323c0ea8c07050a333233cc63116da0bcc66c82e704e619e4013802f192635c43288b4f17fe2da40a78a2b199a323a5a7cc931ae21944139863105e60bb41598ccd169d324e139863105e60bb46a28b6f0542324c6ae8651199b548c7f3467996da0bcc1768cd905ce19e43288d5f1a8a30146ae8047053e477c6c18d9107460e5c5168ccd1af236026afc6790ca22db417982e71ae60ac414e8d611802011c8ef8d6b07460e5c5168cc91abe35e63048c229ae7336433c86510c9e35ca6bbc33d1a8119e631893e504e618c433c4d739a820cfc6aa4d719ae22dac14e8b689ae30a9c1598d409adf18c4a1e4d5b807a053c5154c9385ce35146028c93008254e25a7c2e716d22dbc59c8b4f008e366a6a1c8c10cf1332e21f802f289d3246460867296db32446b991831aee18c466c8d430d6e0b9c5bc8ccb056e0ac415c8b6d1ade35e4a8d953a999735f412e825f001a012c3048d711995324666c8d430d6e0b9c6488b791afa097402583a3199532466ba8273230635dc3188c91086a33646a182e72872530ca5d829d1af22db46ad95178ca25472a1cccd91a86460c6bb8631192210d413986b705ce545c6b78c03008e477c6be8a2d0c7e35e438d867b117a21cc8228ccb27322db40528535032d411601c9044a30733646b48d42992333646a18c911aee35a602782e7230532466b48cd91a8650e415a8d79053a356c3288c910c4e09cc5b6843f2a3b19e4a8dc8bd10e64e62a1cccd91a860b9c9e18cd91a860b9c665825d001a4a7412f8d7d0c1235c61ce83911ae135a666c8d430d6e0b9ca8b8c03008e09741738cd91a8635bc6488b6d04e635a4814863f0c9635e46bb843f0e364f1ea8d9399805e50e26b4c2e719b2350c35b95171806011c6488b6d199635a46bb93c7093a4e626b4c02b04e60b9c66c8d430d6e545c60180471ade477c6be862f2a3a21dc43c88c10ffa54ec6b981b91ad210fc6bc953d8c7e28b2a9dc273053e0ae46ad8d790ca210fc38d8676aa3b0b9c66c8d430d6e545c601804723be40ac6be4c9199b2350c35b82e700824c746bc86272a3a545c6b78c030e36) (ReplayFast.packedGroup 6 0x384413e82851bf52d5e5ab8ccd05120a447294b579ba2373c14b8dd6965f09d413d8ebc95bf2f0413c8e18959f181ca934a1fa52233b24bfcbbf16ca0e545db497d97ea2fec1cb8bf292f718cc96c49799b1e25e438887151b7925e66c6870d1b1525de6428f8b05f638ca4bac39912f1253e5c285fd25e924de21a8432926737246dd870f1b8d24c69ce85c9230a2b7a495d12b0ace43323f1c7070fc524a604f8db891db15ac4764927833600940d7900a923f16fc88349159f0e3e2c3868f8c92271b8c1f248e98aa644523b7c0d5026518660c388e88c27173c9f240858ede24bc042908512e5021604285c9010a16042f98507129e240c07a80190ede007c08b808523421f3c4a786190c26259c38486e31989243e26e8dc0920f07c447a8835211645ba25ec4dd09791dbe48380850ede43b448591a112ce253c00886190046184c48e942f12ae06540c383f7244e25cc384897c8edf240c4a791a112ce1374117890b285e24740d18957233e242c48185810edd0216042895e920f02147d0895e920b512450f48f381e64cf233ec3ef24bd04c64578819026112cea899268810b12cc4818085096619f447985e3047523ce4a788f301ea19f449748f3803212cc00f867d022e325233ec94f080a14649a2896f221a136c2f189250bd6229485585890cfa24ac47985e912f523fe07994a891e710042e690d911fe385a33ec4db0bc624942f588a521561624200867d12ae1734a7b90d88cfb15ac378891c810b021473b8905121e19f42028519268a17a4489467d929e136c73b890f0fae228c7f28905120e06f60f8867c810b06f42b9894f09b6178c49285e7002239dc2598019015223cc042870b0a26249c48a9123123d249e8918974922b068c45390f9030e36244a340858ae6136c2f189250bce229c87c88a30baa0044011801f0032068ca558085123e249c28a84250162225c3b8892a837b178c0de84b3047d06f64798573129e136c2f180110046249473b85e7032a229c87c81bd037f061448e41bd8b0a100420183f721de33540cf81bd037e01c423786990c26006413883ad199123ce25985e3129e0044011801f0032045c4928e77046e06544948585126a24c448a8933030e23cc5428cd8926303d464a49298ae6136c2f388a31fca004401181950bc608dc00c80a91252068449f901503e2247a494c931122a24cc03a8928926b14048ec4929830e2d5a486c5670a4523ce49b894f0c32184c384897d126912ce84285e3129e2494259890d19ca24ac1fa877112521e644798571165d24a62f18925159e24a2486c4b30bc62494842894f266624343ef897e921b07c41fa92df241620ec8638571114625dc4865333896642148cb8972896712cc4974e778802004401181931b8b173499944b3896653d2597c91f0ae639dc48244b3880a14649a2822d09661e9c70b85cd123a242c4b789570ae61bc2259d521045a178c49284050a324d144a786190c261c2448e890b12de25cc4b3951d0ae61e6426c86e31b8a228c597944909661fa2a90c0b10a12100411685e3124a101428c9345129e25cc48e890b12de1e64a8e88a5211642ac3d986b72736128c06585cd0402061c4ab551da2122432a8dd109114a422c0c28200a9c7427c3d954c59c7a32241778ebea9670bac6094ae585e22b92a4aceb31dd20bb47b854818a1203b4a4a54398a021b44a6f521784624e72702d0e924862e5a6cac0751b2a16144a34d958802100c03880752852251a675c07717a5339626984d9123e485c4934ce399d6338c1cb839b19c92ab67028aac92f30e7c6ca4925a87224942e285c312f125de73b840112ea447c4bb54398b7a50e23b7c76f128d33663ba8cd8a8b7036ca27d0032439440611891009f9308b47e449118e221eca486d2b70bd6243426884d923b22442a1cc5bf0b7624a290bc50f23b1336e90b8dc292ff10044bd911f12fd25e6200897892fb1b8c66d497992fa447c4bc492988020044011801f0032021488f8928a85f10040088023032643a29f2c7a11c2d4dd62b79374a21b06b485445378afa14da70bc5e103f64432675cce319d60e541cc8e16a7a30aeca2d517d8ad606240d183bb22f94d2e9e88d4aa2f715c48bd52ab9b260a046b64c1d983a30ec1788c6a90fb081c09881ef10f948be189929ca3eb172c2f94c038d3e300a822d01321b518a6314843f2089441e8848185220d46fe324940aa3230c045ea5183856e4d4a88bc6a125b5435608e8cc09673047459c5093a6a61e2a625cc4b183a0ba461d507b9156488a5c0cb8120a7100488f4b818af62e0281dc2891ca93f260d695149f8717448a44fbd89b21b8ca594fa1846253d276ac5070d193b4e28391e0881704542054ebd84ee3b5272fc81b1b1139467e182009c9b06b411690ee9bf3160423f4d999b324c126eac1ad020e088a6e0c6e3097a03d41094d99a0a64b626c8c19719b9144611885109b1315d488b4d87a04e50ba3dac1f10f6914163468b970c7a1164282869a842307c48c8907b0421360e3b9944683db07b41f64d818a461a541c094050d821bbc39f4d7d8e9e308a6bccd67052235026bbc7770cfe1e4a6b9cd731da6397413a8e0e9ae735cc6fc827d1ba935ce13b82891ca135c686a81bc8f87173c28b911f0ed245c43c69077080218f402693d50abe))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41768c3c9bdb560c9328ce999d233826f1d3cf1b25377e6f78ddf1c0113f627e84c89a8b378c6a24d778b1235dc8469405288d075e0eb94571c6d378600a80090335363660280bf17e535ee08682269a8b3a046f94c279c563782607d01d260930160598c0f180a3632607c0b31af530161748d5297e730145f98d5305ea303a602cd452792301260ccc27183137ae020931d23be1e32682c2f91cfd33ce6798cf51d4a0e747484cf399e633ec1ca8e9899e70e8c1cb8cf297e32fc417582f31a092fc65f882ed17f1310e6f58c428ba7174c3de8eb49bbf0ba41768e3c98a70ba417a8c46986f3bac7004c1998a6306417d8dde983330641788c369bc337846fb4de3a686378a614cc2905d637b26f1cde305da384a674d58305da33a2a3ad4752aae33b2ac6c01b001a03c2775ce8f05de315a742cf0705f6315a6f0ceeb05e23a12005c00b1bc1562e6158e0105d637baac2c1d1007e064a932c2cf05d25612907c2eb19bd347e1d28d0105d233d23ecc7d91a3e0e841d18cec9a3f347c1d28e189d6b1d8c3b38695241d38ae9328e2b05d23ad2932c2ed24c956263248a2cab0f0a8c88855859d020e7c678934185e23412740d3411d01560e67c8cf105ee337a6bcc363025a04845f3477b86c63c5417b82f519111c0e381877b0fc135466a88d791ac13546ac18da304ee3542ac1c27b050a3522844cb6904f62daa474c8e9211156063ab9154aaff003482a557d8f424fa62e893e8a74716d42d2831527453a2e2e6857b21b110263178408946317345184e418ea2511a43fc47910fd379e1e08de71b7104c609887d69bfb07a46f3c1e3035a08ea63fc7a707d9314e6138dfd1d160bbc6294c3f87260e5c7204bfb85f62fea610cc7f187e379c1798c20987f0bec1788c3e98ff31fc71582ef1d6955ee60e82f305f6378a6f8d57b1be23b341c98dfe9be30e841cb8df0aaf73b646f9839b1d8955e62ac86ad21ed43f62e290fc95bb1c3456e55778c6200d420752078e1a481a448c043112155d6322831717aa1244aba484980f621249825575862e40047f982b508e155ce3168293170955c61778ac4aadf0a1c9b8556d816e09e41779006aad71d8c3aa537180524dc2ab4c5470f15559e0598c0f1af60bbc6a955658b9a4522ab1c57b0ad1558631f82b50d35557e2e884a4aabb1614235546584f24c62938c08524e21c22814c645064240a2904c2ed024239dc9048370a4ef16fca3282008f4b49fc0cb47a38f461e9486492769e3b38b41c98f1caab7194424055598aee49fa916c0092459555e70c83951c15550ea759542aa7f54fc5ca51ff831a06144df51af801647fa080c101235d3f067e085e4831306244ef5555801a02aaaa9c5bf11bd554611792e2aa9f0ce4759554d847236caa9fd53f1cd5552e89f81e4aa930ec478d554786aa39ba8bcc5c50f2e168c84590ab040a45e43d855458a1a08d2aa1d0190c925112aa0c04b28b111ce3228472aa7f0a4c6e9553b87ee0692a9cc21f029208ea8f5c7bd23d5407e31994889643407c1b84acb951e2cac2908b2094d32b2c146828b14d12b2e52f82991595549e2d685170b3e400422c84a88a33092c28d85190d561914311552385024bb2a90c28127064bb2a8ec37729ef2194a7ac8bf0ce9529617580b7294952ae09380daa953087c11c54a5895a0b4256dc3ab15b5236e29080b711b621c4256921ca94315643c854839ca61e4aa30c877119623049678676a8874f8c33b541f8a2e14742ad854d033607a29f2c2b928b14f7e2ab854d08de124c23853cd8a2e14749e653c5856a1e429dbc62d04f6194433b53a182ba0544195539f886a02ba9cec71706e14e0631c87350d35289e32d8a26981b0754606535787ee0fb299ec153047d289e28d85190c72289a99dc053024201fa99ad2cf0ce94cce0229456a3b31ef48ec52a583a20662448c5ad0a2e167c4485291807a146428e80bb273d498628b851d2759497e54481b914c9491e2a69356a267048c8994c03823e300a771c65525ee3b5e9e286e897df0b9c176902917dd3a0e7718c4d05e63a0a6f5d3a126760bac7514c43a7423b5a613cc2705ea0be41758dea984f305c61382e91885305e17682f7182d47663208546a36f39f47cb828717b934967538f451e9e23846384d199a32491c67383a11a49460e276823aa00f1a8c982900705ad0f6e1ee83daa2b300a4094807e980701646015133a02a10f47fa888b09d1300e05a8c02a24705d40ca511588763332625cc4b222a37cc1758de2a22b0bd41778e808edf0da43b7510d8ace5282883c7a72701429e0179460a09b16fc8db4ccd8076333230cc56b0c31405631894a4a0170564a0f46bf8c661afa75ec2f52885104e31b84129cef0bb49804a638d4a298a5a3c071168d0b0e16194829ca701048c14e17862a4cd2570c32315c138462e6904c833b06740424dfb810a456240ac4dd1029375e07693b69ba3012c0c944138076104a6e7c7d12266543a6e0c6050c221ddc3428cd70ed936f60f893969b1f45c40bf8d8b834e0842672c03d1455336601e80bf2549335615c9352999b18dc930825499933e4c71e829317b12156351885505a533163198b8497f72fec92694b897f700cc08f80da97e70bdc17c8bfe977f0e641ce8e4096cb17349ef4b57a14e144a597cb57165e) (ReplayFast.packedGroup 6 0x1ef43e0915ca803074ca0055998f324f9aa95c6e32a5555ce35b91b2aad7062c25146e98caa1ba29c5c7ab27152b763138adca26700bc8994c1785f2305a5fdc0b517f52b663898ad8a21b156c8865451850e5142301c4030c05552e3d39598aa4b00b4ab954e18ee655aa672c13919c9531e18b9524a02b00bc80a4ebd8c5a3af25b2c57d16c94e362e694e0a5d300a4a1e520da7764832498c507126132461438c90a137158484d52078c5a4ba26dec64f240d2f7e2e28dbc96732f7ca638121167106ee03881baa64f3f44993938ca5134a2440d550786fa4d3aa6fc4b11dc52d5608e8b54a9bb4694702546387fa1e8a45cc7591171093e1278bd2a6870df49c35279a68610c481e513d8b8a422c855950728c510b63668501085a537a07ed1c701f911f693c9285065510b623e8579082a14040c7842c81fb06b411680fd2a95180e305861d0c051e8e3d1913ca7970e149e54505927a16048ad850529ba1e320f6cfd103da188aae4d03d2b8147b640f903d268512d6271842523da12d408d870d0889494e1ca8d9ca1e71dccae04b6583222d923f8c3e324a60fa2390c7210fe2235c2cb90f2ab8f1d943b590c9a1921f82aaec4292ab94f3e276847907ee04549e784c8834b07ec1fb94cf034957163b49160ab8741c4ae0c5171c221734a5acfd129694276280909cab7f063c0c8810ca3cf1ddc87b8fd123cd45e628b859908ea45e42dc55bdaaf23f4c3328568a7b745243d58fd121ee4f6aaddc665286a405a8edc4d923b617aaa1ac5cd28694abe2d281ef255d37561168dd4aa13063c9a651cb899202128c9c5e103f61e84a8444fd8b9a041c0ff83f7070613f49008fab036656e40129193239556e6124824b06b156de3ab9408a84b140ca1255b58a6a1a6a93ad0130db546e604292748c072d2420291b9010911de26b91ed2a1e11dc30155b38aaa159c3c543e58ee20f92896c5d1225956c63328fd2a42703540c69276902713743b786e32892204a489c771122543762e890dc882f129c25484172425474e27691d2ab5f1ddc97755ad822a4faaacec18d2b3948960fd83f7244956ae08a94faab530cdc75955a7821a53eaad2c23f1b65568e31e869aa32b465429355a18c7241aaacfc1fb07ee3ea2acec75f21f94bbe36b92eea36713b48d9559b9f560e42114c3fd0452498c0428d7a84530ff43f181150ace08a2accc3fb03f60fb2acbc487092e16e2acac1db1b6547fe19491ff0659564e00a81ab02c54db6194936d06594326383808521914fb608493ec9a53042469455918b02554e28383aeaa8b1b443a0551387f612ca90cd545243152062c69396a8d3478c51f53919f4226729b9c1af03d5480e3c687730ed947c63cc85918aea109437187710b21455632d8792a26f03546094dcf8dc6373a466c5c527ce23349cb487d8b7e480a367c5a30b661292204c6e70d3e102202bc05713bd180e373840885c71f5459741ff81ca11f40ff80ff05c5015e9b9948100ae178c50290ed1c9a0fdca8985bf01e6045451f8e4d133a292c272860307ee06b40fd85e10b121dd43f086dd069e17ac63f88a3281a220c8f885688c07292c52794690bd5062e361913680af1c2c84286cf036e178c4a88955140a293452781ad21da39341fb9513133a03cc08a8a3f09b6488c45194490dce1b944578819114a42ac84588830f3216fc9f887b30eb21d742048603272e03543fa8599040221f495191ed096e062c1b280568d9f1e8436691550ec61d9c2e886cf033a16fc2f18953140a04bc99381fb21da39341fb93e12722544c4ce8a35147e03ccaa984e111462294441908b23da563e2cc9396aafb0fbcabe557b895a3fbaa40c1f12af64214a40557baaf6420c527557b8b7e1dc48bf83e50ae21b7451a93e11f4e292c3718a3ea903293c87a8a4c9baf520480c8dd6aaaf08ec6d9507ba0f623baa95c4d92891538e36482df06595016368873ea397041c8e5909981ca42629e7c56524014f262498330a6e7277c7e789bea16f03541004d81878236023f4c79929c642da2c8d1ab0b221fa29a1c5c922911c063808412a5db008400781d303254aae249868ca51f1a5416351658df604248b251ff808e51620c4d1ff031226b2932cbcd1c520a4c7b5525b98fa3dc41798eb29e2f42343e24bbd85e62ef2751c3bb1361041623c8104983b55ec7518c1d05de384a61fcc3f1e2e382c1d08f30a41f2fb49078ce09bdb4c541ac4d159bda34527a8cdcb074a337261fcc3f1c320e6c7a84c1b98364a3a6f6cd45072a37b26f8cc4b1be20e4c1cb8c28a077371c6098d7f11c236da775d35523be1f1275ac0550ca2496a757d02d25d93a963d083ea8cf700bc33d44fd880a13f274cd2ab1b853a4621f956e9d0731e47744e81854639fa63ccc791d6539fe33093ae8fab39fc3ea93091d023b6c13a8e649d0309dc81d4e7f9c32380414a827d171a4c246ee4e378faa3864700829517191f563ea8bc105122eba3eac28f0fa938ae07c880f10cd37de75993731dd1131e2018405098e02126f9c2b9157d35762a8952a98a32d2439f4c338e86196c3a346738d4619ca27ec40309fa02125a4c6fb010a4c9a101c1f1034235741014b3d967a0a0413f8b48967b2cf414c8c32985b2d04616828718a131e61758c7c987b3a0c61e8df305d631e26f9ceaf187b)) (q (ReplayFast.packedGroup 6 0x7c41068119097a08d42fa89bc840b0de42a489c7234208141e08a1d086e36cc0ed919f179a01dc51e4205840a3cfa1bcc12f0a8a152452d89c7034e0f048d0843714b228741b583791b26467c0ed83bf14790de61bc8a588a8b04bc2a28549a34217c425a9197258e268a2a2ca5b138e160c0d391a114b2081421b85c503e20de476d847f233e291c51e80f5127e20d441c90ab110a540ca878597122112d60f8919712de25ac52b83f52416243c4138a4522de1524526420594b6271c52c8205086f4b1c4d24205877228740d3897312e207c41028a470a9215145278437147908162e281f1127e20d441b8839211642acace886f110a08141038a4f02fe0e8c87485790f5e1ec42038a3d0b2e12d22a4c81f09da17242c085db0a2e2d9470891ed207a4f6c7e88565286512f625e86e3127e20542a4888511f6487a2f8d19713890de62e285c903e20d8c18d831906f246cc50e8a47127e03d426e88351072422cace8817040a293c09a817f00ee15e451e4529a13607aa217c6dd2a0d034e09780d3085e1b1c294812e8b2301d40398a108a53172c0c281b708131e841f787c71a4e07d63b4819683e7145cae141bba17e4242069c42f025e07cc5038a5314aa1e649ba8a490b8a034c29a87570f6223bc41788230a6a1d9420a8e110b9a15ec28b85e1030a257c4ad88e303de52d4341946b077606ea069ca550812294452980d303ea267a288c4d50b2107d651b85110aea07d452a45118846109427ccd291481034e51b895912ba034c529440994a61e649ba8a491c2215ec4af895b081214d420a86930a0250e43b2846908f6428a204ca530f324dd45248a370aea257c4ad8a5303f61bcc520842503eb175c0d187710be107ce0f98a0b141a07d48cf8a0083eb468450485750bae1e640d1877123fa443c2ca881b217e225c90f909108461b748e98a0283e710240f98a4d0ade145429485d7030a068c3b8910f1036207485f88972116108c8b187d10dba474c8d08a450dc6295a0f9c5290f324dd49c8879926ea25544a891a11496034c51a94690ee21e6426e86e3212213e447c853f29ad034e3b881a30bae06142ba8d8923fa206c40e87f30b2a07cc0fa90bf211643f444e921f01a60802204c529081216042889101134514460c281a32342467c52b8a3b1b12206c40e90bf2116458c84893cf148913e63cc91ab0fa2166488e88f6881314a420485c709f2485c4d0919f133215d43cc85c50b8e443c40d881d217e42ac89e90910f66032cab9899a89f3175c28891cf226a13e44cc81a30ee2266c2ba84250be3443c94491fc881314a48d0812f081238448cf93cf03f61e642e385810bb617c4519877121221b8c26e88f711f245e487c91ab0a7e443a2f8c7990bae06142ba85f1129225340d18771221e47f440d881d0b2a07cc0fa90bf112e43f489e87d101a7194c21387590eba034c36f45f189c601d408c81b70dc61b5493490ef01e6067c2f88e5e8dab07eca1785c70a2e16042ed86d51fa6198c1fb82db0c2a196c33395bd0f2608741e1837906b11b5669e8d5f17b510268d087990bae06144b2896103461dc48cf8a390aea36248fe881b0812165485f889714861f4421184ed23a914a652d8529149e166e2b786f08a53296c2c0852922022692294c1850346468452c83bb0b8e17148cf8a3d0aea36248a6881b103a20842cc859b110642ac87e913d11021ecc3ab80cb0d6e2e5c8d98407096a291a204c5c51036207485f90ab21fa1f443d98759081110be2178529025e1b1e7dc8a068a53176c09785cb0b0242bc2948b99125e24b48898a05031a1e841f794ad0f8e2c6c69386d50d8e074c0e290f710664232294cfb9135d10be097842f14a6281c4e08a550b8a56ac3cc8a411b9e29243af818d245656748c4856d11ee23bc51b9091105e225452882010a521b4428080cb23f1373ea7d81112b5639345298a550f321dc42c481ad03f60fdc2f0895f12b60b6c28b95bf1b9e3f6485f8fb50fa2379c36e936b06b53f6647395b723113ed628b87710b12257c4ad90bf0fa21b741ad936b20e202948798d869b9f29044cf8a5506fa0d14528927b0dc613747c645058ebe4622217cdcf21d6282c50687990ee243ac28287d10dba10bc502922b0ada28048d08fa714124244501442fa1d61e643b887d10dba24b44978517234228248488a0323a610bc7088b651fa249e2282c7990b8a160c47b88f911f6422c855886f110a41fc3ab875f140a4174282817f14124b1c29a898b1402138c7ec85f514061b8c2128fb523553f662e290ab0f661414504853514024b1c4c58e11172e101c82e85c70a2e422c496892f0b06176c0e2913d255e45e49ed95d49b9f27144e389af0b8a1e646e79269022a26f485889bf0ebe48ac83f856d11ce26ec85f919d2122270a6e7c9c50f32373c4df922b2b3a15b447b89bb2342478c4e190911379373e7d0898107ee27146e791a11385373e2e385170b021e642e287710bb638448cf89bb1b9e15940d8821d2ab23f643ab89bd20fe427c8484dcf83f62424485920127b603cc6e789bcabb34f445e655d78ebe292aaeac4b51405574e13a8e2883ef06c40fb8fa8aba30dfc11d55cf9fe64e6aae6c153029e0792ae5cecf07323802a02c37d280954ee0fd953aa2bb339405d91bb0589342e2e68d0a8f83) (q (ReplayFast.packedGroup 6 0x24fe322831717a920e605a883892233dcc3f48eb2920f00d409589d501c120e608f883891f700d49d2840e91f311941a78f6b11ef2b747b948f180aa551c66048ef806a0be4abb8ff701c1239e1a78f7291c70cf466048d9828a02aa466c43b081d227675980b725f920be71482551d7a20ba44ac65b05764632105cc7d00523ba40938e291c0e0a2c31b820b01c1224e14c812725aa3acc014843f0c564bec75a88c11cde1feca298885868e330241cc43b107122061a28cc090bf03847fc9486907318ac96e48378c4e4922410c0b7016a2082418c8231ec920be13a8f6b261239ba416c1591b6520aea5287fe9047057c6d94821ab52330240fc45b1eb9207618b9264902b0cf473748138f0a3cfa3f9c78129251fa61a78cc081af02d408d80d68fa74074256923305a20b4c66080050c021a8c13495471ee51ebe3d78f6a8fa3231c5e647b185660ad42ec4659a34a3d7202dc65900b609a23d7d5231cdd1d7619b8cc08e43267c528836b142d1b7e1fa8a548dab4b447374653a7ae279a2f8c2e707191766a368f6a8b8f0a0413a827f1ed6576471445c585de31f22e1c33f1cdd16de4c280f513b915261548e6e8a830cfc8d44539a0064bf2292c71b0c4e54ba230c6090c2e1b6a1dfcce92b060ba49a0420782a636ca069c0d306f2081c0db81851a4e065c0f783bf1daa4f5491682e712be1494230804521323bac0ba8769247111861738c7d08c24d9c1bf8e0688c30b9c7b887c505f611821dfc1b7030a349c0cb91af05ce48541df8c7d16360b9c858868d29ba38a417d8f71090a149e9a282348a0b064c2f693628413361460482f51a9508166328e0d05de3a720f7c0d3040e06dc1bc81851a4e14140cb8b1b163e0b9c5298a550b8a1e641028a510d764f9c7b888ef26ce20bc71485cd1c221b6c93a86ab03de3acc1778208840b061469381b7032e15ec1df83bb040a13f4503452585ce285c12893c31c5114160cb8ed505ce065ca6e8e290d1a13442bb91af242a31f406a82fb134a268c8cf90b308fe3dc42e28d5f133226844cd849128da1b8c2128720877f0b9c4cf823f01aa334c1df8c0889f309fc6ee43bfa35e48521bcc0d305ce0fc43d08207030a0de452a83bb040a281c1df9193149214e427c875722be294227cc56f0a2a081450381a30ee2175c897881b103a42fc44b908b0846458c84884f8877f0eec0d182e707e206144cf80d5040220ac87c912f232629221bcd59106f108161fa820486f30b9c1f885cb0bb61e840c281b7215e478411a81fb2326065c54985b9090e2ff406a899d090a0eecac0853885ff54d412e804b03c5081e17f83bf140e081c1bc890714910de617f83bf140e0de4103854922e110de2788479276a45221dfc37905fe270410380d3077e43b4524818d045a267c06a82011056224c2e187a1086e256c8af87570ece1d8c293856d146e2d249f0443794a208b44cf94fb2b5603cc4098a40877f464c1bcc2ff06f2281c0f88a5321ea081a1bcc20705fe294c4e080d306f229240c6922b0a0a150447388ef217e20bc3e983f329fa42dc4cf437985fe270472682ff1382034c4cf80d50b9a2d942be85170bc20b9c1f8895f12b631f468580f10b6e02fc7598e1104ca38a412882f1142e3dc493a901321ee148a17fc20701a60bfc1bc90af0b0208341739553046a0efc21b890713390efe85794dd077e45c43b4824d09f74bb461f443783e2482c2a2882729010de61bc92c70be10de68d08581086e0de225ac175251510de8d08437134626842e286bb0fd110de8d084b486f327144e1837913010bfe10380d305fe10dc27d90af23c253fc11784d11316281406a85c3031a0804413882b105a220c449881711b246845048369026e13fc2768a01140615b421286e30a4a10fc8f444fb886e43ac5058a050f3248ac28285410ada239c50090bf0fa21b748d08a090dc63e9c5014437886e0efc857822f125910de17383f109f6282c3cc90b10466262c50585c70a2e176c17391a11c2210dc50444fb8b8e554217fc2e7135e13ec4df819703120bfc85783f11a4d0bfe11882ff130220c406a88f10a0a27148f08a9317fa166e243934489f7171c8c98fdb0462260417389c507e21e644e285c70a2e176c17391a11c22270c21bc6bb119a07bc93a8f708813389463d82ef1d610bfe118820101aa2602103c0d3081229540f889c712e2160c21b82ff077e4784a7f8a4f09a226942e18207105a205c27d8a590ede03d423f8a4689f753fc4d291e109a225cc4b891771b0228f427d8a1c85ff10dc0f882e714b60fc42e282ff149e0634104883111e2506c8d08a5885ff296c2e382ff1fb510de06a843685ff160c2ed81f105ce08cc4d280d517be20b4418885f11e2468452c86bb272623341b482ff0eae0e843cb905d1a16074c632440988122952230d2431c51102650690eb138d034e069812e840b06840f885d908c216348a840d381a6081420481850ca5102610281b701a629540c2859b14b6172c204459b877606840db81f1041a166c8a68a4f0aea171c90c8a3c85bb0b746f6835e8d8f2d94ae4454982fe194a102c20501a61524524818d0d8d15262a4917102fe1b1e52a865383e21514905882722c51526529919714a9081625e82048a8b0fd49af44bdaa1604ba1dfd0532225081610280d286f3) (ReplayFast.packedGroup 6 0x38a417b863312b239bc13a89d71ee627cc660834f1d661a8435e88c5119212b4421921d000633124f9c71d024a403c1b89023259d275e13a82f70c66521c46288c9203a210c9788001198925667b88ee90cae3d9438e8e2905ee18cc4ac83550692330475989ab8d423fb473b49599ee23ba432b8f650e3a38a417b874312220d1c19489d892233dcc7b2889d99824fac25889f28caf3dc47748e290cae31f444e8e6f11e23dac38d828d1fe21a7c3508f7306923aca44ec0331dd20bdc3198275198a20fc4228847095a20143f79117113923c6984820a913b410ca44891090f7075495646579ee23ba471482f70c66082c2498f5d0076016c7b5871b051a331442387ef11424cd202dce2900763dc477482f70c6619bc11b8e6f04ea33146668701107e211c2b6901d0fde52247b9805b12b23aca02dc4d100e22c6458e834f19824bd402d8657088e21ec44b83b50e570d347aa423780c20abc4ea420b9dd22f341058237113a0b9c3958f65025a204c63e8c7911e23dac14c8441120e33041a393711cdd241e01480b528a64dec06c48f1979a3ba41058237113a0b9c3958f65102631f40148c79025a561c737805504fe23c47b9872914c60d3c6608165016a036440187ff0ff220248ac80f909aa134c8f089aa91e309fc45fc12d11271c5c7da4813825a127c5708f5d04e610f44098f6b0e3e4f1a409c02f04e637cc1518f3f1cde015403f87f710e6103c31a8f750756402478d472b85ce1914123849109323d7463e8c79005e049c35588131ee61cac1a78cc100a602d406c88030ffe3fd440493991ed6196c07c84af069a49c2409c6ab093231f409384911eba00bc24a88931ed61cd486d95871cde015413f93bd109e1fec03d87a10f8e490c69381b91025227611b820b179a3ba445f8f65025a275c63e802901c2200c3ff87eb0ff212b444e8eb51ed60a642209159120e23c275ac20b046e3ba45e688bf13ae31f40148f65025a038440187eb0ffe12b444e8eb51d664b243008fd91cde015413f82689fb31ca432d86a50c8a091c1aa82a30f2a3f4e7dd8fad86a649c275ac2370416265e185812e913b31f45e68ee91ee64ef4737889d1ee63ba45e68f65025a0c2c1a38cc102ca4fac258899693af2f3445f8f65025a127c1918ae11eba10f475a846d13ad3ad60178273054639bc02a87f580fe1fd43fb901d10e6103c2fe8268917f124424c8f5d18fa00bc09380e110061ffc40287eb1fea12b443393991ed63ad4737805504fe4ef47b988bf1d664b2430082689d6b126463e84911eba19841519381086a103c2ff92c925623aca11bc20b179a3ba47b8823718fa0be4014812701c2201c3f787ff10061fac4028867095a445c75a8eb29dd74bd43f44eb585f222347b988bf824e0d24737827f06d92236a4493bd15ba18c43178e6f1ed63d747ba82a3009e4d4a11bcf7104162f34774823705ce52547d68f65111a0d241a68e6f117e3dac46392e728a122fe7aa8eeb1cdd22365e68fad1eca04b438e8f731d6a3fcc1398fd31ed6189c22089511176230480e888d277a13a445f4fd384e604b41518e6f1f6b40b49de4fad979a124c7ae8eb51ee60d241a68e6f1eaa332c7b58eeb9be60eb479f4eb59eba18c45e6953d1ed60a64740d46d27324f8c4a842379ee23ba411b8f650e3a3a044ec87472a7a082a740cee9179a08dc7b2812d01da261211bcf7104162f3477484931eba18c411b953d1ed61c6c14c946d28c24e6211bc4931eba18c41058bcd1dd20c2475986a1046e3dac38d902f273108de10580ed1dd22f3447c8f7309263d7424b89850cb61cbc105863f179a00bc31882471dd22c6c58f81211b6633041aa84c31cde015413f8e81086a467c20788790ffa02040db8237043e086435692709d033ba41058bcd024233041aa8e6f0cb61cbc31f869b05723cfc0908cc11cbf0eb41ab8f5492b3528c41f48f989263d743189489118a232480e84ad1fea4ef49cc8e6f1ed60a8c55f83091d6639dc7408cc084172f347748e29005a0a2c72f895918fa381c10581271eba038424888030ffe20147b288430fd612b443392d90bfa17fc75a8f7311f20d3c1a48cc125ea39ba75ac127273925667748e29051600b424c849f1eca3d740968637087a33342078df710f21ff499d807f198201544ac4e5f9dd23dc4714863305ee2f34016828b198a211c3f794891ee621044318e5f1d634bfc6604e5f9c523ba417b8bcd051600b4662883f095a0d3c45b8eb295b32b644714ded9006210c4174de783b608fa449c7151125373e0a38db299d302bc05580611cde0a146744d5f8e5e225269ec1491b65234631786bc917f221473742a78c5a3d946608f730e2612c43518fad11a222fc15382730522522c674d5951e7d0a9e3278ee30cee39bc21a82a729192f7e38f8eae97ab18b432893b7117622f480e884104d200045c24b99a47620fc80e84ad28fa41847378cc1055e24825cbd4df19812a4e5e68f5d28da280e017862b2676496497d4039881e00e46934463a87602ac231936a93ab00f40a8931092bb194433b88a128fd25661a38e6e92ab09e41998e6e92a31c3497c4949867e3dca483c02901ae4dec99d48fb816e1a8469386bd00623fea47cd2c91d6523be21a86312aee0be44778877120e23ec08e88cb1eca02dc66088f91d65)))) (q (q (ReplayFast.packedGroup 6 0x52e497b8c7d19820c0c67240dd9ee20374aec80031c2e31f40148245056a0c0488840dd9ee23dcc0018e2901ba2f340708c7d006605bc122d4d31d65082ea2780de82df38a40018f731ee203745e680e118fa00cc16083331cde0cdc66080b51806037c7b2880302ba119442180af297246a43c281d51eea0e9469340e1858238a4319869f16362c7c0a780e11d66082c7378655048a3304830848110b646a43f782c3290e3d9423289d502de02ba122c63300ba24844ea843508be3d947ae9487007621d4207420b867a08dc6608f6520c23faca4340e19c5218cc34f8303066e0ccc6608e6f0caa03847b2870f290e12c412288c481c30b045f540dd9c5218cc7b98003005a038463e80dd1cde0cf40028cc11d662bb406b40e18c663dcc001820b1d660384157c633067a3304830885710b6210c7fa87ef12f6521c35f828f1eca3cfc2498f5d08261d7c3c28f74841718cc00280e19cde037613c8d98800b0ccc001cee90416000c0028f650cae03840208645055e3dac38f80dd05ce098413982a11cde0d2c7ae849f18fa31e4095834f06e33abc660434b8ca21c7c315843b0695037677480051eca0abc7b5871f01c2195c001820b0a1631f409586d51d6602dc06e880510ce0dc413982811cde018498a46d58c8a0104185834f04c2330415086d48a173ba438f849f15c23d7413982a10c5610ec7378651069719dc45d88bd203a21cc1348001081d0abe6af80e18cae00147b280031dd238a40708f6b0e3e0abc7038df706920d3c24f8e6f19823d7421d9206855f38a477480e11ed60a340028f650a16000a070ce290006195c352800516362c7c31c865b0e5203841738e071bee298c1a7848d0942092c1ed87a124e21f1c264840321190386774820b0006195c1578e6f04ea00147b2834b1d66227463e80330256038440187ff108612b45c285ff25b5227677482af1cde09d43948f65093e00f47ae8255199a20fc420843529ce218c6608139246216241d7943706d90abe394865b0c721a9412482af0f2a0d547e9434b8cae00147b280031dd20d2c63e80330256038440188430fd60d3c66083491cde09d44a74657800a3d94001820b0cae0b9c44e804126a922761738f731dd22c6c58f8e291c0e37dc24f8f5d007618dc44e8f6b051a10ec20793e325f52276250848d07b64c2467283608caf00147b28ee91ee61c5c001820b0cae23bc7b588f11d661a8c44e849f15c23d7413982a1087618ac4ae8e6e91e300147b9865711de1d140018f651dd21c5c18589d891df00147b2800304163ba478c931d1d660c8c44ec6a318fa4b2409580b7113a216232bc0051eca000c7748e290cae3dac146850b8a1631f424f882ba22a3d7232bce29000a3d947748f730e2e000c10588f11cde09d432b8c7d093e0d2c7ae8eb3199a10d45cc4657806604ac59080e086970c4409740058006082c774849109323d7463e8035000a0104322865705ce31e498e82611ed60a84737834b1ee60d3c66080b5023a20aca91434b8416001400186450082195c1738261054239bc139849918fa12447ae80351dd20d2c66080b5023a20be97b882ba70603621a5c20b000a000c32280410cae0b9c13082b71e7e0a8473784991dd231e41a586e9875a3d5232bc003093231f42488f5d006a3ba432b8eb3016e20ac06f46578416001432b8f73163a3dac00186450082126463e84911eba00d4774830b069e098466082a12086548473746578006001424c8c7d09223d7401a8539132e3aca29cc0b70a72037a002c003093231f42488f5d04163ba47038ded000a3dcc00184991c0e31f42488f5d006a3ba482180df198202dc4344005800612647038e2918fa12447ae803504163ba4417883f108a4074402904301be330400280b71d660d1c737827525e1000e7748f711d6a3dac38d862711de3d9432b8c7d05f204ac0018f730dd239bc140865125a22c6242fc1411b65000e3138add10be232c001889d900a037232bc8ef1eca3dc475a8f6b0c4e3ba438d86570dd239bc1408651113a52541a78cc1024a3aba44ec9f3163121a61a78eb28dd33dc4774835519820d2475994951355195e75a88ef0e8e3d947748f711ed61c6c1058f730d3e195c17394950dd239bc14094df19ca3302374cf731eca0d1c44e46579ee23dcc34f88ef098e3ad43a38f651dd23dac38d820b0cae0104123891115ba02ec09c805d118a1fbc01288b110d23f6473782810dd236f426b83709fb301740208b1b163e0a84055935d0b0e06ac9b548ef9ee23ad47b586271dd21c6c32b820b007231f417c88ef1ee63f6473782810ca22564759834f19823ed608e92d091df3dc410586571d6a00e463e88ef1dd20be47b5871b15ba232c3f7880510d23ed4737828106dd3ed60208061054223640558cc1023202d406e48ef84163ba4477881e80733dc47b5849300723ed43138ee90e363f6473782810ca225647598fdb861204ba7ecc06105424c5201ccf5d1ee23dac7748f73007239bc7da82810c9e189c38d8add29ea232201cc15100823dc47748061054202ac053843500723ed61738cd9292900e63138dbd15ba0a5c4648f3f1fea075401c4eb58cae357e9e8820a91b3017446c4b1d88ca357a285c12b0066142c75e4b1999820d3c75989598d4247eca3f46579ee23ba432b8f650e3a) (ReplayFast.packedGroup 6 0x192c7f9919126d20b9c47d8eb281bf001400186bd179a05b4020848104e63dc40038f6b05aa31f40ae83450672330475980b505e6487442c880501be00d440f8ce88903000c0028f71000e3dac16a8c7d067e39bc328833f1cde0d1466083391d661a8417984808d7b001c7b580d71cde000c0028f7105aa31f401486bd198202d408d80d910061fac46346bd80060d14002416d800e3dac00280031c5205b413d85c282db000c0028f71000e3dac16a816d18f90b5616a8e29008e0c5435f82d51c520ce475986a10d7a2f3419f8e6f0ca20c5419f8e6f06723acc6ad8cc101722de47f346bd85aa38a418a833f1cde1af42098f648d7b124c32ccccb1eb9104ea2888bd10e64e6432c42d5867e39bc13d833f1cde194419c8eb305e21a8424088808483189ca928845108e21dc3f793990d7a3d7438c820b89263d92003cf71000a000c398865b01ae39bc0038c7d05aa55841208003000a0ce475982f3016e00a410542d58006001406b8e6f000e31f47b88e2905f60b0ca6a8eb28587000c19c800484832f3458e845f094d037e05b82f301bd060e21a8ff50ff255dc8ac8f5d08b23d920b6c2fb29722114402816f2a9d001e32d87311ee2385c71483391d661a84178818304e6150413c8bcd068a330402c80b905aa215c003816d1eb9001e01d80068307385c71483391d660bc432d8731068a3304a73883f12f609545e68f5d058205b622f95a281bb0d0437440d7800a0cfc001400580063dcc06e8005127e2f3406b8f6b02da39bc143818318fa20840148ccb260a3d74425849110023d9409480d88307193c5e68499093e3d947ae946d0e2618aca21939882db035c7b5800301ba001449f8bcd062e0a745708ff318fa3d74a3688210c564b7408d88e281af000c06e8005062e530a002c0dd1ee6000c71480d705863dac0028e6f02da330419b8eb305de31f424c849f105e3d947ae88770e2610ec46093b682db38a41618f6b000a39bc13d824101ba3dcc001805925ee212c4008873105e31f441080331056036408f8f651b6612447ae83ff08261f9c28f816d0306349c01f92a4905f18b424c849f1eca3d7401d88cc800b3dcc1618f6b1c5218b406b80dd0006001475982ef18fa126424f8f651eba00ec21d840f10e222c456c482b9ed62f34932811b120e1104a3684911ec90b0e06b8e29058603747b980030e6e20ac737882f1d660bbc63e8499093e3d947ae8867179a0b0439448678c6e00ec13c8055087a50f4978482f8006037471482c301ae20ac73787371ee61aac19b90db198201644178c7d104200cc43a80d910061ffc3f5880925ee03e413c84b110cd21d608d811f10cf2f345668f64905f174406e8e6f16362c7c24683db0f423d5482883df2a9120ae31c87371ee60cf48358cc1086a0ccc75982ef017231f424c849f1eca3d74258803b0c6e103c4388809048a0a9e9848bcc848b014c09180f881af38a406e80d71ed618b44178eb3048a39bc13d82a718fa05bc92692d6854f126424f882b1ec9091606e8657179a3dcc35182c30006091424c833d007a053c15380f08caf5494422880510ee05bc9cc8656905f38a406b8f6b0c5a03747b98003066e33040028e6f04f64bdc425884104aa4b5c32bcf5d0a93127c63e40d79c520b0c06e8f7300061cdc06b8eb30d46152413986571cde09e45e68729048b31f441082448e53053c1c6465781ba18e400187371ee60cf48358cc1086a418442b88591fea20140b78c7d093e3d7401d8637081d15267598f73141e0b041548bcd1cde55b49828c7d1096127c42082551eb9035e00180dd1c520b0c7b983371982035c19982c11cde283c02c91a9290a31f4410803301be200c3ff8809000e3d742488f650962047c07c40079fea09041ff8413000e147c0b68183181a349a06bce290586000c19b8cc11ee62f34016865718fa035c40187eb12aa283c97b85488caf000c06e83371982014c24c849f000a3d947ae8e6f024610f4a3242c381ba3dcc00182e7063a0c1463e8eb310421a8c122d4d102dd03760018f7101ba0b9c12282c31d660bc47018e2885870b9c7018f711c520beca428c7c848b03741738f731ee2000c5e6824505863acc1798c7d008e385c7b586270e1a195c07086bf84e6097232bce171ed63fcc249829d1eca39bc2208c9085872f347b8869f00060ccc73786571ed6189c386828701c21afc63e80290586330408d80b5105d195ea618002848b2f3406e8f731ee21a7c0018e290c660bec1788c7d1d66091473782790cae3dac38686d581c21afe2498337172e3d9232bcf7304f23dc406e82f11d660bec63e82e70d3e000c1618cc10a16195c7ae84931eca1c3ca6f46579ee20bec63e82e722662fac7b2450b817e0afc79f839f1a4e0dfc90a42c3866e000a122cf7101ba38a417880051d6503865e68e811eb903767b98f71000603747b58add118a23242568ff501c209145e682c31d66418497e8cc1016e31f418a8ce485870acc8c883010c92192c7ba8f5d20564f0c693424581c23dcc56e88cb100a23247fa88c5203a4e647ae8245118e39ba122c003053a0ccc7f98eb3062a31f405b802901bd03867b98add118a12b480e80031c520384759906119820cf4737827b28f905be019904681c32b7446488431c5254945e688c5203a000c0028e6f04f6)) (q (ReplayFast.packedGroup 6 0x49c41792cb2aed060e0158f65028e171c35a8f73144211647ae802f0c6210d450783091d66103c3e9887081070484972402b80aa171c0a3871d025a288c35e83771ee6219451087f9030610d403f808300563944884472f9ee23ba40a385c7141e38a4194897b107e210480e8863277a3dcc1a78eb08d6b1c4435e46759dd23dc438586b51ed61d1c39f86510c4e0a048928675198222ec80e84ad0fa220b41a780391d66445c63e46b59dd23dc434981470b8e283c46d8bcd0d6a1cbc7b28b19065a27cc3f44b199eca3ba47b889d9924227cc66048db8b8e051c38586bd1ee61cbc7b2812d06ee21944218ff512f6405471490191eb920c602f916c905b3ba41408f711c520bdc5078329069e33043e6d0112a451ad67b88ee9028e283c38587431ee6119435a8cc111b224840208330828f0b9c17c82f718fa2afc714414380824d4a09ac77d0f06468c40340cd85ce03c202cd34d227d00de01b8e6f18fa051c41680591ee203347148a1906f604bc60586bb1435033601994b9108a1fec50c8a17019a2f340a1815d19822fec7b240cd8232015403f84df106101664168147006e31f47378f7100060d8c02c88db05ce0c040668eb30d422f340018a19142e263443e84e5115e3d9440c87cd026a556c7b5482d806e31f47b8882d071204bc17d95cf1c5120b60a380371059236e5078ff301aa264435d822b229e264a066c003071a26341738301019a046c7598cc1200e0d147b9482f80aa20ba02cce6f028e00dc63e8f711c520bec507832f297220fc80e833711b6016466048db86724bc47b9482d98fa000c4c680d506fa283a0a3c03718fa39bc7b889d9028e2f3446d882d1ee231f40a38bcd162e3dc463e8147179a3cfc14293d11ed5236e7b88e6f006e31f44ec8147179a46a44168b16828f09e41438283005238a47b58f3f0c7e1e149b48f751a4e36cc46d811902be051c7b28cc1016a300c7b983391d660bcca2d48db871a0b9c18090191d66236c7ae49d9806e31f47378f71163227645e6882d163239bc5908f6b050a2c5c79f49d9850e3dac39d89d9094d2c861be931c963339bc71491a904f209ec5e68f6b0e761cc47b28f73180633040a18b168f9b010458e84650a2602ac46c8e308e53168c3e6422b8b46430a070c1ad045500de07080370606081e103838c806f038401b8eb31ee22c6471483150e512c6617893aa806f03847b880371d651ca67378e171fe63dac7ae8ccb0e522f3201bce6f0006032c1b1838d05ce0c547148037235209e45e68b179bce36ca01bca19142e26342df84e5254649dca738037107e331256cd0ff0686470a070cad91cde0e0c19c8f731ee202fc18191bb01e238a4024803d0c663d745e6827901c23dac39d88671ec92b6656c8e6f07060c547f98f5d1c2e3dac7b891bb05aa332c39e8bcd0a025232576c48b20912b661be8f711d6638a4178812e959b08ec9a54a218c7e4092501d25f15fd2766325804f04c60e1c1324955a43653b2466c8cd12aa3cdc13b8e2093ab27547ac84411785275621d843d178d23ee47d8f6693572e0c5e482f1174125564aa88cc9197232c7b04955850a09ec706494f8b120f0a488c6510c5a19d493692d691df23bca9f4907997a2f9417d8c9691f738841788eac91df23bc13d8287170523c664b82f1194123be7108bc704f239aa471c5172ac523367358dd30522396a465ceab05e2387a41bc0b5023620da464c6510ce923160918ca6918307740e58568917b092c3588f168fbb1c1c042824b069a1f72439c76520ed20ae439882a91631844a79489d9b821e32440c5e12a2121d68ee822a90e704b40938c7481af035c5e2812516a520be014807e90572d140958bd2903f04840938be4900f02ac057858922e91fce0968daa8fcf01d451047b1962e2c242908a888d7f12b4a3e46bda0224ef232bc657178e0a5479b465785320a5c5dd45418cc21e243f9448185ee3d9a231c061007a054423142c385862e0c14c8e2085870a341458bc68003407c46288c9203a210c12a8cc51cce0004978416d887e280a06bc12d024232e2003c6551dae4c12002c24b1fa1000e0018005000e035c49f8317179a530c7b5816d050e170a0b6c003000a001c06b831729863dac49f8bcd02da31f44108029067e39bc02a82c309223d94094844101b24dec03f42c38006001400380d7062e24fc5e694c31ed60cfc32c8e6e82db24fc5e6849f1c2e2b847ae8f6b053a1ec43159399297a39ba06bc0050006001c3968b1b163e38a406b82730a82037c5e6833f1cde09ec7b5863929ca1e5421a846708be1e047ae8569058600ec31b840f1d6621e4403816d18fa05be177816e82db00f40a7943a81bf38a413c85c281af38a400380050006035c5e682c31d66037c63e803305de05bc4018843170a09543168f5d1ed60b0422f879481bf0cfc7378e29063a053c1a28cc101be3dac328882f289a3f9a06fc2c114d5035e71480050006001c39680d71cde015406f8f6505863acc0b68c7d05de05bc32b88030ffe3dac3fc94e70c72196c8ac8cc1086a03745e88f3e82db0154016849f1eba18dc21e840f10f21ff403f81231101037e7148007092212647ae8c7d0c6e0b0c75982ef02de493496c4007800a000c7b880071ed6189c16a8c7d02da120413986bd179a037c7b284a70e32) (q (ReplayFast.packedGroup 6 0x3304097830918fa04741b9886510c61fac4599309111a2f320f0ce291ee2080c0418001040e3ba417b863306923dcc38881e0840f081c714423788ca462a103c29b1dd1080e0418333000103de17d8c7c8107000c7b880011d661a84103870b046e0abc77494950e3a1c6c3888f651ed63dcc58e82a314420d545e6843508b233040298f5d017239dc04181210c6200bc42b8859052a3fd43fc880f2aee104403e820301ed0abe11b82071d663dc400089490e161a84386870f1ed63d94330833d1c2e55846608c7d086a116405c82f31eba0b5c4299576846f3acc7b88e2905e208dc194812e846f3acc7b88e2905e204bc197800112923acc7b88e2905e2081c000870d0e1e3dac7b28237055e2f32153c86510864a820f0c36f10c622cca4441cf80c2073c0f0429b85160a3415342078002081c139829b053a0a8c1509495179a0ddc66083551ee23dac3138ee904e63dcc32794f706dd081e7598f7100020a6c1038ee9292a04bc19682c306aa330473b84ad10c20dcc0908125179a3d9458e80388587081ca4a812f065a03b4000829b040e5254097832d05863cfc16a8ee9163e2c6c4d08db3047e379c0e681df179a41c409093af19810b5658f8b1b0a821cfa161cee900020b0c50c8297052a0a9e1538f6a85873dcc7748f7100021cfc3a1823711f22f32103c29b1ee23acc3508001067a3304161820718fa0bcc47093011eba216c02787ef26a623447ba4207862a081a161ceb31ee20df41c1812f05e631f453d802b0c0a09c214dcf711d66000471482f1025e0ca419f8eb31ee238a4178812f06523dcc7b882f10c663dc43508001067a33047f6906084830554111420b8cae3b84768829b174d03761618df5174e0a4c77040d7805e00a463940ad81ae19d45d3405b9bc23eca01bc0ad212500ae004801301e100067378f71005609cc0008f6b0ca2189c01b8ee90e36016c63e82f91f6a04bc6608331065a037415b8f3f2a3a04ac7b28db32a721ba206ecfb519822f3435e88e680b700047b58f71006e3ba438d8e6f005609cc02d80dd04160c243978ce502320dc2105cf711dd21c6c31386511d6652544ac40dd80b600047b58f71006e3ba438d8e6f005609cc71482c705ee1f346608139162d016e0008f6b1ee200dc774871b0c4e39bc01582731b6a2f3201bcf7100023dac7378651005609cc01b8c7d00b60acc71482fb297204bc41f832f203a03743868eeb1ee5037617d891080b700dc63e8e6f00023dac7b8802b179a016c105824101ba3aca120cf6b1ee21c3419c8f7284172f3400180dd1d660c0409780d508263d941c0882313410376179937680b700dc63e80011ed63dc401582731c520beca5c812f108e0cbc3f780dd19820d3c47b403780023dc40158037029e0acc01e8fd51c523acc1789376806f3dac3138e6f04e600dc18a80471b363304105805b0ca2301c33b8eb311760ce480e92f71ee5082e5e6946d0882082a01bcf6b1cde38a401b805b8e1a0b547b94037806e016c75983391ee61a7c3ae827329be3b8c9038f65095e10d41bf851280b72f3417886a1048100de3138273070e04bc17882d51d663dcc34f86d480033dc40158273006e3ba400087111ee6016c63e82f9025e0cc419682bb069e2f34660881f0052142e1b688631002510202dcf71006e3ba4000871d1eca1c447b9802b0d321a3c342869504e6016c15d8bcd0a160ddc660813f113d142e39786b109e21f7438443779dd23dc475994950d42020a000c0371dd200ac34786850d2a000c7378f7104e6259c5288963000231f417c812f06620cb415d82b9179a015409380290d7a0ddc7b98865117a1ac43fc8a571f8a43dc03d88732bae247a000c69900061a5451c8ee91cde3dc413980cb0a16000435a8cc105763cfc5e6872b0e5e0d3c09f8f731eca1a7c26980068e573ba4a4a86bd1cbe3dca02dc4931eba3ba47b8802b04e638a417b8255025e21041948863069e33041b6812100b62f32000cf711cde3ba42858cc104e638a417b812f06520d3c7b9800113ae082a285c2730a1638a415d82b9179a3cfc90481211d660dd443287eb277a3dcc1d6872a8a170bdc1b7886510c61fac45992cf25e900de7b8802b056a38a401b8c7d05f64dda1a5c4df133d0376a5c8845100a0bec016834a806f00ac7378037057e037479f4037856a38a41608bcd1ee209cc66080371d660c0c285403785e200da3e8d4e720611cbe05f830923751ad61e0951b138519d64628ede8b8f10fc9e3445f9d564a9c63a434b816a046c06d4183862a46ea01bd4e7107e25ea015c0371ee239bc774867500563dac38d82810306117c020834b141e171c63e832d0d6a3ed4660834f11b23dcc21a8dbc8d6b3ba41408c7d1ee21c6c7b2812b25a2264442f8cc08b8f3ba47b58281141e3dc438d818308be189c01c83091eca3acc4ec86a1086a25721a5c0371cde00ac7b581831dd20a047b8845f05ce0be47f98c7d1eba00e41a58f6488bf3ba41408f710e3638a417b8a0f06622f541b7843510ca24843f595231981060e7748bcd050201542928f70805700dc737802b179a4f440158bcd1ee23ba40a385c7141e38a419881831eca124c02d8f5c8307051c4ec843508be33347ae402b8cea000c77485c71ee2051c397802b1eca1ad47b98a21086a11647ae818318fa) (ReplayFast.packedGroup 6 0x15401c800101060cdc7598499029631f44d080d11ed61f34ab740d18006267c2df8001093231f41398363179a1adc33782b50ef238a44cc82ef08b24c647ae408380722f3466080831cde0aa47b580d11ee6035c7b28713088212c407cca39099a290a06bc039010639bc1548f6b053a38a45e6802d04e619d2068c0390b86020e13980831ed62f3406886e91ec903463e88cc081072f34660805304e600e415a8e29005a03447b280831ee612c497b884f0ff6203c03d80fb036e36cc10682388107330401c954f01a23d945e68039056a38a4016800100a609cc0418c7d093e3d7421e87f481a300e415a8e29000209cc5e684990e9231f47b9954f01070bbc9bb4039979a0004774881300723ba45e6808301a239bc1aa8f7301ae3dac14c87151431035e041803901a239fc73740d180722f34774827f131a285c50c808301a23d9426c810b1425034669e898c810700e47748bcd0002330402980d101063dac14c8a190e2a3dcc35283490cce0a9c3228ae10d6a31f463c8709095e1f72041c0d100723ba45e68b1f16361f4c06b8f6501a200e477480011432285c4c6871709b205947b980831425035e01c80010c720344330869b16362c7c7748bcd0fa600e4281898c81a32f34660805300723ba40008e6f04fe28640688f6b2a461c7c328884f1eca09a43fd872a81a32f347748e6f04fe00e4660893900a6000431c830b0d4a196c3ca8311069a3eec93840399dd22f3400088130072035c1a380d701a23d9477480f91ed61c7c1398bcd03020a7c7148df70821060607c80d11eca3ba47b5871f179a11044aa8a3881f300e413980d705460d1c7148ee91bee0c9c834800104aa127c7ae40d781a23d9401c82731dd22f3473788bf1ee61b7c097886900aa00041b6826910ca21842fe8601108612b495092db1c520c8c63e40d180723ba406883551ee6035c7b587151a7a268206bc03901a20d1c06882a30002126419340d1979a000473780d10daa3daa068cbcd1cde0154121800108e600e41398ee9000603e47b98655277a09a442782e70ff6142c35590db0932124424a87a118fa381c7ae80d70f8e03441ff87ed00f6490c0c08d268a170b9c6fb8c79057204fc8ae40f98d4a196c261834f0e120d5c34f8657120204fc19340399dd22f340008cc1024200e47b580f91eca1c7c22089a11472059424f846c81f300e47b58ee9198209cc00080f90fd23dca07cc50b179a33041a4866700021a94774812100a609cc153864501f212bc35a87088a1700e47b58ee9179a33040908273000239bc5ef86d51ec900e666082731dd22f3401c8f7306160a8c2858f650e2e12c49f58a428a17000424c8e29005a3ba40908c7d1c0e142a185cee919823dcc0008bcd0242014c58f8b1b1cde224c32a8f6504d20b9c40f86ab21b6174424283db06c100e65e68cc104e600e473782a306920a9e7148ee902423acc6fb92e506da17fc15340398cb6000435286391dd22f34660812100a609cc01c83710622092c18586230406298a188c0011dd23acc33b8311246e37da188c2690c024b9201ccee90cb600043528639179a048402982731042092c1858a630ba212642488039010a4374481430b80020b9c188830b04d20db463e8e290bfa4ffc43248219dd209cc40fc001093219da404c1230236202233acbcd1982014c00084911eba51b433a4813824e04b4404cc7d09323d923f4c49115251f7605a8e2b206d03e677480011d6602e407c880910c20db424c8c788fa70a542a08f3e8cb30a1c410956d200e38a41738ff30cb11f46000849918fa2f3408d828700024dc43e6c49128d91d760008ae1063a366c714804910ce3d723a4c001093231f408d882100aa4c1442787fb101e514c07c8435095e36cc0af851284d340cc134472b89320b9c5e68c7d1c0e514c7f9946c8dd3110402a8001118e332c4278f5d0ff6127c8ac8c7c8dbf3ba400082e7069e37dc4098c788dab124432c46779d6631e43e8463193aa18c2041c6a50c7219dc2ee866704921e54041910d0da9020e27b91f70b0a0dc42d080828dab1e5451387810f12469a35ecca105de325a184c30916891ad633382490e0e3eb234fc70706ae49c233bc0ed14c519d696693988caf1a94123864524e118ce36f8a068c633d7c5e2843f1ead0c265d082ef17050b7e75682ef1c410b5616f82d50611104e0208262882318b4016906686ef15ec3b2878a86eb06c4a3b4371880610148e542df85be2f92184cca7023e3b7a16fcc4d024a31d216ac12b023a32e2161cac515d20bd453c4037808200da13ec27d05023cda157c82b174e31340948ede8537156c0f4420795c655c453c42038ec635ba0f0c6412071051e7108c7705de3ab2041d08d296100e684691f280030004041834903c2000401c82a31ed63dcc7b8869f01060ccc39f86271dd21c6c442896112ca259c1518f6b1ee6193c1508bcd04e60ccc774824902422a4c1ba864b04da219445a8749216900e6000808303c20d2401c830918fa0b9c7b883331dd23dcc3888203068e0b7c660811d06e6218c459814715ba3daa0a3c967163e2c6c12486610c7e1a6c2c290f7292500e67b883331dd23dcc388820314320d1c09794cb1982051c17c8f6b18fa0a645e693ef0072290c2588f6484073dc41998ee91ee61c4439f8347028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28f43ab93952a05175607c95ab010a53ec07981190b7e178c2ea95bf24f61ae44b28a571486136c4828f650bd61b9c1f888a505ce0b6c8558eb919524fc431788b88d7303e4a7d80f32b5616fc43e84e511462294a3390bf215629144a687712b32487c0978ca927e21b8416d86b90eb254022eac81510fa13942ea88a328ce1e644768a3e902b292c2f48a56901303e42df81fb29f656ac6ea80f31336269440489a090274fd49fe479589b6290a392c5e509be19c439244b99c1236720ddc009002a1e520cfc70d1df103e67e7819f130203e43d385e3047e17840fd892b2256544c05891530dba156c07989c3138a21f427285e9114626fc44185cd037616e44de84750971203e85b812e81f33f3c07c85e3033e08fc4e3880f138a0ffc8c98d90901f07ec0cf8981121624242f1823f0bd226fc2bd880f0b9a1bcc4de84db2446228c45290bf21fa466c3ab83f324c649fa407c19f0bd226fc4c085bf02fe203c91188a5215656dc83f480f89c215e44dd40f99f9e178c0cf823f1302271c4e1887d114649a4079811501f226f228acb7b1b26049c60941bb8a2e55920cfd2291f9e06ec8b2880f138e1dc40dd85e3137a567c0cf85672b8a0ffc4df85150ad623947d18757114646c489d89ba901f3f3c4e289c70f3223b44df857b09fa06ee7e781ba8a1717446948557229113de27b955c8377178c4e389c32b3e15940dd83ff0a1634a44de450b8b7e13642f588a3114a42fc8459163212106ee4e287990a1634a491189bd0376228a404c6e309b224123fac27b1221118e15584628a830ab42a045398d0a2272216c2eb0a7106760ce842c8e9315643a446df85f21b7a3f6c37122ad1fa61e0932a8007048c001416d853205b23eec62712a104162c29424805704140154243845e090a1bbc77306ed1f4e3b988728fa3158488646038c42180a3e6c79d29c11eae2ee93da8f2b249c0c947798ab2479a20bd40f082d10b65b2842c8ebb1474ac941d7807e075a3a4c54d2ad11cae2af95788dd30e8468f46df97de305a36ac15523051ad63bb88328d3f2cf46164677862e4e8a33acc45185119ce14091248cb30704774410d822a021408646578f56250a32ac77b1d0a3c52329cc3718a6562a0c5c5090e861d1433f818a8c03311c17d8dee8bfb16948a345d5949a3ef452245c59c9a26922e1c9a900f2264a2d5c56b0b551706126824b2a95163612580c5170d15be02b8a488a9316f484a450b89be13644dd9129137913362bd878a895f0a5c6e1447f8166371a239cc711db60be47a74411857a1e4a1ffc17f22e206221c6cb5516990db639d878c84273374a998dca838342141c6908506da17240e085830be6134423f90b328f2467c4ed89dd0b6e279c1a584250976222441e83f504250db62e481c12aa2272a0e0d591038108062f181ee838317242c085f7046a48a42e485810bee08d42f984d108fe46848cf836d038226b44c089bb137a270c4e385d5084a1b8c3b8950b03f6464c09789bf0312035428a856d0402209c44188970976067c47f41c183820e362f1837883830db42e485810bee08d423f919f13ce27744ed89850bae10942ba80752326068c3b881c113be206c28a889686db178c1b6837913590db62f183790b92160423f85f309a2467c1b689e713ca27748f889da86db46844f1434b8ca6278a031d31706bd017e02f80631fb90c462c68544861715bc0c38d7104010c162e0875f20fd0b76adc82dd00490a9e2518325094909a68cb8a088487160c4db41818e1a2e2a095c3f5141503ee9318d7a81f31374a3340df871e0fb206bc9c7138a465c4d740d18b824652041c12502562cda03fc12917c100e65a18bbd173d00b659d8b4b05e22cfa001c0530ce500065e68039000600b419b8eb301063dac03f8f7300020e3419e813d1cde196463e400180fe3dcc01c8001005a0cdc7598bcd063a0c5c63e8e292ada2052041c039000200b419b8eb300062f3419e8e6f00fe3dcc0418f650eba31f4ab68e29062e373c535408380fe3dcc01c802d067a39bc00083371d66000c5e68499029631f41c6956d062e38a203fc039068a00b601c8bcd198200b47b2807f1ed611040418f7309621c4c07c4083867e39bc14386e880ff00b47b28bcd198201fc0418f73096203444cf899b099a4fca068c02d1eca33040418f7309622f3401c807f00a64fbc0688e6f066619cc75940d18006284c01c8bcd000209e41418e29298e3cfa041cbcd0072330403f80030002020c18b837b01be2632041c65b0f2a1a94531935115b21c22016cbcd0072330403f8003000200b4041838d103a2632016cbcd0072000424c8c7d0052330403f8003005a3dcc041838d05ce0c14759906120065102041c823007100b60018039179a0004016838d131a0c5c06f402d8a061e52001cbcd000200b404180031eca50dc094854908d9000e01c8001000600b2041cbcd007200b403f8cc10232000415f80831eca50dc0948db318fa08fc11d821d063a02ec90a8fcc81070004001c003093231f406a937680ff2024000402d8072020c19e8083007239bc0688f6501f63dcc0168e29056a3dac3898dcf134100b65e682730072020c19b8e6f01f63dcc982884f0ff603447b280551d6600b406b807f0696268207dc083068a00e206bc385027a171409740d1979a) (ReplayFast.packedGroup 6 0x100e0428401080a100c7eb86d5054e48fc92b44c7810a13bc37d84c6916712641d7432f865e4a64097489f8eea432244ec50f280d226ea388d5891271eb40f7488d8f323f8a38accc1043e3d5222ec3630e2a214a227c44f08ba15a2444c28511912216058891890e7137426b8a3890d3092c837486595ae2ca41498a7090c751547848f950e3e3e3242fc1db1bc5067e0cf8ef51dfa1c3c77f419f833e1c643898f02833f067c77b48539a3a1c5c38e8f908e2b1c5438f8f88908f2d346158293190d211653b8a74908329fc56b483da96635fa09dc0f3027520ce0ad814106e249ca417c3a11b951a2e8d2850927361d1c3458a2c905b145c2e680eb271d20ae6df906d1c4503de7b880f71c51208e6ac8dc705f6304a410d07b27e107ce2f0857b03f607ca40fce112b6920762849544903717344d348158ae64a0a409c4150209203e08591b890131a14a0b47e78eee45523f1c1ab20a90e36655838d0242049c5f4476f9cca2e6c1478ddc8ec318443428777296d1d6e38c8ee08e4b1a14a0e46f3a4061e4a373c403080211a2370c08d26e51ae635c856508622e1a35ccfbf099e16d443a462f8eee1614a0a427784ee2e32309ce391e960a3c5eb40f98b1203e43c6878f27a23e7a2a8c5510aca07aa2f3cdab0e3e36b22e2c0b101a513e673a82871f0d09d613a85c528e613e22eaceed179e049c64042758b8a2e3413a8b9a8b8b2ebca398e008b3312449e445978c120e422a4c015072113163f3899289770a045b544b78e8e124c326444789b213944c3442fa50240d493f441b87222ab20d0c573034243ec937436f9a8e0e546a442d38d4a1c220e1c7990ae615220cec0152aa904ee272836b00ee19c439292bb088d04ce1b5872482030dac80640f9a9d6050c0f140b1826603e4080813b016225c416987a12b8a293c0c6862f22be35ac51e413b83f6040408c80f9035a17842f1813b033a42a43ba95130b824334add88e2833b04ec080813312e229642ea876922e205fc43e88a5211655f4407413b8276454c40a813b0eea1f8c09d805707f607ec2f181010232544c07984e510fa22bc40c876f025e0b6c63f88a3110603e43ba90cd0dba454c0d685890bc21b8425d8423281a15a209dc101026616fc4b88a4f14b217542b584e50bce229484586e51f7204ba080c13301f206740fd813b223e45c43099153009a063c4b88101134904ee2f180f9033a06b42f085bf02761dd405891812a26433447189a101e61b74262842323b6266a0cec0f9026606748a985c4833b03e409d9181133a17a44d1413b826625c41694133838604cc20d836f085e03e40fd81190f42067409d83ef263d10be20d813301f2070c3e782d3048e09242bc909d0d2607540e880a51aa224e220dc0f9038604cc21785cf0836184c3d081ad034a063c2bc442f86de1f3c07c82d312c61394ad5842e86df04cc07c81c30f9e12dc16985cf0836184c1b7818f22e10dbe25b95a6826703e4ad5805706de3e8c2cb88af103204640e180f90d723ee4a7d812f01e60354099813100e20d8c09781ad0b32532434c87e9078236e48d2924323811b960c690b68d7303e426d84e5148618bea7d8599a7c21a4c1a291e48b2f15ac3e782d3245625aa1b7c7cf01f212dc1b741c381f256ac0e18119102610bc7dc812f0b7e17ac457881901aa03e4a7d80f302660d94451888307ee165c452908b010a07ec2cc862f22624b12317c7a1299e3604508459983860464409842f1f7204bc2df85eb115e206406a80f929f603cc099836503f61e841fb94cf0b2e02146c08a128b2f070c08c8813085e16fc2f588af1032229484588a3110603e47dc94fb025e03cc3b78a431472563c962442f8b7e17ac45187cf01f20b4c124894b29f60fdc07993bb2a5651241f8842f12c5070e07c95ab01f206b404285990f42165c2cc81c30f9e57141b745998f9e03e416984b79c9a24020e1c0f92b5603e40d6808503861e8425b8597801e00840d244b7896e070c07c8085035a447c8b8804d031e54ea0e1caeb0f9e03e40d685bf05a6252c4a2890112c625ac95b822d0386228a25bc7cf01f20dbc4a589531202258c4798fbc86df03e4ad582d30f4203e41b7899d13360634a7d80f311ca3ef43ab915f13410dbe72680f8820306b4116810085a7175407c8589035a17842df86b905a625cc52d81fb0bd2293c37985cd1c22291c3bc84db11c617ac21188a3114a53ec44190ab01e656fc25b90e10b2e423a169c6b90baa03e42df860329f656ac07982d32b7e18bc52284db120a17ac36e88a3114a220c845857901f256ac522851729f603cc1fb81fb0c0616240d685e10b7e28ec9628599272e0dba317c0f90c0653ec16995bf2b5616242bc81190b7e204c2f588a5215618bc9f8436f8b9a384409787791b0e541a169c0f929f6044407995ab07ee1c2c2c481ad0bc216fc4048a4d12d225b4522818d1f46136c47288a5120a1d843ad908b0dba1b9c37288b5216e215c432812f05a60b6c1be950715c64dac139869511360dbc74448098bd2015a370c5e914891ae62ea80f90b8a180c07c94fb1c9a268c2f4899d2b7e03e43cc8e4d0b121ae42bc89988d7315c42a4862f8eae43822eac0f90b1216fc40494fb2b5603cc04285d514b2296c523887d0bd2228c4528a4f110642acadf857921c2)) (q (ReplayFast.packedGroup 6 0x6ac82045298022053c07585288cbb08ac49144819c4212047704621a61e1cfa02cc01103aa016230fc5650aaa466216dc2db025d17d668c8aad02ea17d40c9461d865e0ce46df461587723a8a2fac5f51a31031e21a869a80cb00442b0855b00ca40f406380248beb0714881445595d628dc52084d514a1034622a851701a20fc41909475079e0f446e28825160e2b5c1cf8a948b573eac82a4579802215a4440821d1f8d0dbe2bc897506dd15e66678cd10726331a22ac0d107e20c843ec94750c82502a068c455032e162422a80d103c21bca2a7c1c10af2285a22ac01101a20fc40078cd70ee656ba153cc23187d075e11d86031b4d0346008800f0c720a9c32d86a50c461f4c00882a70cb61a9400786390c460fc4190819701a2390461f40d180220a9c32d86a50a9e1c2400786390c46065cad5817f07e20c8418d83250eae1df406881d708a916961dc89cc8a9f00440078639220d134e9f99437133d0a9e269877d0fc2153c269874f0f52184431c83f106420c3c18d8325054e0fdc1f8832506360c842a784d30efa075c3ab817f08aa03460e087d30d3216940f789f913f627d44f6856d01a116962d289df0b56279c06889e48b4b015c3ef85ab141648ac5064455939a1f4c2bc837883af184431c82731c6e1a6c99184550fa6075c0cb42a78382182c1f882e707da16942da81fd03f6410415385f504e64c4c71b460b9c023b6c1c98ece8beb17d470c8ea718e23d1405b82d120ae48ea2fac603023217d41c98f2f10aa3a6a301c23b0971134e2a783f1064230fc3a884d28beb37bc42a8e3e8a9f0fc41908c230a9e30fa2bcc0570fbe27f22a7c01107e2003c977865d0cc205fc190830f063637043f087d506b60fcc1fb89cd06f2362c4fe44f3960e2b5c1c98afc874338cc1d08f8e8767369c4178d58815316243c840179896005c05483a30742308c27983b319c1152e2dc91490bbe1c2227dc83d1b2513ce611839119ea33ec00683a126aa337a269d077288e065a263c54f0abe1e3a202c3151fe5100e18a829d14f50a0e93183c5238d09de3b78adf050609da200cc1918961ef400b86e90746483a1d9c2eb17d90dee1bd83b3072a1b7c67843b39a0a30e21bdcbf105da0bcc1ca8c4886e32d3417c8bae8353310c1948395035106860d083711e260e747a6437183420e8c1ca8f2a86533b2c62f82eb1d2d06fe1ca8c5e83532fc467c41a19a72344c1cb8d1a8277561c73d83cd07563cb2080c3a31c7502a66f88c1a8043070486740178cea31546ff400f8152005c4848573037625ac2f182470042003c1268919032602c40c2892d0472331c6678393169d005e00b81bb12d602a448c80b1125a465ca168970802f02a40dd896b0b7a092c124824d1296005c4b184d9110a24b40d381010eea24643d3904d0dfe03cc48083f907c64efc1f84101815206ec4b5888506e224b200bc0a9110a252c00b8589015224b4080813b070224e209dc1a7077206840d4897107ea473409d41a1848e0924126866f0e761a4c4a2857109a6383c7888b031cba09e41d9854a8203005c123824904220b8c49c40178202005c0df81bb12d602a419485bd125a0e0c480908512e2441485e84e112a615e44a2413b87062402080c1d303aa0f040808938802f0f0449c801703aa074c080c24704924f0200bc0a9037625ac1e081bf002e04042bc80a9037625ac4a9856b0de22462080c96306c624e42de85e3048e092430a860d128a1a6c2b884df0bca508412788a7115e1aec4378819025e0dec4808513020211e409d4017837e1004007801720160682200c0a90376258c0df83c10c3e18343c2876d0af224e40078017128a02ac26f867102ba3e1a0dfc3c1127206ec4b580a9048e092412684010f0a42144b882750f3207540df940912a510061248247078224e442f88ce86e325c48cb891886532214054421187824a3a0ddc0a9123202c449681a70376254c0c6832912e2470c1f98210865324642b580b125be24b20dfc75f28322efc79841bb848e09343b4917109f60686123824d032b35646ce839b1b9503161438b7e815342140698918810b2efc50f403b8496091c9b29245025d008e1948e23025d007e2d1926a8033004412580c48027005c04381e30022004c0dd40118032021427886210022008c4078370803300644af91a100750066481803b0c0600ec49a894709c2065403a85e3003e004400c80a9010a08f42778b74832b007c485403b803e242c48181bf123a0064008801f032a029c4b3893b00e600ea0cac01f010a004400c819500e202a42c286990dce1344279895f124a425a0cac91d12ce365401dc03b12be249405881a1125d00ee00f808508020044011942f26fe06544a384e309da2d8200fc03b003e1624042896f0bea247430e86210c16257c058892f03e243d444f89728077007c8578401223e257c201892f12ae00ec3cd8084880756ac042401f810a56ac00f823a865b00d4216403ba31e25ca00fc01f007504ce2c4906525c103c661e832d025d00ee0428401080a541200fc011003e131c07882e70b12021430e80232b560b6c1c884030bea249436a831f064a0c644af84011afe36dc6ac8dc71b2600ec31b88b710ae216c4218ff50fde240c4b38255081e522409946d58022007c078861d010a008c1c895ab1b66) (q (ReplayFast.packedGroup 6 0x9a42c580b106f217940ff84f1021211e4871824700023d9402088950fda3dac1a1871f1dd107fe56f85e5020e162c0588fa11482090452a879906f209a412381fb07ee07fc72692010cae21d44e085550e12013c02085110cb651ac51b45e59f422b7c134858b016229542f283791ee5179636e86e327da29022c5cadf0b161b749f6834a8b172b7c1348fa113c2162c26f84d913b6442c4ee458b84823e844f085bd13ce2b7c13482470ee2487c47e88ab0bca20543eb89db135a47bc4ef450b8c8a21a2120cfa10482117654989e484833e8412085c513c10ffe0fd87bd20aa3a92120c45d0ba22b7c12384bd1ad219741ff80e501d6259491b88bb0c0a181c31f887f0e1209021ffc0b104d243741a589dd09b23f2488f83ff032e2ff46998cfd05e6140c175858b0e4511d686e8ae110fd11762e8810710a6235432e837f038239340fd83f71f52156c9a2847503fe091c43a8555250a07dc55f84d11ad2231430f8adf0f42142c2e2845c91ab174408388d491bb07ec1fb925491ab1e840fd83f70f8e16ac1f348538ba21b6407683070f8a27ec2d9822b192643048b8900088bb11744f089dd13b60d2c4dc87d68b17214c4f088dd1156235444187d713ee27bc4f586e30bca162c9a3485390a627c426a89ec90a7137c26c89e8848309a40fd91ad033e04fc120445d93be02c4524419f833e117438d8852905f183c23d882e95d723444714adf870614240838abf048e07ec1fb81ff10e92b7634a8740957f011c0208164952b19b43114a938162294a06fc30701bd29fe6b484a294b3318c5fe839d191928266848ecf073a3c2a49dcfa30ebe4df2134c9e3127607bc4f1893b14ae296405882689277278c52c8943016228240f8916907ea20d48458d8f22de292a173c2e7127524b6173892c8cbb0b9c32e401785ce005a09dc2e7027521a6173903e8c370b9c30d412f90d204ba40ec81d025d1a2e173868a90570b9c4154a7ba84e04ba488c911025d16662cc812e85ff0b9c17f4a77a68604ba53ac2e722411aa617386a885bb0b740974a6b85ce2e42531c2e7263511861738460949f0b9c94b4a4785ce485251fc2e71a1528b6a02812e94574efc0974a25a70e04ba23ec47d025d23de47b812e91cf239c0974a2385ce49d2510d225025d287e8ff812e941f4db409749fba4ba04ba4fcd4e3025d27d66eb812e80570b9c01549f385ce37ca4ecc2e72529275e1738e0493ab0b9cac449c785ce46ea33bc677025d26f61738ce4935f0b9c6f549a985ce56324d3c2e721b5264e17391ea93230b9c9d34987a74204ba33ec67d025d25ee1738cd892eb0b9c822497385ce4f0a4b8c2e7222125be173904e910f0b9c443496d85ce30024b4c2e72985259e173929c92cb0b9c516489f913e04ba4b1d34f025d258617391de92bf0b9c9aa485b90b604ba491c2e712452576173931c92b30b9c55f45a98b5204ba4abc2e7252525561738a2a92a70b9c946495185ce490a4a6c2e71fe5252e17390088d931b240974321864204ba191c323025d0c5e18b812e84af095c097426585ce099218dc31b025d0c4e189812e864b0c94097431f863e04ba1f7c3ef025d0c36186812e862b0c540974319863204ba18ec31d025d03be077812e861f0c3c0974307860e04ba180c301025d0c0e181812e81cf039c097425f85ce097a130c2e704c10976173825c87130e240974387870e04ba1bec37d025d1b46368812e86630cc4097432b865604ba36bc6d7025d096612c812e84b7096c09746db85ce1b6a1f8c2e707e10e161c2812e81c7038c09740e981d204ba170c2e1025d25269f4812e8db31b6409749478bae1dc40d190f11b111a3634681c10ed2536488f40ed81da04ba4a1c0d313c524ee90a9333001617347ce49399e7a009249ac8d10f2124be5718ae905d22b12496c14f0d5124ae58f9050924f2d346418c351996321a32ecff3251a4a5c32e49258166354a310d3150c411afe80e86be92433d8470f82f71dbd24766d78d4b05ee361248cc6b10c4520b6404816509e21c22008c011105907ce00881f290d3004443446b980221ae207ec01101f924460088a2492170044a1a458d802216320c5c011031503ee00880fa85bb004416e40058022001221bc011086d2206008888090eb004443a46c780221b1a484c0112969240e008946291ff0044ab548f9802257220f6c01103d923de00893ca91e7004499348ed802256fa0d2c0110349239e00892ee8ef300443bc48e5802257023d5c0110f55236e008909891b300446bb48d1802243da2e9c0110ba51cae008872a8dd7004437547a380221e8a464c011225923160089272917f00446c048bd8022304245dc01123b922e600890e6916f004484d48b58022441a457c0112419227e00893a8910b0044a08485f8022449a42dc0111d1921560088fc4907b004499b482f80224882061c0110185206600892c28fdf004481e42278022089a348c0110d210ef600883bc8dfb004437e479f80221e7a3eac011227d1ea6008908c8f37004480d476f802244e237fc0111fa11ba60088b868d8b004436246238022188a012c01100491806a6293f705e21802373cbc50e262f1a36fc1ab2a191b561e383c51a291aee04f82ca8c37183430d41eb8a9a156c0f546138c261aec148829317811aee8528e188ceb) (ReplayFast.packedGroup 6 0x203c18d832101920d741358024864314cc29882390ed608ec04f83c110121d9431186af09550c6e1c2800f063e28a442d42ad838208ec11c8fb3055a24a2187c7752b8d037e84281c104760e1411c85890782037c34c87e90c921bca06fc0df038208e411d809f00b60ab46dc82db070a16241e08033218203b451284a70c92508c0a486f30c2e20b4a7c42ad85b6070411d8385047200cc00781ab10b6289412b87ef101e500c01240df838208ec1c28239051a243406f428d8782003c2e940df838208e41e0823b070a027c34a82cd04ae36e43248033001e037c0cd8765113d037e1e08385013e1a541668db90c921aec0fe818f0eda1d3406f8353103902a61e080a885171e344a7878a84db09cc59788cf03aa0f0a092c125023e2d0212ac1230b1501fe5f3812d00fd05be0b78a86844b38e469b83a51f2d06d60bc83cf078a08920bbce011a120e94785416f87322b9a0a2c54f1399043ea258ad307362cd2028c5210add00ce0a2805102de075401f8033021e1244190831b0382065c0c9851f02e2567c45a8dc31b2635646db828d0e0105be019814500a21b4418d816f02ee074c26f417780a2065c019810f09220514190831b001e0f0c1648e8b04da1d94473416f828a05bc1e1831b064200cc0b78177119e051402881c903b21b4436c86d70d92043c43f803309220c8400788d10f1647640da87090cca22c42b4851f15ae1c0459141b58bba4e220bbc14500a207240ec810f0d921b5c368800f0cce239c28d81770e12177c3b7949282ef146c2ee84bf0ee615a20b7c033028a0c8418d82c90cce0f0400788e7006601441bb81968067043c248814500a21b2436b86d90da2003c43f88d10f0a1e2474580331162289c38492f3097e15a40e481968067051408780510f0a124474580330782065a019c10f028a0144187831b00664c340ea8465255900ce007831b0642051408786d70d9221fc46881770f0a1244745830f064a09d40bd80331bde38046158e3f065a38ba019c27502de2f6c5d78ba5169a00cc216416f968e06d40b78c83191630d412a86bf107d06d675b8ec11c9654c412a416f816e05bc40187ff108612b45c285ff05ad05ee2e2854e82ef124436b86d10cc20ab4473869b0fa2146c21a846508a22bcc5388ad716460a2c666410f821e0c3c1908325063605dc0bd8145021e0c843c2924e82f71b5c368810f061e0c84192831b001e0f3c1e283d102ee1f843d188e704d2146c5928e33190a3ae477d8825006602dc4618f7910ae2164421880504aa0dac06d41779c66321475c8efb1f0e3af482b88c2828b1b6436880d080d7125485040518d921b5c36c86d1061e0c84192831b0cd61254242817b00a201ac308851b0ea60f3c2a5406b8cd6125424886d90dae0c6c1928321061e1b44364817b00a201ac29e87d9001e239c1e2866706b21c1432d86670cc6070445885890b0a144c0a282c9078501ae3a7944480a3121424a8491010a26cc8ec94450e9a16e4042874b0c2226cca3a800f0f0e0f2493884c3097e0d642b4806b0fa205dc1e082ab036a014426c417b8cd6121424a84910dae1b641878321064a0c6c007817b28ea02144d991d9288a18443a5874d0b721e1c1e4835b06be019ca4982ab00a21fba0bdc66b090a1254248830f06420c9418d800f11fa18443a9874f0ea21f641e2835b06be019c9d794bf05561e2c0288fe1248e05ec01248fd8cd6121424a84910dae1b64187831b001e239ca2283c50fc20d6c1e783d10cd2491c3c5466b8d921b5c36c810f061e0c8418d800f1c662c9469983a507323e3c792940b02f21d3c57588e7078a1994335835a916b07045614895ab96342243dc03f10f6075499c4833810a20560e9819489bf4d640b34085810a382c26f8f308fc3196c330835a8faf3ddc71683a51a591e567a88d588af338cc7c783a51a65137e1d28d1689b315e407d41418b5e50341f6410f8382043c0a086d103df134c0f78fa7117a1e544d041ef94a23e9c45e4141821e003c0e081410db21b5c36489e109b207ba0a0c10f0da205040b344d98ede1f820b3d3b104d1050636c810f09a20c9418d81c10e1603449f78455102a041c0e0870b08aa136452284d10d6e003c0a0816b047224ec8f78056828305046e487171b25043e36c88fd0fae1bec44a84d1061e0c9418d800f038209a406884e509be22d4085816702ca076c11c83f7021e3eac41983c2916b1bec4cc91e31316261445a86d708f24e3247ec8950db207bc0e089e08faf2254368826903821f5c45e48d5838222f23ebc6d1112a1a9438486d90fae198c4098585116122f645e8a4109ba267a45ec4e509b2266a45ac7df00ad22ae3b28534912b1b5c43fc00f116920560b280a101460f0a3ebc1c108a90f563f69021063202cc19c87d7029e04f40ab83f107a60f541e6881510a622546638d4710fe527c3df9058912b0c6405983cd28e121fe6aa8d4d191e2da48998d4e90a72a5c54183991541205654c8a8507322a8a3f6c37f0faf0c6405983cd0e5e226a393c7271bd20bec620472785e20bcc61247239d423d241798c688d771a541e086ba8df3063c01246578ce21c9a1b0c35d078e0d8230fc6f9117917963d281b12b3d162e6bc8be70236313a288c6450db50eee11689b684830eec4d641ff83f621d2084cadf1f42)))) (q (q (ReplayFast.packedGroup 6 0x3f32333c31f0cca13fc281823f154919962d685570b3e153425184a508d611a44ae83228cc7049c74840b3816648dc33140b3952e2a9499983f110a62a0c1e683a501662ad43de8ab28cc71cbc0598ab28cc333dc1778ce68c1734640ba8aac8c071e2499883c28bff257c53f45ed9e720bcc632443181663692089c431022613222ebc5d71c2609ec730406f8ab6155c28e806e8baf0a141488dd90e1a376a2e9c8f1197916de35e8be48b2f191402582608b2b097412f800d0b2d152e2a58df68b2700f402281e28b1702fc354454f8e761cd4198454ba92a48dc7414545801e0ef229ec34f1f6d0ea60078884834f069c1d445258502149229cc607105d137e0078934897f517419344b988ca26ba033c24900cd118612584b885573064195424d849a1d3c31141cf8556073a1f5c55f0ef10ea61d485950b2615121d4c5d70ee2226451743319b7e0cc21bdd19713450ca602480cc85e32b8c57482ed16210b2e07889c700450ae60c3894680df01bc01242559f3a271a092cac516220bdc574408395c62c441788ac480ff01fc5e9812501062d4203fc25500fd06fe5e48ba705ee2e0a0d4c0b1139902e635180b905b1019e05d8067004905b63f783ea827725444b0804106f604ec0b6896f16c505b64a889671ad20dec239853d237e508c09d816d0c2e0ae41db89d5037e264c0d483c7075234aa0dfc9670d2a1c2c09d837b04e635a44a8896f1a5e171c69a416d84e6344c68784610e161a542e38d10827711cc29e94230c2e46fc1bd82b912ce09cc6b489d512a20e5429c81b90a9605b44c981bf06523c7c09390a702763c9a0b6c96712c2010415c83b70d2a0b2c38589511ad20dec239853d237e0e5429c854b04e6275426f82eb097e0d241a3896f02d9152e1398ecb1d8e118438586950b8e3b2229cc5390a7b35a44a88dc48a7311cc1bd8961008246fc4b78bb489bf31742e38c5a897f3a542e38e9282db3c9c5da8f1f1d963ca40b68cac88e70dec15c83b712c201044ea896712a2091c3de8473129606a435984be88e71efc3dc87bd06f60ae44ea895112960edc0d4847307a616e457c8395152111ce57b8395151d06fe0df8bf886f711cc35b82b913aa2544324894b06f511ce1e682b913aa254426f82f908e5137e1db895688e7318c1ca8bfc857314f44ea89610082259c4b78473053e0ae429c8d691e02137c779453d93aa2584020896712de11cc14f82b9175e14e629c837117b114e66b485391912049c73d8f931d223df229cc2f9190e320c17c8521999630d226fcccb1ca9136662382ed1911130e6098dc705f2364a239c9d512de11ca25fc8090f510a6e2a6829a810735e404144618f7a11846e294128973196c48c4465856e54da216c813115653bc472440182b20534200439b8476355a1bbc99f016226121b7c7071f6d0d7e4e68a1b13fa465c50e435d9e3a3d02156c26b0c15059ea75814303d103260ac814d0655019606482ad00ca0f040b38321a0aa35f4a7840658eae07041ae8065140e27043da8a490ed2294c78283f3244e0de2032c321055a270c03280c90066370c6e3871b26ee364a190c35d01921d5c0c2832103ea33721aec9cb055a278c0e089e1135a019406487570066003c6e18dc721721c6c38689df1b2637243b287690ed60e141a281c30dfa16dc64a4321923e061488493b31415070e0e089ad13c2279c0e189e4855b0e1c01980650e7e0c8432482ad0192003c5a487650313065c0c44321855a0e1c3858065019209cc01987470e7e0c8400a800d05b60d7416483551b8e35fc6c98c9524122dea1aec98721a50cb637f812f07d90c860328033055a003c19081970eca1dac44f4321a0aa032444d42ad81920f0415681ab218a05d419282ad078203240d590c5031e05cca8695151f96006c2c486e1070e1c2c0328033063e19241508321022e0cb4a1187610e961d745588a7315362a7c7da8a80865b003c3df85230e561cfa190c033001e0c8446c86ed0e7d0c862ee8307035614742c4803328461d2c2b486fb0e8213041ae42ad878203241c3806506420c7c166809905590c86064803314ee095c426800f0b120f043708025208228c40cd431b96922b72156c5890dc2003c073802482cf01940648033055a0c4c3248257063616243708679064225e40b343218b12003c1f787ef25c21bcc298872a86370c6c1908cdc8637003c0cb85ed0ed214c418782690a7225e455c879a855b03241924065a6ee1e1434287830d1e032400780650e9e0f3c156831b065a502c55c88e4865b1f0c0c4431b8066003c0cb91af245a0f340ba853108fa0092156cd7d0f0a1f8c8624065855a1e14064806503c64f44a3a4065801e1a1434786ff055a1a5434c87850f06032486080650a620c6c192c4b91b4d0c6e12b93d1033605c4a864065806607040328da70c060c7c9fc40658dc200cc0079515013e06ac47b885b00ca012c51242ad855a1a5434287830d1e0324019800f0636065c3b2853110aa1bfc097847d0bda0c941348d931572371c3569490864b177c35687da86371e14064836f05460c6c190d2531b4d0c6e66787e519a106260c48cdc855b1a3c1f7854684d709ac38b871d1f3109ae7c580df8e223e32064c3ef038208ec1c28239013e0f044048033001e0b6c06f87650ed6188c1568191031e) (ReplayFast.packedGroup 6 0x3160d48a16805f0e0c20880b906fa0e0401786dd0e5a0ce419f83450e661bec39880c504a2061410a811f05ce2534a9b9021124d085671984f92a6e2f4a0c2ccc319323294179902117d103160e08a1713fa0854509402f830a00bc3ab9160805f0df41c08383082200bc11e859b0b3e09440e0838306fa08ec1cd80c50f7a0f522cfca150172167c0e086b70d9a285c49d8a1a8b3f070450b85bb0e7a1a4c50888df114a422c37289cc8b3708f40178383082202e40e0837d0702134411d8d5904a2285c50a92131399165e71c8ddd050e2e3211ec23d06f9153650e89fd230e286a28cca1d1042286a252d48f09c24fea11ed5c507e100be11e802e88633cb41ce8d3a85ff3a6c67e839d1d8508f61be8381070608f44b9953703820f0c11d88ea847b259c4b4828a805f0df41c0902112a654dc4a6896903820e0c0178333047a08ec17f423d847a368c6d08d6119962dc2208d16b03090f56ab38bff1aa635546a783370666323c6018d4085cf35640e0823a8307003c468828a818b07041f8823b0f422a6436682e707aa354a01cc2510e7a060c7398a5f050e2aea016c039005a1c9c17980c51b9910161c0837d030a174432e418587e20df20c1c1c107e2166c11d40b98306269201ccdd91c6a0a1c5c4402d984a3054143802c805f30743918c43080a00bc01c94bb18ca0bcc74e402f880a10446218c1d005e10fc21880b905e655dc7228879053a1ff44b98cf5067a327c08d8053106e061403e40b9985e30ec14e896712e631bc5fa8629067a21c419f8be3095a02e46364431880a332c208cc43183a10441798e9f0a323a72208cc43183a319c61d85190bd910166218c1d18d63ce4a5d851900723d0c21f862b080a3d34917829d1cc24ba446344059e7214647a1862b0eae10144b985950341101621f8273053a545c7304403858210421bcd3d129050bc676e8ba71dc2332c727429b8d621a94011418383062614058829b1316268c3ef83f51b1e267214dc183130a07ae05891971315060e0e087cf06f22622059c68d133901be02882f100de0acc0a7948d030501be178804700de07ac0a980b30382507c11f40b385e2011c037941f05e2385c93080b300de145c0289001161229945018b0f087e27220f5c29b0a2e014480085ad0b3e128c03781eb05e2145c28e8157275a01bc1788315008e0a6c05981eb0a2e26fc7ea843085e3014428b9001053616b42cf84aa8537145c02890010b5a167c14d8739094a0a6c39b85590aae16b439c872d0c8a145c0289001048e146c2cf84030cda23fa14dc29b00de0bc457f429b880a02cc28b8051200215342cb829b03722a3421f8a34853701bc49f829b0166145c4df459785e224fc532454d927e0bc4532840505e22c3c037893f05360c5c059851700a240042d6859f056a385c2f889bf094a06e40af8a82880b0c5c03785590a9a165c4a893c481672c6c05982f1862e15642a6806f12d247643c840b3a81a16b42cf851700a2400425583151c2e01bc2ac854d016625443c840b3862a011c28b8051200202cc4b08aca816702cc03781c1204252ec3f6829b267902ce037851700a2400457f87b115ea19242018ada80df01bc18a82b1149d01be158851700a240042d6859f0956254c18b405185e20144158806e80a31014028804f0c960bc405987ad0a2e16b428d85570b3e15346b490190eda4f9415b86af27be11c453d849109fe16c42b7875f165629f45368b27024e1c6c4d045b18a3614745438aef073a0e44573455b80aa1492202c051009e515a178c2f120320142037c051129a013c28b864b048e16c428e85570a9a55d4202855b0602549c22d806f067e0cf44c7940304dd01be2d88667068a500c03746678aae156433542f181661eb402885170c96146c2ac82f08a3335a418942f18eda416a059c05105e235a41f780510a2e0bc46b4831f0b5a167c01984a908b6549c53d90190c96146c2ac854d0eda02cc3c842f18a2e0144325851b0a321a1c17886910ed90bc602885172572199c325851b12a20bc2348c5af13f51a1e28c86670ab215343c9466780a2013c32585af0aae15347298cd508e2151c248914e8a3301443488519009e4f9228cc0511ad2014434885af1292146415b90188ab7145c2d685570b3e1534aba83150951146602885ad0b3e4f7c53d90190167014452b85570a9a11c427f850309220ac41e080b285e3253434b8687056a0bc428c84610ccd0bc657182f1093e156a357c5570a9a140c9b746918a9a1abc35e94a100a2091c28d86c90d224062357c0510ab2153435786bd00a2124c2d789490d6615645888b0b0e3a46f452b46bd9ad20142359c0510d662ba428b85570a9a55d458846b380a21564359905b12991ace35b86b28d774ddc80c46b395d201442ac854d062a1abea9387908d5b0a8c4ac466b8cda263a332ca1506d6292a059c23f15662a7438d8aae80a3155c2a686650a0613fc028866b149e259431f846f014a08fc059466b80a216b42ab859f0a9a12ac4af8953008250a2333c29b16222ba45018b150e22270a2adca7905d62ba2028d3cd0b5a167c2ad84ab0db2145c28d94130cce199427f851715522ad40288a828ccf199428184ff047616b42cf855b095600cc2d78a208ab7091c28e85570ab6153402389110cce023c237933327ca)) (q (ReplayFast.packedGroup 6 0x9343b28de10fde0fc4032830d26ad07ce02283c125c21a3c007838302aa1bfc2c4878f0c2e2b3c29888b707e20c7c03281f3058905564ca858907821e3c86085230706003c88f87bf0f521ef43dc82e525164ccc02288b702e611cca8684a302aa4842251d2eb0a7111ce04f81d1229211ec5ab84a285cb16241e0878f0706003c3d483ef0f7a11cc17282aa8a5327145058a531076296a290c2b714c513e627c871d0eb513e67af871b1dbd11be2ae846e89b7461480044d987c24142260cf6f1c4e0bdc773400ba35e206c00544a5832215f4370447d8082257a23bd1d728fd119654d8ab115321fd4539402d84a200b2229c5570a362a521bec37d1cc609ec70a441ba62a28aa086c2db07ee53ec0fd950907da04342d1847c86ef27444e7888d13a50c16017874084ab39344f3802f035a07ec2f089e50f32162438581c113c216f41f88033122e246c007837707ee53ecad582db0222050407989dd09b624142f586dd114622944b18741110642ac9b583050f664fc44ef87570eb223b423b8fff1b72116c4ed406f80de0952188d1050b1e0c42208c9ad016227021eac4f3165a2b5c1e68ae48323064437c43bd84720c921d1c06908a2130421941a1834240621cad23511d5004e007801310b504060808d4484db06c40d687a481b700a413687f71002036ca2080b7193e328c1cb8c9c84db00a403d41a18d324002018c313063e00cc18393d104da068467980b7243a215c42c84ad0ff2201401883a316ba0e5468043a3806606841838cf30d420c7c13680b706264f441de83a3072e2d6c14a812725a50e8e4bf8395805252aa018c30719e60c7c13680b70066068418993d11fde00c41ea83bd07460e545db8f21052a049c0dc901900f60a8c02a8e5887ab0c7c1368031006606841838cf30d4202dc18993d107aa25fca558ed887ab02dc18993d1073a3b147878bb12032049c13992d2820304041df426d84da25f21b7c1e902b2431217cc00b001e0c6452381530a510bae0e080c484bb0d8c3bd825d09b231f409d8d69191a0f541b78c8304ca18fc1e68c8718c60e5c6388465053e14845a6425d86c60be41758f711d7e04ec7cd825d00960f34218425d85f23dc46b48f7d06c604ec7cd82eb1d7e099412e863f079a3e4c79683971e9e119414f8bd90cc639ea1b7c04b06dd0f564b9836f879a296207aca5314ae13944f280b114160dbc52280f526590dbe52989e50b7e0f5451d88df11463f940588a0b03e223d48e48a5b07e60dba1eaca5314ae13944f280b1141616fc9e9910514b50ef61de83a3072a3b321decd07072e33fa136c26d18c20e54637426d87460e7462c4163a36a058a0facebb17ae3e5473c956d1c7107662da8173208212aa0bdc1930f7a003c1f7895104da07d40ec81d307aa0ef43c283c102f6208a202c02f18a105ee1f7928b02f621940b8823c82f705ec4e643d58ed2064a0fac1f5032509b60c981d503e905c600a851d02e24daa0fbcd931b8e370c6b6855b16f5064e3c2877f0f0e0fc4842819303ee4ddc1e181d50392074c876835f2782219455b917283ef0fc40c9803304da28920c9c1c10c924da4025806507820fdc0fb819284db42141f887850efe1e1c999831f07aa0f040ea81c903a643b41af826d14c245ca1eac1c120960f0c0b8959f00c90d5e1ab880f02e60fb21cdc02f0be10e0e2c483c10e490e064fd86d904550df638685d681670dac059437b848e092c01142e785424c1a0f7c5670aa61aa452381e883d721cc52184e31465069e84280b385ce262c059899f130a16fc0d3899d134a02e448081eb220a0f944d186dd170207ba0d3c0b3133e15ac2dd89a522fe0b9c4c540b3934a2614173898b06f602cc4c282e7131626946fc899b034e26648bb89131341069e6fc899b05ce262c4d2856d084a069a173c2e70f9e17144c242e7a10a2692143c453118108f61288596823f332c6b6402fa3420e0c143802f06fa08f408f86cb295e0cd419b84b2847b0e041be802f023e19242ca8973047904ae0958a5a850f468401783832aad093e305841a847b3c6c7ba839d1a4d08767b88f651eba33045b78bcc842b3dac7ae8e6f19962f320d4d255066a3a920c2c2871a81047e017837d0702097c08f9075215a0e048d08a1d142e273406285bf220a27f208fc381023e0df412f818509a20e041e19075035253041c183770b8a278426d840b13b906a683a8381005e0e0c1be81a92342077e06989e08353178c11d8d4b04a20d7a0c2c02f2175047e08f802f1e7d047e1c0837d076e003c30a861f04be047c01783832342061407b8615076e3f542d285930b8a08ea0c2c38106fa0edc01791a1001e185430f825f023e0e0c2d285c51599047e1c0811f04961aac39b81e10309047e39b81e1023e0e0436181858c2a2344970411f805e0e0c1be8a6b048e4a7a017c37d0702003c01783b707e2185446c86c10dde4e2a01cc0c5047500be0e0837d070200bc20280c504a238641c081c1005e03141be83f7070612cc19b8115068a0cf420285e1082202e408f8de7047e077c01c8185094a1a4c12883f10f4211c4236855712da1f04016403984a21ce439d8039005906161c0802f06fa047c1c181c1047e077c1fb84b3043a379c0628251022a044419e84050bc22b2412787850f0237ea08fd0ed0785) (q (ReplayFast.packedGroup 6 0xc1c1898099203240840198589002e046409793d128b20e342ea800d287e0e4430886170ee61e3c0aa870b0d2600c42f081ad0c060e8c0c1d0170e8505561348145035a04ea0a2c1c104764ca40598d92825f005c08c800300160f1491383f10626026480c858903820a2ca9485670eee48d400a800d0a7609c41318607025e04ec11d8d930426199209dc3f12402258c08a8708825f026480c800b002e046400183c5244e0fc4183902100661c2c01885c504a900c60e0823b2075005e001800b078a489c1f880992032408401980b92736000c00583c5244e02e41f8809920320c4c1838269002e4f4431f9459001a50fc1c886110c2e1a6c27b932e802f000c00583c5244e02e4a7e83f100660264810901906260c1c06885890f1a0a2ca948117025e1ddc91a80150a7609c400b81db0276036c6e340178066043c59e81448017000c1f883070626026480c90210066002c01895410f1a0a2c0e981d50eee1dd41348017017205849d780d1022e04bc087813b99121c6c643412f9d7e1c6c75d41179efa1c6c7bd410f81b639ec5ec8e911f2503467838c571de6036c7474017802e2ce2018c00b00060fc41838313013240648108589038214ec068811905fe296450480310cca0dac01c821281a3000c1f8830701324064810803305fe2964068843101b634c41ce8f2281b700d405b945a81a302dc0198f9b1f0234fcabd949880630fc40198a5714961d7c7cd88e11f01002e00183f1060e0c4c04c9019204200cc2c4800f0e16456c005863f2a821bfc01882ff14b228244a080b70c461a7416b84ad10c20dcc08c80d08017003c2c488b90e16000c1f883070626026480c902100661e343a3881b0a1213bc05c80d10096074c0ea800b1bc2066c59c811707ee498a068c1c105fe296450481270036379c5dc8bdd073a2d9a00dcdb711c2371a00bd3af03ed000e04c80030f420fbc2e889228007458400b809907de043c068825115ae036c1e283c7010a07240ea801b0006194c1e58dde800709445c68def15ae0e6c19d8341068608f464c8e3f0f02000c719815708a2439430040db87de03441289161013207049138e2d04d20d9c700839b29fa18cc06d810193ce0fd44e540db87de03441288e2d244e036c08087df2649040606d809907de03441289161244e09a41b38e01073653f47168ad715aa2b440878017076e16245028a0d0ad606343b88ced039207546f0801b11a608f46ee878107620ed42b483a70846225c43540db87de0344128801722e2074c6ac40d1802e02640e08a1701a2489c06d89cd13fa1f7c9948d8f1429036e04c82ea81a30f14419401b81321624302860f2482060a00bc0990b12511c3c690870ee6005caa082a6802f079c0f493d119c60f341c883ef0802006c0f7839b002e040204cc58907820264068878d210e07a415d87d881a302641c183c10b12003c0e080db01a204bc04f80a5027600cc03285e102aa07ec0d2947507a21d3c1e683c52b360aac948959709a63d1a0d2c00f27a20de4324877311ca1bca0aac3c10132036c068812f013e0fbc09dc3f109721ef43dc86d5210209a405c83690caa0f545788f0d0d5104be0688099078236e40d681ab00ca415409d947481a302640e0812f01a236e40d695d081a3026409783830b12070404f8403260608ec2ac9377001e0342097c3c1299a19e206dc0990a46159c49487730abe156434a884d07060f0400781c10476036c09780330e7e05540fd81a511a21924163835529f5069600788e5159d055600788be825f0e0c29185590abe02642b389290382213411d80db051a0fc206dc00f070e03461f881fb0a721ea204cc0db01a202641f8937681b702641e094470f1a1dcc15a82a681a302641e085890ed21efc3de87b905f2076404c87bf07821da42c487b905f21ef41c1800f0f5211ec25590c1009a2654a2b8f8481330e0c1e0800f02aa15642af80d1013204bc3be87690f520b3402580da825f03440aa877307060f0400781a4813303440aa877307060f040078099025e06963c6868f119104be2af8559001e1da43d480db833605cc29c40d182aa1dcc61180d103a2036c1f890ed00c9036e1e0878d057630fa068c1550ee6308c3ba817f07060f042c4800f03823e7c0d2893d0f1a0fc413480d10d1e04bc1d48c3f00960a8c18f81c70476087c06d814906ae09aa06dc1c107823e7c11d81190f1a1a3c3b98383025e09cc0db82ad0446318c65780db17710ab66598c711782036e02980da84470e5c1d58e7c843f459c76783971e15071e00781fb07760cb40e2c0b9043e0e320d2c3c102aa1dcc2b38383001e1df4166804b28462544324818f00ca1bfc0d2415587060f042c48523132a1e3c97090c10d1e05542a380d1038e088c15681c507e201942f090d1077615a405c838d0746129a156c22302aa0f042c4878f136e07ca111c1c70782148c0aa80d10b121e3c00781d1013202341bc87ef05560f1c8e281f387e201920e3c3c1001e055429180d10b121e3c02281f303a202340e383790fde0ab405f80bb0446301403242ad83e607442c483c10f1e071c0aa92e10642003c022808d0fde0de404f868f07061bfc29180d10a8e265452380650bc2434411188812b2e09a480b82ac83e701141e092e10d1e003c1c181550dfe16243c781f30c46) (ReplayFast.packedGroup 6 0x36ea018c3f10066000c0059055002a0264018802f0c4100c638583f10066000c04c800b078a489c009835f20aa00349a983cd07a250341e7803106322af405940318382004c11d83f1000602640059055001a4d4c23280030016004c0e0823b06421dfc82a81ab281a162404c8d7d03ca06741f88033079a113c01840138006002c1e780990b1217840d6801300da01a46be9055281a0f441e683c50b5648a400a828326d60fc401980630f0a076c01c802f01670cacacb8746807307040598275007102ce13483f10066070418c80c5108e0d14664818103e9018e034800300160f140d6858901321784a069055002a4dac6be800d245216ac0368013038237f435a8135033a486c059940b159e191c234850100c604ea059c1ad00061784005940d20aa162435a80150e9e003c3634063838248a406283f1006609a403183450b4a0df47a5406980d201b60058003045a06d2034c0990006002c00980598f7a41541f783cd073626a41554013aafe4d4a005c00300b2192404c825f00660c1c0a194eb245e4064810801300161e142c483ef00d201b405981ad245207140f240b3838208ec0188dc71b861c6c6c9406da44e0fb405c81fb0baa051401840698b461d34aa14063a452171202cc00b00da076c0e9806900b2004c00187850132070411d803303822894a7d833d018a165c5c98063073209ec69b406d9136000c0bd800a80d30164001800b07de064c44d800b0382004c11d81d300b20c64001875701320fbc914806904d2171444a8721016656ac223851880d3002c0e08013047648a402c83ef25d6076c0e6830d063200cc00187850efe02642c4800f0e7e01a42b4806d119e285c2e2810d06ed01a60fd814106a6233c17540598026000c00587850132003c1f887bd0ece1d8c03481d3080a0162034c00307e21ef404c801307362fcc00183f10f7a0264009839b1b1a291c44d40598736532444a4057a28a201a009c00300161e143bf80990b12003c009805701fa421403483f1001e03f401993ab06be289407480e300b202dc534816f1581016604387ef00b102de4678a6100da524c2b481ab04dd01a6842811900061e1404c90212032192412f922f02860c1c1af80d10d3e02dc03480f9173a3a247488e8681a34d4c00482710c22550c2e69422816f00cc08c80030f0a1a7c06880b705a212b44308373021e045a07cc28104fe2e8a034cb8f1c920a64721406397260e64677829316b1015e00980030326002a009c00300161e1400787bd0ece1d8c20280030f7a1da4005878501321624009826907de259c0bd81c1001e03f402b9385078e018c1288a1713fa27343ef8a1480c738e471e8ddf0e1a0d0c71f405783820404319932904a233b40c6805680271514001400ba10a002c00180990b12003c726801312ce0fc43b487bf0f7a1d9c3b184f328ea018c03486550c020f4c19a833303da0d7435a862f257e09dc99440698b12003c94581ab02e6005e35a89088027002c7268069000602642c4800f00660fbc9d582db06be005c0a180c90126289400987ef035605f4279817105c5005e001809900160fbc16d93ab006604642c4800f002e408480c864902ce03e4a7585470ac215942b38133292e04bc13480d102aa1f9c812846b09ee05243848a2b159e0f244854155a75600cc135814906c104be04c9019204239341f7835f05b600cc38583b91a49005e04c800b1c9a0fbc00b4069800602642c4800f001200540d7808726a620f40f48de12082447c1f8801786be4eac71b400b800602640e08589001637f4a7581d7136e005ca7d833d04ee0312031cad315f60e4c5824017838238dc01c400b800602640a181c128ea074487681d68007005c001800b102a30fa00bc00300160212001c00b000602642c483cd078a489c00b828b2a521ddc91a801504e2018c09794fd07e200cc3eb932900d203243ca412fa46a07040ce8395007201a6034822480c7026400b828b0eee1624a94801504e21e3491a83c50016018c0e08225025e41e46f380c500d3165c8db83a505262d9a031c099002e0a2c3bb85892a52005413892351aba000c1e2922700160704a7e80a1072a11c411287d709a2057c5be854d0c65005e00183c5244e50341f8803301321624007815504d2005c61186090c22185c3b9869b0f1e074c0e491a724e224cc55c8450802f0f14913815504d20704a06800b0b121f643c080170d06018c09785e1035a11448d388bd0af1018e0058003078a1f5c913940d07e20264a7e80a126524eac3ec80990b1205dc13a827129264c2c9a440178016000c1e281550fae0f343ec9227281a0fc401980990b1201a4a7e932927561f84031832b260e005a031c78127561f8413a869b275e524c30385dd00c501a600583c50fb21e04a0680990b1204bc2f081ad2402180c9208069022a10ca0aac02f0d26000c1e29227079a0f441e7800b07e200cc2c4832b02aa012424994a709164384076849d29b602e497584c703aa2aac54f812d14b905561e686930b120f14a0681551ffe4364611859d0ee61f4c2a081c90ad20d6c80b835882ab000c1f883cd001600cc1958693281a0f141e883cf0b12003c25a80e701da03bc3ec8781025e17840d692011102565c0c1412f838208ec3ca401782720d62005c00300160f14913940d07e2))))) (q (q (q (ReplayFast.packedGroup 6 0x7660018ee921aa31f20ebc0031ebd075651b80b113b5073600185b6838f11e491e41c5800623ba000c003038a12f4a57929f1bee1b340a986f70001071600181c50f4217443e3914f097a4a7c4d483ff2aad071601084bc8387000c6d541c180060c9c24c8022836b000c10341a980062c7a000c0030002053c94f41a580064a7a033d2630492019c113419d939a0f9450e419980063dca0cac0031d65064e0019556831b000c6cf418b80062a92008c0030da2381c6fb8b1f025e00441ef84d8802348e4008946e8313000c1398e772412215c5e687eb05420aec3d7418380062f320c0c0031dd105f600195d31dd105ee1fd887482ef000c023834f004505c60dc8006810320a4130407b87c2565a003d305109e1fec3518055010201ec26b84e3000d05be024895482d312c41224167886a43020b1c43d28be514a0aac27f00aa21220a2c04105ce0a8430282608287000c7b841418006179a09dc0032b4904e6001929a826b000c7034133800618c2008c00312a2381c00887b712a204cc5238003017e02f4563892f20a104ce00887bb0f6e04cc4a88003021a092c07281350a3a05cc49541358006412ca3c87d5000100460018951002237da099c133000625446fb41338d9a004632086ab0062126424684a10006092c05f8045148e04cc4798005049a00440cd81fd163e217a008c74b0a3625442968003163e000c05f8a47049601140bf83db002214140818831219605a2099c24b0c221bd40c5412f80062c6a08bc0031615043e0018f64821b000c6fb40fd80064af207cc0031ed503de0018dac81b7000ca4a40b7800636ca034c003016e01b401780230e8e02fc523806881af000c017891c81a3294c4d184e1147501a6a04806880db000c03640b7800603dc01780b68193000ca5740b98006247205bc003004602fc0928b13148e121c6868497240902ce34a800312b23dc471482f7005e3ba2034c02f00d10266001934a80d3000c34a8959004602fc04c8d0d00d21a2435481bf019a012433f8005024a130458987c50d260f7cacb8743069e02dc05c4069800601a434a895901323434001869512b2008c589812507ae0f7c8d0867f0d1202fc002837b0f021e2428480eb15da1d0c1a7846103fe0e3c012883102d202cc11c40b98006260c3af80b904a237d41b285c3130102e626289b4816f000c059c1b70439026600180450d2a2564011867f0d1200140348781105614243a18461096a1d52034c0690d2a2564007867f0d12131c04c857b20ee1f4c46886ff147e00bc001829b03150266001869500d2256468c80450006182c68c824f1b060662036c02f066101a634a897100cb000c07b401b8006496a009c0030001002e00980038016006c1fe800280174214005406382be11fa02cc6270d420a5c328947f11422222025cd7f1ab20ba46c94039829e0e6a019c2b7082500b611c8109047d006e91380038016000c0e0802d047e49a4005801b00060704016823f0072464c02581b120aa07ec1f8822100660b6c1f640338016006c8c983f1005a012c0d8800f0366244400181c1047e00cc115841f01f5012e00181c12b3d00e60fd8e11001e17341f5857b0a2e178400194090f1e1e9429a84cd04da0f0c1ba86850f56058a016c01b0af6002c27e800b005a02c44f3800f0036464c4f287990b7a17844f185cd085a00e44ed87571f8100e6005801b0382000c2bd85e521bd00b60e081de8037002c2e28003038210444ef917d13c1002e00181c10472062401c800b139a0704001823900c60fc400d8d5900d233741d281c2803700cc6e3901920420c1c1898db7182635fc6c9801b06d6036a005c00b005a45c41f880652811002e0e080030472002c8b881f30f29002e0e0800304723564139857b0a3e002a01cc57b0a3e0704001823900b200e4139802d1ab2002e0058db7223e0fc4380402d8382000c11c8dd1009605d46ce802d12c20192016d0291b9600341cb8da7005a0a7c15b81f68073016400180692a8253ac01c40698382000c11c806300d235f40c983bc80d30704001823907860eca031c57b00061da42e7911f250240640ca40598382000c11c9251000645c406b40578bc64214069402d80964f92010c02d0b020164aa980570d56478485791a1001e070401087670f521214031838304be17c47034063846a0704031894b11b9018e0e0852703f60b0ca0681a880431e8401040598932478202bd0af23c2015c0af839b0382080c00785cb0f421f243f883f7046a0e0c36240578382152a01cc3c30f1900c63208014805b07042e5933e802b1aac36d401384ba3ba2006c2b52a3d002e299852f25020652001c0130016000c04c85891afa4154a0683cd078a005400681ab244e4d4c01887690f7a01641f7803906de1e14ae68c21108a4dac9948251005a056449240398382309c1df8101031a15ba018c0030132002c82a800d26a60f1491381ab002a0f34a068d7d0026162401883f106be00cc01c878500ae07949d583f10066261c03182690656067c09c841a80c70e243a3405787e200cc064886526d64eac4674039a0aa06ac6be8589064203240f440318006002c00981c100621e1411d83208063000c00583c5244e41540d5800d281a35f400980990b12070411d832103ca1dfc0ce91a7006209a455c88d500ae) (ReplayFast.packedGroup 6 0x8440cb412580d20e2c24f8083092635a40118125000901a60418069048e192c37f86f500d225343408493093e0c12092c6f515b901a6041849f092601a4323802f00d21d341bd8023000a2d2433f87408107127c24584930092127492382b90aae147428b82e3024a020c161824b017e01a41cd80250bde024493e42c385720b0c171c51700a24002161c49f024a054c0c542b9893e122c24e85b91ad200bc1f5429193ce02c452a428981420672099c133046311b40ce422f8b4216cc1dc40a5814a0672105d185033908069dc917a83e74ddc05741d58a7a100a0cec19d210a178c06989da833b251409d819d03e628f44dd81d5140228dc2b993d883e7420c51d89db03aa28048429197147906760ce8fe503aa276c50088f5210a28f20cec8a3104e28e451b81d513b628042df8fa310fa07c42f58a351332115428b85cd16ca067451d914322e106764ed9197147a1e9c21b40c5a6ee0cc2057d085143a273405780c513fa07c450b9329232e4b7c8638a1b0ae2285488f8415142102be05781f30f9e08044e640af939a08c44c6819d036e07cc1178a110b2202bc2ba820b142610943468a6f05722852105c231045e082c0ce81b7015e26342c884ed17a5082e508898d09c6082a117c4ff23c106760ce820ba34228620cec9b1033a478450d91d103e62734117820a833b26c40f984ed14261b8c2e487cf2aa206744fe42319da607cc4e68a1b0b92141c2fc82310417465c4fe41f3a10a28720f7c7350a3d079e1568255087a0f220bec25505c60a0413b4145807a0104198413f85ae080c105828505220b1c0a282c2827700bc09d81e7027e468427b846b032605f4062418983120c620bec181071e0a24097817d0352077c2a081f283cf1a5409fc13b005e004409f4189874a07ba09fc0f9071e18b401781810e16008c39f8349069e07cc33981ec827700bc007870b03ce149c8d084230e7e1d1c377852f01e2106c12c88d10a4606040a181950276062409f81ec8837079c017852708461cfc385852f08361e34078804704c61d1c80c862508c509c62a4827088c703c409781a90302050c0ca80f9079a1a8423b81f308c60d540c181ed0532048433d44778ca20a0423b452f9fb60d241a7818101f207d40f98fb503d9108e29381e7005e1a5416d84228a5b01dc0c1452783ce1b4225cce79087e39c20f3c4b91ad2079c4a982730d2a1c2c1e681830b8e03e20f3c02f03ce002c397868b149d02ce0598330824f060409381f48a3f0f340c1843d021d14660fa8659024e060a282c153016d06be0d7902689fb04d44b084f98082004a27bc01103d113ce303949c89df224441241e9830207a41c741998332050a23fcae108fd066607c870d033113662dc87b71445134e95589d68007000c27c44cd80065532204c00308110856001821486f7000c1bd44c780061982092c00302490816001820488bf000c22f42f180060bc21c0c0030701131600188cc828f000c0a3420980060822260c0030a9d020e0018082897f000c4d544b58006241a056c00301590c260018308837f000c0df44ad800623ea251c00311950b2e00182ca82db000c0b6448180061762239c003124111ae00189f488cb000c30e446180061202228c0030be9113e00186e68077000c01d444780061c52217c003085d10ce001859884fb000c13e42af80060aba16ac00305a90b7e00182de8417000c10540dd80060372218c0030fe510b60018e828847000c50f441b8006283a209c00313f1101600184be81e3000c0784403800653a2200c003115d0ffe0018f6c87f7000c8d443f5800651ba198c00306610fc600193ba87df000c2e943ed800616a21f5c00316250fa60018e5687cf000c95443e5800648e2193c003064d0f8e0018c3087b7000c6e943d7800639aa1eac00318e50f4e0018cb687a3000c79943cf80063d4a1e6c0031eb90f2e0018ea88793000c76e43c7800636a21e2c0031ccd0efe0018f56877b000c3e543bb80061f121dcc0030f910ede0018cb8876b000c7ad43b380063d8a1d8c0031dc90eae0018bca874f000c7b443a3800631ea1ccc003197d0e5e0018f3a8727000c73643918006339a1c7c0031c510e260018e2486fb000c6f243798006307a1bbc0031c390dce0018e1a865f000c197436f80062e0a1b0c0031c19008e001802286bf000c5fb435d80062a221adc00315150d5e0018cf68687000c690432d8006334a195c0031b2d0c860018d02863f000c58643198006349a189c00316bd0c360018d22860f000c53242ff80062bfa17cc00316010bae0018aa685d3000c53342e780060fa2172c00307cd0b8e0018bc685af000c77042d180063cda166c0031b610b1e0018e4e8587000c6fa42ad80063b7a155c0031cd10a9e0018c748547000c5a2429f8006302214dc0031c3d0a360018c9a8517000c6b142838006396a13bc003172909be0018d8484db000c5b9426b80063cd212ec003189909560018ba684a3000c65d424f8006325a126c003196909160018be4847b000c1f1422b80063aaa113c0031ae9088e0018e468443000c756421f80063a7210ec0031741084e0018b52840f000c658420380063b420ffc003177507de0018ca683eb000c63e41f3800639ba0f7c0031ee907b60018cc083d30bdc0a141e78006152a0efc0031e7d)) (q (ReplayFast.packedGroup 6 0x9441108345040a3dfa0f7c007000a0e6c158843f07a60f441a083ad079d07b60f6839b04e607bc1e2828d07ae18ac1a29399072621dc3278d4283df0e6c13981a7019e07bc031825104420d141d382058d462de498241ef834e033c4638ccb109605dc1e9900507960d141da86a305b1047e1e3811f01ed07b608c814b07a60944748828c82df060c0048007000a046c0d381ed0266057c0b7828b023655bc07b416f800a069c003816f026507b64b4800483cf13442818657033905de0d3811b066e0f4a0b7c15f07d502060b7800480c7069c08d833704a10026002829d06660e6c0048063000a0a7400381330c7e020200dc43d24ce05a2004c005053a19141308009000e006c002829d005e0e6c0af80af0422140c0ce86712b4203da00dd30f0265001e0c1800703ce07d2003c177034e046c0038005066e07b2003c00703ce006a0f4c123025209120f3c1e7000a05dc2498049000e3f540d384bf0946048c4aa83ee83cf00140178013233e134c8004177800a00bc0038005042205dc024815702a6004c18c81e70c7a122c49841e782860ffc19c84a30e3212b20dfc339005106e6009919f1daa40020bbc005004e08440038143000a1194014870f12ee04b60af882280530e8c17d8388804f0dfc4a64007825a05dc01380070052127c321800510d21b6c2488415083e06fc1bf81b8837f001418483ab04c20ad42278210837306744a684f307ce11040a34177800e00a420a819d093e069c2488643083e009c842826909c609941f3412d804e35a400040278c8600a42488176800f00a424f8643025a40042108027009a124424d8489000e05de00a91e1002505be1bf80ae800f067400283e700020c242208a75132221a40a38bd109e61024ad0820504e605bc0b880070372131c1af417184460bbc1f14007800e0e7c1ab416f87220df40b883da825b1244014849b00a904861bf800480ab51ec0094029805e00160148005093e048400985812aa60152090c055000a07bc44e819c80ab001401481a700aa02b405d89c70022004c02a812103ce1072090c1a706d2084202ac005093200a2002c005024200a40f4812d0d5a0e940ce80550a0213fc009412180aa124c0144005805207a409686ad00aa00140d38493024104b60148055092600140d381e904ce00a409082f080ab00140d38143005202b405d8055138e255416581bf009205dc09683c9076240541a3887104ea303c16340df8b4e17fa02ac0df086a00a400281a7015a02ec0a182ad17a611cc1b282ed148e08ac186834f07660d1c1558055277a213c42887fb114221b43ee826b13e6075a06fc029000a069c05680bb033a037c4e3847281bf001406f81a7005202b405d812d138e06fa06fc1a7015a00a40b781e6800b050c014821d04aa097c151821101be000c32d80eb054e18f4a53849d0106099c011834d000a206421742a7843a097c28f819c8547087412a8b6d0025097e12a919f0025095610e802900d2147c27b819d0266492c4ac421d8a120522092c71b030100a6014800a81ab172c0094029885a0354014821d026605941a38d690249087610e814901a9087601480d5043a05941a787448053060c31c80d5005206742818165068e1a6412f8275015d055628680128053035401481650e6a05262838012805306040aa80d5086a05240b58107069e042c1a3811904aa01a401442558d5609520aac1490d56055412ad1a123c2269a0aac4350292079c06a816b020e0d3c0858347023207bc014c23908aa06dc15583b3054e00a40aa414981aa18e4355803b0e6a05244d385d10f42141c242821109fa09bc1b380af10aa1a144a083df05d6217a06ac1a7024e0abc12a82a306e20da406a814313c6087624887350805048608c8133024212640a181bf05da0872168c5010339048608c81330836004c09080bb0932467c0a1819d05ee271c16841218836004c09083d304a210fc20ed19f0339106e09984038a0212040ce43f5892608521f5ccdb04d90e9612a83a505ad0876397821c8653094421f83d282c3058459c81a6809711fc02540df81be1c7438783b081bf037c15642d1837e118421f837684fb09f41eb429791760ca201cc03906290a1614b8285058d080e168820305020a0a109c213051a09e412743a5887e0f221c5c3d104d610ec16841ef83de120213bc4b904ed0dd6287819c86530dd449c43199fd2136a048c09103390c1618b84a6859310a40ce42c582760842161c57f03390ae6a3d819c845b0d3c1a28326842342141344185805e4de2092c8cf059202ba06bcbb305260612059c18f0b9a06444888ffc80d300bc034849f1ad204d2034c02f00d235a41984069805e01a48d08d69016607ec09240b380d20ae406b80af005e35a4108822d004602f41a481fd0faa02cc467422d805e124c3a140d780d20ae40178d690046468406b82c3060a08b40a691a106920f7c1628ac307e90c16017849315b90b0e0fd823881af35a406b42b980d202f41944211848e092c108824704960322108c49f0349049611c80b880d301a46b4802f002101a6034802f00150216299876c810716147d240698926127c0418069129a0214017802318660012042c94d093e191c31e802f096d01a60348083093e124c1c581250c96191c31e841d00461d041f08349010a) (q (ReplayFast.packedGroup 6 0x72c3f787d3002d022e34c819c8103027c0d3407f89fe0672028c3390d71000e0018142805701fc010c165034d0066078801902c1007e04b800508fa007c00280210b16001423e8000804f155c0289291099207ac08b401f803e04d2010c0210176009a004c46d033a00ac04080091755020621d8441175100ae236802b033901f621d843f17a501ae1ea837705ea0f22013c01f026a0014013802102b64782013c027004208e48a98108804f009c322806b000901be10b80d080573bd45d6843d1de1009e013822f003e0cc42e88d690955009e05d8021804e007c07580210776258405c4021804e001436687a1246e008428e81fd05d64142010c0e502a206ec46288db0faa00ac0458061078602bc00f8d7300421152013c01f004e130a035c09f14c5009e013847d0009009e104801f805e01ac0008081004e02d418f8005029e01f405a80810ba201bc6b4801e810301f4035808080fb01f406ac93f0009034610c821b0dd101f60358027034a1264087406b81a203d41cd80970d560cdc19a83330672092c03e80270042035428986d311a2114c83e824b0d561b4c46884910b0a1b143d4879f0f9a416c1ef82bd08de01aa06ac4b301a9034606880f5800a009c07a8159038503d60ae800481b302fc496800481ab08ec0e140d187360b040024081804e117c05a832e80fb11e403e808106720cdc267855709e213b43d08fc303f6064a040c07d016a000203ec4790ba20354000807d06fe253423a407d88f2035403e8000804f1344040819d004e069c27084e309ae03448d08a4312861c1c8fa8fdf11d1035619c833709950346040819d004e069c27184e1005e2942013c027012f17443d083b8804f1b4c0dd802f010213442e880270f3e025c0a9813d0bf2071c22a4097804e025c26886cf005e16cc040845501a224fc0dc40d180020ce47d8409781a21bda013c027000a00bc04084d1029e056404b90af08a9025e2ee84ef21b9009e2da802f01021344013800106723ec48f08454804f48dc2da84d1004e557a040c0d506fe025c040842b020a1a0c3bb894d0002028619c9320812f50c406a85d10f3a1f343b183bd000a025c0ac80a1224624fc3ca408189a203540dd85d10d8a020420b40d589a200bc9a88ad923c222f413440d182b20012067c95d000902ee0a68004816b00140ae82b3073502060a7800480fb0e6c03dc2b30009019603e81a713ca01ec22e8a0b03e2294c8428a5b12d614a409592df218e15c40328a4c80fb01ec8428a5b14a61174505811901ea04ac18891cd01a213d4522407ba10a178c06989e480cb47bc0ce40638466069a02ac3fd03aa53ea029c203050a09f416b404583120e3a014c5870339006e03486ce80133bbc21f8ef4800f09bc136829901ed00160028009000e006c70b813302ae0e6c14e82148037001400d833f0052001400d83390e62032431c80ce805300240038044803700a40028333003500a60048007005201161fa81328053002400d80bf000a014c1cd82bf00520dbc0ff839f148e0c4a014c00500a6006c004800707360afc154833500520d841ed83ad06e500a61cd82bf05520cdc01480bf148e51d402a839f06b60d74022405585fe0be4022c3df00f500a60d380bf148e3d1c091824f07320f4c433828c803703241c78009000e00a400d82e9060e018c0048005008a0e6c15f84a1000207fc4d386a713b20e7c1894045801200140a9826c80530e3c0038005005204cc022805307360afc154839f024101160648007005204cc0318009000a0114029806500fa10f40ce84a100a901f61db830d0176291a032c1a702460c7c08b830d148e02f4250800112e9014e0048505000901161df8343008a054c1e34045808a069c091895507a500a606484990011006e24c81328013001c0c18009168e019401481f50252006c1bb824f0102035409983e70c72033c204843d016a014c08d84b102d2203440588111fea1fe4400888f081e103403e80d909ce18d430c40d58036002404081f5030604a4127811b034e04b4002408180ca07d40c181290012006c127811b034e0014014808104221adc1b182cf05fa217446b837f03ce02ba040c0290d5607d40c181290012006c127811b034e001c1bb806502660a6c4d3843d01aa05540ce401b80360204057412184d60f441cb8867050502060908081029604a40fa8183000a069c08d8333066a0a3410383ad049902060a5812903ea060c00380050102069c1cd817702360afc152828d19960942040c0810037052c09481f500ca060c0038009168e0014139827904a60e6c199833904260f141c980b50292006c155414b83ea0bbc0048183036a21040a58293051e09e416f821f0a8205c20a5c1f5030604a400481cd0236069c1778007079618dc5a3800502c60f9c096c15f2a5904a60048005066e0692067c00110d100a60c1800700122d1c0028143065e033c0968977087a04a419b81e9005104a60a1832f029604a480a8ff5111610f427481be825b00240c1800503ea04b419781a70236052e19b84b4805312d40298379065e050c199833907c600a413c90732609033e1ea82fb06ed0196004806500c7001c00287390e6e04ca004c1f5000a060c004816f12d2001c002813303da09dc031814b0651018e0038005034e01dc06781ef00c6) (ReplayFast.packedGroup 6 0x34406480e9094e4064197801f0c2218142a3876d0a56173420f81090952169c199804b0389015e06484a70c2218140a580850192129c0268605010601143bb878a808b032425390190c0a02ec022804d02ce020c09594570b9a12a42d3924108a2015c1e140458cbe1ddc06484a720321844302814b01fa12a42d380450eda1e14471817928e903f63088605029617343b6804481d308440a580d281930344108814b0192034e07e8064819303b406880af0296181410886110eee034c064876d0f16038c04940c981c6042406440e38ce2138c7c340d3817e02ea068c02f1865032604b80930245007e00f84a6816344640e140a989ae058200fd0190661000600f80008137071c0e14019a1ae07940d58018805300a42be812a80af0724843401780ae005a02ac09b00a9023e2b281cb025100061818315000102260df820a80f302bc0e6852c80ab023c0124043866e0cba01fc11503cd008604580a8802f010c03280170bd201e40218065007e005c378959d1126150c41a877500aa50ac5038a4103e2083c0de80f3037203d40104079802e15b402186f100c9019e29680ae8087420c06980b701624464021403f807e019a00bc03f002e019e20884cc802f005c524813b01a61e9c2ef82110afa145c5b2877500ce502440d818f021201541fc870328561004520905f106206bc26a800505b60b9c1ac81b526ee19dc88c812d015e207c6b2406792b60c3a021c01f026603b40da816e807f06dc01f80b1099900fe0db803f00f2071c0338043015d019e0db8079038e00fc00280c9140e4ddc28a826f04da4a1c21880750926022c08f80ef06a2019a03cc03f000a06d404480af00f2060c0c0829901f101e60c1801300f20342044c03f000a06d4044825701d205b2044c0c9140e00fc0028089020e256c0bb85c48113041c07181f90315010e039826c807f02240db8153007a00fc0e39136807f02240a98041008600fc0d180710192281c0838dc5149249a40c3830b02b20e4417a832082a706dc06c81530363053405b41538192281c08380c9140e256c0db959f03f64f7445d40958c8a298a044c0c9140e02240a981b5020e02dc0a68095036a01040b6c2db064d02560648a07036e567c1fb81b303620b72044c1b701b20324503895b020e0254044816d029a038c14b416d8192281c4ad816d00de062c1fb887483170b84a01416d92b608a40694153836e03660e380b6819306dc10684cc802f005c2b740c183a6071a05ed119037e0b0c88d812880731dd483187910232024a00ec00502a603640d38039125a0b0415e9303003a030405e816d0b0222cc064416d8f1a071c09780c907064b8424c84a1093e078426c877311fd05862708a40817f138c08740a78aaa1594091406183ce0b244ff404b906202ac0da40478e8e084201bc0bf0199001e0b68273008e3a640038ae10c8a00dc02583470a42058201bc273132e029c11e40079d32011c003897906a60d2411e400783163a64023826f02da09cc0038fdb006d001e003816d1ca6084474c804701e20cac166806102da09cc1a4819f10f60e74196418b9d3209bc139836506ce012c1a482110352067a023c26f04e6062c0e780412a6e4d84023418b840e526a023c04705b603c2023c27304de011c13186050316081c0e7c1cf053212ea103c6090c0a09c20e7cd6704fe2dda0c5c26f04e64c1c145828101ed029e1a880a682db082413740a7864605840208404806f062c02583ed0492001c03093070cd200dc193803d02da16bc01e8061039e029c076403780c200da0cfc19f040d062e984821300960fb40c58540842709b414a818c841312bc0c642078e820842102c0d10421006e394801b0da1080e03f82b883cf11e40f341ff80c202aa0f7d1a10421008600281b501da0082031c06303dd07f6368821083df06742fd41ed805e08420f5c3870421064e010816b020e08e2085c193021600820f4c093059204a20f3c2c90991075688c80b682330464a8c40ab823202aa096c1190259033608c80cc814f046405341cd82324e7a0e3c119047d06fe08c8234834f04641cd416b82d6069a07ac0f5034d06ee1ba81a68147028c0d341b98512069a076c0ed034d06d69d581a6835314240d3419d8a0e069a0c9c4f1034d057e0af81a682a7054c0d3415982b2069a0adc15b034d053e0a781a6812b02540d3410b8216069a083c107034d06261c281a6811302240d341038206069a071c0e3034d03a607481a6829b05340d340ff81fe069a0bdc55d2b61035e03880d682ef07ec0bd417185e6534a06fc59d01bd012e02584fa82df007c33e40178162005a018c01f0061005600f801482d3007c1c04165803e142a0b1c01f0a21057600f886882af007c4d34155803e221a0a8c01f0db500e615980388297007c25e4149803e186a09ec01f14e904ce00f86d8815710d4055412d886a144a095c435084104a6238819c824711a40ce412189d6067208dc4590339045e22d819c821310540ce41058832067207ac503033903ae226819c81cb112c0ce40d18d260672051c0a30339027604e819c81771a0c0ce40b988ce067204fc4570339023e047819c8137026c0ce409788560672049c5850339021e0078622802f0b14007870b0bc638442e6857b0a2e004c26681a9016e064c043809303b6)))) (q (q (ReplayFast.packedGroup 6 0x734039800b234201aa039c2bb05820cc2035c1cd0422007e9bb801f0285018e28d88550e91017e00582db26ee070202ed241018d002e005805f00ba001423e813480170174005805f80be25ec002405f8932036c02ec0b500be126402e81a480bf0174197801d01310176097802f0022014435581570062121424a8335066e02dc02e95b32401017688c85db240a0f92028c02f01d100b606880c904024ad2008c011035206740a98012805700541f3401b8da20142006c00d06090046008802b000a056405b40118056001402f80630036452c0158069094e4684008806b0146020402e802d016d01ae04a83e9027201ac21d80a70372567c266405f842200ac008800310c605740b2864300be018c1f4822d00d61c7c12e80fd03ed018e039802a80bf00440158005055a04e40a68140805700440da80870da2084400cc18101f21c7c0874011802203b40da816d0022017c21c86d109f2004402f8019036a03b44cb8404803300440da80ed0076017c31c86c911a210e4368821104ae0aec045868510aa00ac08581930a36040c07f8589004a24dc0d5856925e60062008c05f0c720044017801501aa018c0d2401180be033c31c8011002a043202fc05f010f03b40da805180a2129a02fc05f00e706c40024063829e001202fc4a700d203a202ec13900d610ec1f44051801a0cc2027c8310231013602e80aa809338cc73a827b1f0d00ce271808880531d140314021805201fc01981f3001a00a408d8117038a00840148249009a0cf419d8049009e53ec0e3404f820a03ea024c04d001a00a404f81170236008419d83330092446411e804f00e6014402f8b7680e744645b4805f80e60282028c29304d9013e0f281790f2901360068029022e046c06e4049804200a408d8117001a01240608612809300a40068033022e046c026804901ca027c199833b047a013c0849122809f0e546be87910392515c175856880932ecc06b9088804300a408b80208053003405b802902be10ca014c0b70052003488c805100921244095803309261834027832e80930034024849105b60cba028c41f092200cc05b802922320034249832f0496013e0178337025a0cd40284033801a10ca014c19d001a1244249848f08660cbc01480af00ee0ccc0c181cd0066012e0ed83fa80674b8c0e64029801a4ddc219400d8c96013c80c800d005200cc025812b0926067412380a100ea4ddc20981830232234402f404b806601fc01440338052192c027804b075d00a6006864b005200cc08f81de80c7218c1084029801a036407690190312192c01481a9002500a6123816b005600b4a5486eb002500860dd8012803f049407c4019964a2bcc38b8b32801b40640278247001a007c248849300420064031802901ea057c040816701e23ecc6dc81ab05c20092031c02120320f0400681611f5e19d40f14029a0320f04247864b009e00a40a582e300c6059c299808b0de5018e88c81ad048e3ecc6dc806f014a1eac09640198042406400f8483091e124c248800d0c96013c1718247070e06a416880f10256059c7d980192232016c0d6806f07c20f74a84858c8033008400f82d102ce40641c3849309220034325804f0052058400c405ba232178403785b8804340641e0801f0926192c027802900420e1c34a841309bd008680c83c1001a1e349e88012803f007c325804f0052406402d80a5011600842b1812880b740641e0805b003e0034325804f0052091c09585cd228202cc04686e100c6021c30b816f01da0c5418d80bf0421021e80c864b05c6091c46884df20be0ad4047405b803e192c0279019048e1b2402d812b0782234483b405b91a2008200fc64b009e00a40a5901905c6091c00f8323062e021c09581a100b6508c1e080a502521d34015855d2236030c4124087803e1b2432590190eca0e0c043408f805602b407640638bc2169c88c80ed0951007e00f800d2032013c32582470782018c09581670b9a1d947d9816f01da2444a7891190bc223e2031d0190782192c027802902960b8c08480a50116508c094874d0aba154488d819b02e62bb435d9401033e0d54015400d8c96013c014814b20320b8c2ed91a10b92018c10883c1210a003408480a5041601fc045824303d204a404780bd0ac6066c0758173284605ec3a6882507fd00362e4864b009e00a400685f282df007c0b784a8801b192c027812b029640641e085db0052091c249800d0a661d947d98dc111f1003603185c9228217dc0e8800d0a3105be23d808682c34064203807101020acc15080a502de134424880c9256615c4453886f02c2110c213826f02861494145416f8102029415d81c309c602a410886d1030903ae3c880eb0ad10586222853f0891056e1a782d480ab0154009415382b602da0a8c10f0247139426e8a40802f005c0b84101802e040208fc0170481045600b85a4820f005c1a540fd802e20e2069c0171159034600b89dc8193005c4f040bb802e277a050c0171359025e00b89e6810b190c0a84083866e0d149bb8409028e1c4c1f34057870e096419840458c7e130200fc01f0c22183c00788550089012e16185770255011606882110006007c0a580d10422034c9bb401f81a2084406484a7003e406419780af0eee011402b804b044a19c404b80a0809701143bb80af0296) (ReplayFast.packedGroup 6 0x73410140098002004c1ff400783da000c18e831501de004c000801126ee02bc0038123122a0cfc024400780064ddc000801108f2044c00284e3015633aa002c00100c1000e0008011000607b40038005001200741058015137a007a00ac0030012007400b4009800607b40048045000e00440d380050122027415982bd000200541f3802b066a00c432186cf0fde100417281750fb1005600080070022000c0d38005056607b4009808303ce00240218091013a0af400a81470e2610240aa803900d1005600080070022000c0d38005056607b4009808300120114048809d014a0cd400a8643014e1ba40198001000e004400181a7000a0acc0f680130106007e0f38122801301440014007800600440d3807b000607b400884e3002600040eb800303da004427180010012001c1f34009800600440d38001001201f415e840703da138c009833907fe0e2c01883a08013000c0f6801109c60024001833903da004c00083bf07fe1aac02b400980020f9c251849f077d000e0018009000201540098231016e00840ed80a5015e007c09f4021803e000c0f78011038e09ba00fc001000601540098009046207bc0088365015e029406c4009800607bc02a80010022001406484e10162026c0d690ef29f6076c0e889bd1e8e11f425340038002004c001801f000200441b48013093e002401e8037021a007c000801106d2004c24f8009007a12342508045009e037c01386a71f3a033200fc0130002000c0008011003e014c0ad8326803f004c0008862802f00040e14013803e005c00080110026043c2e484e30405007e00b8001002202fc0088017000202e41d7800f007e054200bc66f002e00d410280af002201dc0a5806503de00ec054802c802f07bc007c1d50021002e20e8122800f00740e14001801e02bc00b801f000e002c007849701de004418a800100fe4b8c057852d03fe012a000c021000e00040088071019613441b18137102e0102010c00f0022019c009805c803f004400f807f01b1007e00780790021003e00781ef00fe001c005849926ee007c01782bb00bd003e0358025001e008401180070016039c1e0818f094a561400940258042008c0cb801303a202da010c023000e002c24b80cb01de039c01084d1002202dc0e391190a6e06b40078db91f6601c4052802500de018c28e91c72292032405d813101e60f643744023800e002c24c80e703d60dec035802300b20f040f184a50dbe4a2a02cc06b0782002c00380ef093207ac1bd80e70022446445d802300d601740a58065090e125ca0f80351b7205fc02c8de100b61e5c7c180ba80b3001c00580ef09320dec07388bb1b724d6c0c8402380d6001c005849903d60dec0a58487092e03bc073802100220234012851d00b2076c88c81d103ba016c29b91c707c21d4c011942304b20ea202cc06b000e002c073849901de07ac1bd808d004a01b415d82b71fb60a840f5826f0286089c14580f700b20632036c3c1258205d4192406b81b20042010c00b004101a638582d280571c2c015401b80360842031c70b0259009e385802680bb0b4410840578e16021202ac069042100c63858030802b1c2c00a40538e160592027c70b02c501365168210808b1c2c0a440438e1604f2009c70b002500ee2058210806b1a54108402f800e00d42768017005e08440578497002242142c085f700760f0412180d1012e034c080890e8077060c03a80a0806b005c009802f8d2a02ba00bc011027608441b58180800f002c008803b0dae001c00b82d1008a015c0578077005e0cc4078825b068e01340be4017801600ec36b801704b2031200bc00b0422001c01d86d70c0e181405780170c7e192407c86710242024c3c587750e12066200bc0430661001e005802100761b5c008800706620cbc05b8017042200d403f9377015e01dc19c804f0c760662027c64d030608dc0e881db0fb100d605b800b00761b5c003832f066200842fe8011038e446419a80e0802f002c01d86d700da001e003800b00760964057825b0c9218fc008801723420b440e38077006a0e340ff81db00a500d60c181db06d9005e005803b04b202bc31f8211002e017403f40178016015400840078076002c01086d704b202bc31f800706020f1c14f8143044e00d400b404180ca22a491180c8807702dc027803b0016004488c80210da200bc07885fd05a2071c03180e102220d3c39f8127030601cc0204063805e44641f98080809f00ec02795390022071c005802103b20f3400981f526ee0cec19a803503b602bc1fd8195062e005c0a14055838e0764009937703b604540ef404f80160084008803b2232013c0b48065038e13441f88063025a015407980c90522041c06885bd120901560708fab03f20152031c011223256ac0e3405d8ce203e2027c5c1120501060a280aa8077002c008803b00824ddc28c4041802201fc033803ba34213b403f85c90bb6002c008806b0d9200ec0e6858325c6076c0e5800f210a2344970805d144e041c598403b80d604cc00586c909da17242ed93770076160403188d10bee01041c182868083160403f85db0022013c020805e810306040fa811d088d01ae8d08211010202bc03f867100d6160c2e4800b004212ac2d685db25c6072c02e80f88103002c8d0821100e6007a035c07f0022)) (q (ReplayFast.packedGroup 2 0x124002800a802b001c00082d5002100260008438800f001c0018013000200240fe80468013001c00980010031001e001831d000e07bc0048003062a001c00a8001067e4ddc05785fb0026005c0ed84c4802f004c0e240158006000400381ef063a004c1ff8003062a004c9bb833f015e071400385c90022) (q (ReplayFast.packedGroup 1 0x4c00380030032006a002c003002600040088005009a56b40149377015e038c20e8150800b001c001801300020044116801503da4ddc19f80af01c6) (ReplayFast.packedGroup 0 0x240078003000e0014000800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34293 : (runProg 6 (evenMask 217) (s34293,get4 s34293 0) p34293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  intro h16 h26 h27 h30 h32 h64 h78 h87 h90 h91 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z5268 u32 32) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6918 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z165,Z3656,Z165,Z165⟩,⟨Z996,(R Z6108 u16 16),Z996,Z996⟩,⟨(R u109 Z1936 109),(R (R Z7015 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2661,Z7568,Z2661,Z2661⟩⟩,⟨⟨Z331,(R (R Z4010 u32 32) u96 96),Z331,Z331⟩,⟨Z1122,(R Z6536 u30 30),Z1122,Z1122⟩,⟨(R u102 Z2087 102),Z7228,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2830,(R (R Z7681 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z460,(R (R Z4741 u32 32) u96 96),Z460,Z460⟩,⟨(R u87 Z1234 87),Z6781,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7332 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3087 124),(R (R Z7832 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,Z5388,Z767,Z767⟩,⟨Z1781,Z6938,Z1781,Z1781⟩,⟨(R u113 Z2520 113),(R Z7456 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z185,Z3756,Z185,Z185⟩,⟨Z1018,(R Z6250 u16 16),Z1018,Z1018⟩,⟨(R u102 Z1989 102),(R Z7098 u30 30),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u49 Z2688 49),Z7592,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,(R Z4166 u78 78),Z359,Z359⟩,⟨Z1139,Z6638,Z1139,Z1139⟩,⟨Z2175,(R Z7258 u30 30),Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z7716,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4864 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1322 26),(R Z6809 u30 30),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2315 109),(R Z7355 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5769 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,Z6966,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1034,Z6302,Z1034,Z1034⟩,⟨Z2029,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2029,Z2029⟩,⟨Z2762,(R (R Z7631 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z384,(R (R Z4331 u32 32) u96 96),Z384,Z384⟩,⟨(R u87 Z1182 87),Z6719,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2213 43),(R Z7293 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2889,(R (R Z7747 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5016 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1459 124),(R (R Z6847 u64 64) u128 128),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2335 45),(R Z7390 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,Z5972,Z932,Z932⟩,⟨Z1880,Z6990,Z1880,Z1880⟩,⟨(R u113 Z2605 113),Z7527,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3861,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u93 Z1076 93),Z6436,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2067,Z7190,Z2067,Z2067⟩,⟨Z2792,(R Z7655 u30 30),Z2792,Z2792⟩⟩,⟨⟨Z400,(R (R Z4573 u32 32) u96 96),Z400,Z400⟩,⟨(R u87 Z1199 87),Z6758,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2237 107),(R Z7310 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u26 Z2966 26),(R Z7783 u30 30),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z611,(R (R (R Z5152 u32 32) u78 78) u96 96),Z611,Z611⟩,⟨(R u93 Z1510 93),Z6889,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7412,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z696 u30 30),(R (R Z5273 u32 32) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1745,(R (R Z6923 u16 16) u30 30),Z1745,Z1745⟩,⟨(R u113 Z2508 113),Z7442,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z173,Z3688,Z173,Z173⟩,⟨Z1000,(R Z6198 u30 30),Z1000,Z1000⟩,⟨(R u102 Z1975 102),(R (R Z7033 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2665 124),Z7573,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z335,(R (R Z4082 u32 32) u96 96),Z335,Z335⟩,⟨Z1127,(R Z6574 u30 30),Z1127,Z1127⟩,⟨(R u102 Z2091 102),(R (R Z7237 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2834,(R (R Z7686 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u26 Z475 26),(R Z4763 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1243,Z6789,Z1243,Z1243⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7337 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3098 124),Z7837,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,(R (R Z5467 u32 32) u96 96),Z775,Z775⟩,⟨(R u107 Z1815 107),Z6944,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3761,Z189,Z189⟩,⟨Z1022,(R Z6266 u16 16),Z1022,Z1022⟩,⟨(R u102 Z1993 102),Z7112,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2713 113),(R Z7598 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,(R Z4184 u78 78),Z366,Z366⟩,⟨Z1143,(R (R Z6688 u64 64) u128 128),Z1143,Z1143⟩,⟨Z2180,Z7266,Z2180,Z2180⟩,⟨Z2867,Z7727,Z2867,Z2867⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4874,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1361 27),Z6822,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2320 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5774 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,Z6971,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z7496,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨Z1038,Z6326,Z1038,Z1038⟩,⟨Z2044,(R Z7174 u16 16),Z2044,Z2044⟩,⟨(R u102 Z2770 102),Z7638,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z388,(R (R Z4561 u32 32) u96 96),Z388,Z388⟩,⟨(R u87 Z1187 87),Z6726,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2224 43),(R Z7297 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,Z7759,Z2893,Z2893⟩⟩,⟨⟨Z594,Z5023,Z594,Z594⟩,⟨(R u93 Z1495 93),(R Z6852 u30 30),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z959 u23 23),Z6010,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1884,Z6996,Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R Z7533 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,⟨Z1096,(R Z6458 u30 30),Z1096,Z1096⟩,⟨(R Z2072 u38 38),Z7198,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R Z2810 u23 23),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z404,(R (R Z4581 u32 32) u96 96),Z404,Z404⟩,⟨Z1217,(R Z6764 u16 16),Z1217,Z1217⟩,⟨(R u107 Z2241 107),(R Z7316 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2984 124),(R Z7788 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z615,(R Z5158 u78 78),Z615,Z615⟩,⟨(R u93 Z1516 93),(R (R Z6900 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7418,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),(R (R Z5373 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R Z6930 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z7448,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z177,Z3708,Z177,Z177⟩,⟨Z1004,Z6220,Z1004,Z1004⟩,⟨(R u102 Z1981 102),(R Z7055 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2670,Z7578,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z343 87),Z4108,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1131,(R Z6586 u30 30),Z1131,Z1131⟩,⟨Z2095,Z7243,Z2095,Z2095⟩,⟨Z2844,Z7691,Z2844,Z2844⟩⟩,⟨⟨Z500,Z4795,Z500,Z500⟩,⟨(R (R Z1304 u90 90) u91 91),Z6794,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2306 45),(R Z7341 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3102 124),Z7843,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z812,(R (R Z5472 u32 32) u96 96),Z812,Z812⟩,⟨(R u107 Z1828 107),(R Z6950 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z7474,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3765,Z193,Z193⟩,⟨Z1026,(R Z6276 u16 16),Z1026,Z1026⟩,⟨Z2006,(R Z7128 u30 30),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z7602 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4220,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1147,(R (R Z6706 u64 64) u128 128),Z1147,Z1147⟩,⟨Z2200,(R (R Z7277 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2873,(R (R Z7732 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4942 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1371 27),Z6829,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2324 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z87,Z3506,Z87,Z87⟩,⟨(R u26 Z894 26),(R (R Z5779 u32 32) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1869,Z6977,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7506,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z255,Z3821,Z255,Z255⟩,⟨(R (R Z1063 u23 23) u29 29),(R (R Z6345 u64 64) u128 128),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2049,(R Z7178 u16 16),Z2049,Z2049⟩,⟨(R u102 Z2776 102),(R Z7643 u30 30),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z392,(R (R Z4565 u32 32) u96 96),Z392,Z392⟩,⟨(R u87 Z1191 87),Z6736,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2228 107),(R Z7302 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z602,(R Z5086 u78 78),Z602,Z602⟩,⟨(R u93 Z1499 93),Z6869,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7401,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R Z986 u91 91),(R (R Z6028 u64 64) u128 128),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1888,(R (R Z7000 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2647,(R (R Z7551 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z294 u78 78),Z3879,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,(R (R Z6490 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u102 Z2079 102),Z7215,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2818,Z7668,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4586 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1224 u23 23),(R Z6769 u16 16),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2247 43),(R Z7321 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u45 Z622 45),(R Z5173 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z6905,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨Z2479,Z7423,Z2479,Z2479⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z752,(R (R Z5378 u32 32) u96 96),Z752,Z752⟩,⟨(R u102 Z1770 102),Z6934,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2516 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3719,Z181,Z181⟩,⟨Z1008,(R Z6236 u16 16),Z1008,Z1008⟩,⟨(R u102 Z1985 102),(R (R Z7081 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u124 Z2674 124),Z7586,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z353,(R (R (R Z4150 u32 32) u78 78) u96 96),Z353,Z353⟩,⟨Z1135,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1135,Z1135⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7248 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z7703 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4859 u32 32) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1315 26),Z6803,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2310 45),(R Z7348 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3108 45),(R (R Z7850 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z5757 u32 32) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1841,Z6960,Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1030,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1030,Z1030⟩,⟨Z2020,(R Z7139 u30 30),Z2020,Z2020⟩,⟨Z2745,(R (R Z7622 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z380,(R (R Z4274 u32 32) u96 96),Z380,Z380⟩,⟨(R u87 Z1178 87),(R Z6715 u16 16),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2204,Z7288,Z2204,Z2204⟩,⟨Z2882,(R Z7737 u30 30),Z2882,Z2882⟩⟩,⟨⟨Z579,Z4957,Z579,Z579⟩,⟨(R u27 (R u26 Z1415 26) 27),(R (R Z6838 u64 64) u128 128),(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u109 Z2328 109),(R Z7383 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R (R Z5785 u32 32) u96 96),Z922,Z922⟩,⟨Z1875,Z6982,Z1875,Z1875⟩,⟨(R u49 Z2591 49),Z7520,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3829,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1068 u23 23) u29 29),Z6356,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2057,(R Z7184 u16 16),Z2057,Z2057⟩,⟨(R u102 Z2780 102),Z7650,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z396,(R (R Z4569 u32 32) u96 96),Z396,Z396⟩,⟨(R u87 Z1195 87),Z6750,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2233 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2953 26),(R Z7777 u30 30),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z607,(R Z5098 u78 78),Z607,Z607⟩,⟨(R u93 Z1505 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7407,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨Z992,(R Z6066 u30 30),Z992,Z992⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7005 u30 30),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R Z2652 u60 60),(R (R Z7560 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z323 u23 23),Z3883,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1111,Z6520,Z1111,Z1111⟩,⟨Z2083,Z7223,Z2083,Z2083⟩,⟨(R u87 Z2822 87),Z7675,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1228 87),(R Z6775 u16 16),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2270 107),(R Z7327 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z5185 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6913,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R Z2485 u128 128),Z7428,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R (R Z5270 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6919 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z7434,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z166,Z3680,Z166,Z166⟩,⟨Z997,(R Z6170 u16 16),Z997,Z997⟩,⟨(R u102 Z1970 102),(R (R Z7021 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 Z2662 124),(R Z7569 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4012 u32 32) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1124,Z6545,Z1124,Z1124⟩,⟨(R u102 Z2088 102),(R Z7229 u30 30),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u87 Z2831 87),Z7682,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u26 Z469 26),Z4745,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u87 Z1237 87),(R Z6784 u30 30),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2275 107),(R Z7333 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3092 124),Z7833,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,Z5408,Z772,Z772⟩,⟨Z1784,Z6939,Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z7457 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3758,Z186,Z186⟩,⟨Z1019,(R Z6252 u16 16),Z1019,Z1019⟩,⟨(R u102 Z1990 102),Z7105,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u49 Z2694 49),Z7593,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,(R Z4168 u78 78),Z360,Z360⟩,⟨Z1140,(R (R Z6652 u64 64) u128 128),Z1140,Z1140⟩,⟨Z2176,(R Z7259 u30 30),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R (R Z7717 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4866 u32 32) u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u26 Z1323 26),Z6813,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2316 109),(R Z7357 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5770 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,Z6967,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z7489,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1035,Z6304,Z1035,Z1035⟩,⟨Z2032,(R (R Z7169 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u102 Z2763 102),(R (R Z7632 u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z385,(R (R Z4332 u32 32) u96 96),Z385,Z385⟩,⟨(R u87 Z1183 87),Z6721,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2214 43),(R Z7294 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u128 128),Z7750,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5017 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1460 u90 90) u91 91) u96 96),(R Z6849 u30 30),(R (R (R Z1460 u90 90) u91 91) u96 96),(R (R (R Z1460 u90 90) u91 91) u96 96)⟩,⟨(R u45 Z2336 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z933 u90 90),Z5984,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1881,(R (R Z6991 u64 64) u128 128),Z1881,Z1881⟩,⟨(R u113 Z2612 113),Z7528,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z6446 u64 64) u128 128),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2068,Z7191,Z2068,Z2068⟩,⟨Z2795,(R Z7656 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z401,(R (R Z4574 u32 32) u96 96),Z401,Z401⟩,⟨Z1201,Z6760,Z1201,Z1201⟩,⟨(R u107 Z2238 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2973 124),(R Z7784 u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z612,(R (R (R Z5153 u32 32) u78 78) u96 96),Z612,Z612⟩,⟨(R u93 Z1513 93),Z6891,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2435,Z7413,Z2435,Z2435⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z5275 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1746,(R Z6925 u16 16),Z1746,Z1746⟩,⟨(R u113 Z2509 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z174,Z3691,Z174,Z174⟩,⟨Z1001,(R Z6200 u30 30),Z1001,Z1001⟩,⟨(R u102 Z1976 102),(R (R Z7035 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2667,Z7574,Z2667,Z2667⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4084 u32 32) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1128,(R Z6578 u30 30),Z1128,Z1128⟩,⟨Z2092,Z7238,Z2092,Z2092⟩,⟨Z2840,(R (R Z7687 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4774 u32 32) u96 96),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1246,Z6790,Z1246,Z1246⟩,⟨(R u45 Z2299 45),(R Z7338 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7839 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,(R (R Z5468 u32 32) u96 96),Z776,Z776⟩,⟨(R u107 Z1818 107),(R (R Z6945 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z7464,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3762,Z190,Z190⟩,⟨Z1023,(R Z6270 u16 16),Z1023,Z1023⟩,⟨(R u102 Z1994 102),(R (R Z7117 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2714 113),(R Z7599 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,(R Z4188 u78 78),Z369,Z369⟩,⟨Z1144,Z6694,Z1144,Z1144⟩,⟨Z2195,Z7268,Z2195,Z2195⟩,⟨Z2869,Z7728,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z542 107),Z4894,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1362 27),Z6823,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2321 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5775 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1864,Z6972,Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨Z1040,Z6330,Z1040,Z1040⟩,⟨Z2046,(R Z7175 u16 16),Z2046,Z2046⟩,⟨(R u102 Z2772 102),Z7639,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z389,(R (R Z4562 u32 32) u96 96),Z389,Z389⟩,⟨(R u87 Z1188 87),Z6727,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2225 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z596,(R (R (R Z5063 u32 32) u78 78) u96 96),Z596,Z596⟩,⟨(R u93 Z1496 93),(R Z6853 u30 30),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z968 87),Z6012,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1885,Z6997,Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R Z7534 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3875,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1098,(R Z6460 u30 30),Z1098,Z1098⟩,⟨(R u102 Z2076 102),Z7200,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2815,Z7663,Z2815,Z2815⟩⟩,⟨⟨Z405,(R (R Z4582 u32 32) u96 96),Z405,Z405⟩,⟨Z1220,(R Z6765 u16 16),Z1220,Z1220⟩,⟨(R u43 Z2243 43),(R Z7318 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z616,(R Z5159 u78 78),Z616,Z616⟩,⟨(R u93 Z1517 93),(R Z6901 u16 16),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7419,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),(R (R Z5375 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1756 u38 38),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2513 113),Z7449,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨Z1005,(R (R Z6230 u64 64) u128 128),Z1005,Z1005⟩,⟨(R u102 Z1982 102),(R Z7056 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u124 Z2671 124),Z7581,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u87 Z345 87),Z4116,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1132,(R Z6588 u30 30),Z1132,Z1132⟩,⟨Z2100,Z7244,Z2100,Z2100⟩,⟨Z2846,Z7693,Z2846,Z2846⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4797,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1309 26),Z6795,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2307 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7845 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z821,(R (R Z5754 u32 32) u96 96),Z821,Z821⟩,⟨Z1833,Z6954,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1027,(R Z6278 u16 16),Z1027,Z1027⟩,⟨Z2009,(R (R Z7136 u64 64) u128 128),Z2009,Z2009⟩,⟨(R u113 Z2726 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4232,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1175 87),(R (R Z6708 u64 64) u128 128),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2201,(R (R Z7282 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2876,(R Z7734 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z556 107),Z4946,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1375 27),Z6834,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 Z2325 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z896,(R (R Z5781 u32 32) u96 96),Z896,Z896⟩,⟨Z1870,Z6978,Z1870,Z1870⟩,⟨(R u49 Z2587 49),Z7507,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z258,Z3825,Z258,Z258⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R Z6346 u64 64) u128 128),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2054,(R (R Z7179 u16 16) u30 30),Z2054,Z2054⟩,⟨(R u102 Z2777 102),Z7646,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z393,(R (R Z4566 u32 32) u96 96),Z393,Z393⟩,⟨(R u87 Z1192 87),(R Z6739 u30 30),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2229 107),(R Z7303 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),(R Z7769 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z603,(R Z5087 u78 78),Z603,Z603⟩,⟨(R u93 Z1500 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7402 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z158,Z3633,Z158,Z158⟩,⟨Z989,(R Z6040 u16 16),Z989,Z989⟩,⟨Z1889,(R Z7002 u30 30),Z1889,Z1889⟩,⟨(R Z2649 u60 60),Z7552,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1105,(R (R Z6492 u64 64) u128 128),Z1105,Z1105⟩,⟨Z2080,Z7216,Z2080,Z2080⟩,⟨Z2819,(R (R Z7672 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4588 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R Z6770 u16 16) u30 30),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨(R u43 Z2249 43),(R Z7322 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z625 45),(R Z5174 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1572,Z6906,Z1572,Z1572⟩,⟨(R Z2482 u128 128),Z7424,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z753,(R (R Z5380 u32 32) u96 96),Z753,Z753⟩,⟨Z1772,Z6935,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z7453 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3721,Z182,Z182⟩,⟨Z1009,(R Z6240 u16 16),Z1009,Z1009⟩,⟨(R u102 Z1986 102),(R Z7086 u30 30),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2677,(R (R Z7587 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z354,(R (R (R Z4151 u32 32) u78 78) u96 96),Z354,Z354⟩,⟨Z1136,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1136,Z1136⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7253,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4861 u32 32) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1316 26),(R (R Z6805 u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2311 45),(R Z7349 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3134 109),(R (R Z7851 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z5759 u32 32) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1849,Z6961,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z7484,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,Z6294,Z1031,Z1031⟩,⟨Z2021,(R Z7140 u30 30),Z2021,Z2021⟩,⟨Z2749,(R (R Z7626 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z381,(R (R Z4276 u32 32) u96 96),Z381,Z381⟩,⟨(R u87 Z1179 87),Z6716,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2205,(R (R Z7289 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2885,(R Z7738 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5012 u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 (R u26 Z1416 26) 27),(R Z6839 u30 30),(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u45 Z2330 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,(R (R Z5788 u32 32) u96 96),Z928,Z928⟩,⟨Z1876,Z6985,Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R Z7522 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3830,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z6366 u30 30),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2058,(R Z7185 u16 16),Z2058,Z2058⟩,⟨Z2782,(R (R Z7651 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z397,(R (R Z4570 u32 32) u96 96),Z397,Z397⟩,⟨(R u87 Z1196 87),Z6753,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2234 107),(R Z7307 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2956 26),(R Z7779 u30 30),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z608,(R (R (R Z5148 u32 32) u78 78) u96 96),Z608,Z608⟩,⟨(R u93 Z1506 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7408,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z162,Z3652,Z162,Z162⟩,⟨Z993,Z6088,Z993,Z993⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7006 u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2653 u60 60),(R (R Z7563 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z325 u23 23),Z3884,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1114,(R (R Z6530 u64 64) u128 128),Z1114,Z1114⟩,⟨Z2084,Z7225,Z2084,Z2084⟩,⟨(R u87 Z2823 87),(R (R Z7677 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4692,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1230 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7328 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3042 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5186 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1614 93),Z6915,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2486 u128 128),Z7429,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z5271 u32 32) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6920 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7435 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z167,Z3684,Z167,Z167⟩,⟨Z998,(R Z6172 u16 16),Z998,Z998⟩,⟨(R u102 Z1972 102),(R (R Z7026 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2663 124),Z7570,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z333,(R Z4052 u78 78),Z333,Z333⟩,⟨Z1125,(R (R Z6566 u64 64) u128 128),Z1125,Z1125⟩,⟨(R u102 Z2089 102),Z7234,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u87 Z2832 87),Z7683,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1239,Z6786,Z1239,Z1239⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7334 u16 16) u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3093 124),Z7834,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z773,(R (R Z5464 u32 32) u96 96),Z773,Z773⟩,⟨(R u43 Z1789 43),Z6941,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7458 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z187,Z3759,Z187,Z187⟩,⟨Z1020,(R (R Z6258 u16 16) u30 30),Z1020,Z1020⟩,⟨(R u102 Z1991 102),(R (R Z7106 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2708 113),Z7595,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,(R Z4172 u78 78),Z363,Z363⟩,⟨Z1141,(R (R Z6672 u64 64) u128 128),Z1141,Z1141⟩,⟨Z2177,(R Z7263 u30 30),Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R (R Z7722 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4867 u32 32) u96 96),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u26 Z1327 26),(R (R Z6817 u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2317 109),(R Z7358 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5772 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1860,Z6969,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z7491,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1036,(R Z6314 u30 30),Z1036,Z1036⟩,⟨Z2041,(R (R Z7171 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u102 Z2768 102),Z7633,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z386,(R (R Z4554 u32 32) u96 96),Z386,Z386⟩,⟨(R u87 Z1184 87),(R Z6722 u30 30),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2222 43),(R Z7295 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2891 u128 128),(R (R Z7753 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z592,(R (R Z5019 u32 32) u96 96),Z592,Z592⟩,⟨(R u93 Z1493 93),(R Z6850 u30 30),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R Z7392 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z934 u90 90),(R Z5994 u30 30),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1882,(R Z6992 u30 30),Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3868,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z6448 u64 64) u128 128),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2069,Z7192,Z2069,Z2069⟩,⟨Z2801,(R Z7657 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z402,(R (R Z4575 u32 32) u96 96),Z402,Z402⟩,⟨Z1213,Z6762,Z1213,Z1213⟩,⟨(R u107 Z2239 107),(R Z7314 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2975 124),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z613,(R (R (R Z5155 u32 32) u78 78) u96 96),Z613,Z613⟩,⟨(R u93 Z1514 93),(R Z6892 u30 30),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2456 u64 64),(R Z7414 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R (R Z5276 u32 32) u96 96),Z724,Z724⟩,⟨(R Z1753 u38 38),(R Z6927 u16 16),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2510 113),(R Z7444 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z175,Z3694,Z175,Z175⟩,⟨Z1002,Z6206,Z1002,Z1002⟩,⟨(R u102 Z1979 102),(R (R Z7036 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u124 Z2668 124),Z7576,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u87 Z340 87),Z4088,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1129,(R Z6580 u30 30),Z1129,Z1129⟩,⟨Z2093,(R Z7239 u30 30),Z2093,Z2093⟩,⟨Z2841,(R Z7688 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4789 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1253 u96 96),(R (R Z6792 u64 64) u128 128),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u45 Z2300 45),(R Z7339 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7841 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,(R (R Z5469 u32 32) u96 96),Z808,Z808⟩,⟨(R u107 Z1819 107),Z6947,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1024,(R Z6272 u16 16),Z1024,Z1024⟩,⟨(R u102 Z1995 102),Z7124,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2718 113),(R Z7600 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,(R (R Z4214 u32 32) u96 96),Z372,Z372⟩,⟨Z1145,(R (R Z6700 u64 64) u128 128),Z1145,Z1145⟩,⟨Z2197,(R (R Z7271 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2870,(R (R Z7729 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1365 27),Z6824,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2322 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5777 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,(R Z6973 u30 30),Z1866,Z1866⟩,⟨Z2574,Z7502,Z2574,Z2574⟩⟩,⟨⟨Z249,Z3817,Z249,Z249⟩,⟨Z1041,Z6332,Z1041,Z1041⟩,⟨Z2047,(R Z7176 u16 16),Z2047,Z2047⟩,⟨(R u102 Z2774 102),Z7641,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z390,(R (R Z4563 u32 32) u96 96),Z390,Z390⟩,⟨(R u87 Z1189 87),(R (R Z6730 u64 64) u128 128),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2226 107),(R Z7300 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7764,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z597,(R (R (R Z5078 u32 32) u78 78) u96 96),Z597,Z597⟩,⟨(R u93 Z1497 93),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7398,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z969 87),Z6022,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1886,Z6998,Z1886,Z1886⟩,⟨Z2626,(R Z7536 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u102 Z289 102),Z3876,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1099,Z6476,Z1099,Z1099⟩,⟨(R u102 Z2077 102),(R (R Z7201 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2816,(R (R Z7666 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z406,(R (R Z4583 u32 32) u96 96),Z406,Z406⟩,⟨(R (R Z1222 u23 23) u32 32),(R Z6766 u16 16),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R u43 Z2244 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2997 u90 90),(R Z7791 u30 30),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z617,(R Z5160 u78 78),Z617,Z617⟩,⟨(R u93 Z1518 93),Z6902,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7421,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R (R Z5376 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u102 Z1768 102),Z6932,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2514 113),Z7450,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3713,Z179,Z179⟩,⟨Z1006,(R (R Z6232 u64 64) u128 128),Z1006,Z1006⟩,⟨(R u102 Z1983 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u124 Z2672 124),Z7583,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4124 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1133,(R Z6590 u30 30),Z1133,Z1133⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7246,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z7695,Z2847,Z2847⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4803 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1310 26),(R Z6797 u30 30),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2308 45),(R Z7343 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7847 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z5755 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1837,(R (R Z6958 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z7479,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1028,(R Z6286 u16 16),Z1028,Z1028⟩,⟨Z2017,(R Z7137 u30 30),Z2017,Z2017⟩,⟨Z2731,Z7608,Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),Z4240,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1176 87),(R (R Z6710 u64 64) u128 128),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2202,Z7283,Z2202,Z2202⟩,⟨Z2878,(R Z7735 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R Z559 u91 91),Z4950,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1377 27),Z6835,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 Z2326 109),(R Z7379 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,(R (R Z5782 u32 32) u96 96),Z906,Z906⟩,⟨Z1873,Z6980,Z1873,Z1873⟩,⟨(R u49 Z2588 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨(R Z1065 u23 23),(R (R Z6347 u64 64) u128 128),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2055,(R Z7180 u16 16),Z2055,Z2055⟩,⟨Z2778,Z7647,Z2778,Z2778⟩⟩,⟨⟨Z394,(R (R Z4567 u32 32) u96 96),Z394,Z394⟩,⟨(R u87 Z1193 87),(R (R Z6747 u64 64) u128 128),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2230 107),(R Z7304 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z605,(R (R (R Z5092 u32 32) u78 78) u96 96),Z605,Z605⟩,⟨(R u93 Z1501 93),Z6875,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7405,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,⟨Z990,Z6044,Z990,Z990⟩,⟨Z1890,(R Z7003 u30 30),Z1890,Z1890⟩,⟨(R Z2650 u60 60),(R (R Z7556 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨Z1107,(R Z6498 u30 30),Z1107,Z1107⟩,⟨Z2081,Z7217,Z2081,Z2081⟩,⟨(R u87 Z2820 87),Z7673,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1226 u23 23) u32 32),(R Z6773 u16 16),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u43 Z2251 43),(R (R Z7323 u16 16) u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u45 Z627 45),(R Z5178 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1591 27),Z6907,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2483,(R Z7425 u30 30),Z2483,Z2483⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z755,(R (R Z5381 u32 32) u96 96),Z755,Z755⟩,⟨(R u102 Z1774 102),Z6936,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2518 113),(R Z7454 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3722,Z183,Z183⟩,⟨Z1016,(R Z6246 u16 16),Z1016,Z1016⟩,⟨(R u102 Z1987 102),Z7096,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2681,(R Z7588 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z356,(R (R (R Z4152 u32 32) u78 78) u96 96),Z356,Z356⟩,⟨Z1137,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1137,Z1137⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7255,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R (R Z7711 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4862 u32 32) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1317 26),Z6806,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2313 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z828 u96 96),(R (R Z5760 u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1850,(R Z6962 u30 30),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1032,Z6296,Z1032,Z1032⟩,⟨Z2022,(R Z7141 u30 30),Z2022,Z2022⟩,⟨(R Z2757 u38 38),Z7628,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z382,(R (R Z4329 u32 32) u96 96),Z382,Z382⟩,⟨(R u87 Z1180 87),Z6717,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2206,(R (R Z7291 u64 64) u128 128),Z2206,Z2206⟩,⟨(R Z2887 u128 128),(R Z7739 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5014 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1421 27),Z6844,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2332 45),(R Z7388 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z930 u90 90),(R Z5968 u16 16),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1878,Z6987,Z1878,Z1878⟩,⟨(R u113 Z2603 113),Z7525,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3831,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u87 Z1071 87),Z6384,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2059,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2059,Z2059⟩,⟨Z2787,(R Z7653 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z398,(R (R Z4571 u32 32) u96 96),Z398,Z398⟩,⟨(R u87 Z1197 87),Z6754,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2235 107),(R Z7308 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2964 26),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z609,(R (R (R Z5150 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨(R u93 Z1507 93),(R (R Z6883 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7410 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z163,Z3653,Z163,Z163⟩,⟨Z994,Z6094,Z994,Z994⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2654 u60 60),(R (R Z7566 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨(R Z1117 u30 30),(R (R Z6532 u64 64) u128 128),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2085,(R (R Z7226 u64 64) u128 128),Z2085,Z2085⟩,⟨Z2827,Z7678,Z2827,Z2827⟩⟩,⟨⟨Z455,Z4704,Z455,Z455⟩,⟨(R u87 Z1231 87),Z6779,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2272 107),(R Z7330 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3080 124),(R (R Z7829 u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5198 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u87 Z1618 87),(R (R Z6916 u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2490 49),Z7430,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z5272 u32 32) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,(R Z6922 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z7440,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z172,Z3686,Z172,Z172⟩,⟨Z999,Z6186,Z999,Z999⟩,⟨(R u102 Z1973 102),(R (R Z7030 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2664,Z7571,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z334 87),Z4056,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1126,(R (R Z6568 u64 64) u128 128),Z1126,Z1126⟩,⟨(R u102 Z2090 102),Z7236,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u87 Z2833 87),(R (R Z7684 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z472,(R Z4761 u78 78),Z472,Z472⟩,⟨Z1240,Z6788,Z1240,Z1240⟩,⟨(R u107 Z2277 107),(R Z7336 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3094 124),(R (R Z7836 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z35,Z35⟩,⟨Z774,(R (R Z5466 u32 32) u96 96),Z774,Z774⟩,⟨(R u43 Z1793 43),Z6942,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2523 49),(R Z7459 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3760,Z188,Z188⟩,⟨Z1021,(R (R Z6260 u16 16) u30 30),Z1021,Z1021⟩,⟨(R u102 Z1992 102),(R Z7109 u30 30),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2712 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z365,(R Z4176 u78 78),Z365,Z365⟩,⟨Z1142,Z6682,Z1142,Z1142⟩,⟨Z2178,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2178,Z2178⟩,⟨(R Z2866 u64 64),Z7723,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4870,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z6820 u30 30),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u109 Z2319 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5773 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R (R Z6970 u64 64) u128 128),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7492 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1037,(R Z6316 u30 30),Z1037,Z1037⟩,⟨Z2043,(R Z7173 u16 16),Z2043,Z2043⟩,⟨Z2769,Z7636,Z2769,Z2769⟩⟩,⟨⟨Z387,(R (R Z4556 u32 32) u96 96),Z387,Z387⟩,⟨(R u87 Z1186 87),Z6724,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2223 43),(R Z7296 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2892 u128 128),(R (R Z7758 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z593,(R (R Z5020 u32 32) u96 96),Z593,Z593⟩,⟨(R u93 Z1494 93),(R Z6851 u30 30),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R Z5996 u30 30),Z936,Z936⟩,⟨Z1883,Z6994,Z1883,Z1883⟩,⟨(R u113 Z2614 113),(R Z7532 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3873,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1095,Z6450,Z1095,Z1095⟩,⟨(R Z2071 u38 38),(R Z7193 u30 30),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨Z2804,(R Z7658 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z403,(R (R Z4576 u32 32) u96 96),Z403,Z403⟩,⟨Z1214,(R (R Z6763 u64 64) u128 128),Z1214,Z1214⟩,⟨(R u107 Z2240 107),(R Z7315 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2983 124),(R Z7787 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z614,(R (R (R Z5156 u32 32) u78 78) u96 96),Z614,Z614⟩,⟨(R u93 Z1515 93),Z6895,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2457 u16 16),Z7415,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z5317 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1754 u38 38),(R Z6928 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2511 113),Z7447,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3696,Z176,Z176⟩,⟨Z1003,Z6218,Z1003,Z1003⟩,⟨(R u102 Z1980 102),(R Z7053 u16 16),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u124 Z2669 124),(R (R Z7577 u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z341,Z4100,Z341,Z341⟩,⟨Z1130,(R Z6582 u30 30),Z1130,Z1130⟩,⟨Z2094,Z7241,Z2094,Z2094⟩,⟨Z2843,Z7690,Z2843,Z2843⟩⟩,⟨⟨Z489,Z4793,Z489,Z489⟩,⟨(R u93 Z1299 93),Z6793,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2301 45),(R Z7340 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7842 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,(R (R Z5471 u32 32) u96 96),Z810,Z810⟩,⟨(R u107 Z1827 107),Z6949,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z3764,Z192,Z192⟩,⟨Z1025,(R Z6274 u16 16),Z1025,Z1025⟩,⟨Z1996,(R (R Z7127 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z7601 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4216 u32 32) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1146,(R (R Z6705 u64 64) u128 128),Z1146,Z1146⟩,⟨Z2199,Z7274,Z2199,Z2199⟩,⟨Z2872,(R (R Z7731 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4927 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1367 27),(R (R Z6828 u64 64) u128 128),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2323 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R (R Z5778 u32 32) u96 96),Z883,Z883⟩,⟨Z1867,Z6976,Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z7503 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z250,Z3818,Z250,Z250⟩,⟨Z1042,Z6336,Z1042,Z1042⟩,⟨Z2048,(R Z7177 u16 16),Z2048,Z2048⟩,⟨Z2775,(R (R Z7642 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z391,(R (R Z4564 u32 32) u96 96),Z391,Z391⟩,⟨(R u87 Z1190 87),(R Z6732 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2227 107),(R Z7301 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,(R Z5082 u78 78),Z599,Z599⟩,⟨(R u93 Z1498 93),(R (R Z6862 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z7399,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3211⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨(R u87 Z981 87),(R (R Z6025 u64 64) u128 128),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1887,Z6999,Z1887,Z1887⟩,⟨Z2628,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u102 Z292 102),Z3878,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1101,Z6486,Z1101,Z1101⟩,⟨(R u102 Z2078 102),Z7210,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u87 Z2817 87),Z7667,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4584 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1223 u23 23) u32 32),(R Z6767 u16 16),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R u43 Z2246 43),(R Z7320 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2999,(R Z7792 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z5172 u78 78),Z618,Z618⟩,⟨(R u93 Z1554 93),Z6904,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2476,(R (R Z7422 u64 64) u128 128),Z2476,Z2476⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z751,(R (R Z5377 u32 32) u96 96),Z751,Z751⟩,⟨(R u102 Z1769 102),Z6933,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2515 113),Z7451,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3716,Z180,Z180⟩,⟨Z1007,(R Z6234 u16 16),Z1007,Z1007⟩,⟨(R u102 Z1984 102),(R Z7073 u30 30),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2673,Z7584,Z2673,Z2673⟩⟩,⟨⟨Z348,(R (R (R Z4149 u32 32) u78 78) u96 96),Z348,Z348⟩,⟨Z1134,(R Z6594 u30 30),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7247 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R Z7696 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4806,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1311 26),Z6801,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2309 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R (R Z7848 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z825 u78 78),(R (R Z5756 u32 32) u96 96),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1840,Z6959,Z1840,Z1840⟩,⟨(R u49 Z2532 49),Z7480,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1029,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1029,Z1029⟩,⟨Z2018,(R Z7138 u30 30),Z2018,Z2018⟩,⟨Z2734,(R (R Z7617 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),Z4252,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1177 87),Z6713,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2203,(R (R Z7286 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2879,(R Z7736 u30 30),Z2879,Z2879⟩⟩,⟨⟨Z565,(R (R Z4956 u32 32) u96 96),Z565,Z565⟩,⟨Z1413,Z6837,Z1413,Z1413⟩,⟨(R u109 Z2327 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,(R (R Z5784 u32 32) u96 96),Z921,Z921⟩,⟨Z1874,(R (R Z6981 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u49 Z2590 49),Z7517,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z268,Z3827,Z268,Z268⟩,⟨(R Z1067 u29 29),(R (R Z6348 u64 64) u128 128),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2056,(R Z7183 u16 16),Z2056,Z2056⟩,⟨(R u102 Z2779 102),Z7648,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z395,(R (R Z4568 u32 32) u96 96),Z395,Z395⟩,⟨(R u87 Z1194 87),(R Z6748 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2232 107),(R Z7305 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R Z7776 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z606,(R Z5093 u78 78),Z606,Z606⟩,⟨(R u93 Z1503 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7406,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨Z991,Z6052,Z991,Z991⟩,⟨(R u45 Z1904 45),(R Z7004 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2651,Z7558,Z2651,Z2651⟩⟩,⟨⟨(R Z321 u23 23),Z3882,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1108,Z6518,Z1108,Z1108⟩,⟨Z2082,(R Z7218 u30 30),Z2082,Z2082⟩,⟨Z2821,Z7674,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),Z4616,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1227 u32 32),(R Z6774 u16 16),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u107 Z2269 107),(R Z7325 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7817 u64 64) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5182 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6908 u30 30),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2484 u128 128),Z7426,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3434,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z5384,Z758,Z758⟩,⟨(R u102 Z1775 102),(R Z6937 u30 30),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2519 113),(R Z7455 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z184,Z3724,Z184,Z184⟩,⟨Z1017,(R Z6248 u16 16),Z1017,Z1017⟩,⟨(R u102 Z1988 102),Z7097,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u49 Z2682 49),Z7590,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,(R Z4156 u78 78),Z357,Z357⟩,⟨Z1138,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1138,Z1138⟩,⟨Z2155,(R (R Z7256 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2859,Z7714,Z2859,Z2859⟩⟩,⟨⟨Z512,(R (R Z4863 u32 32) u96 96),Z512,Z512⟩,⟨(R u26 Z1321 26),Z6808,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2314 109),(R (R Z7353 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z5768 u32 32) u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1853,Z6963,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1033,Z6300,Z1033,Z1033⟩,⟨Z2028,(R Z7142 u30 30),Z2028,Z2028⟩,⟨(R Z2759 u38 38),(R (R Z7629 u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z383,(R (R Z4330 u32 32) u96 96),Z383,Z383⟩,⟨(R u87 Z1181 87),Z6718,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2212 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5015 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1427 26),Z6846,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2333 45),(R Z7389 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z931 u90 90),Z5970,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1879,Z6988,Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z7526,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u87 Z1072 87),(R Z6416 u30 30),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2066,Z7189,Z2066,Z2066⟩,⟨Z2789,(R Z7654 u30 30),Z2789,Z2789⟩⟩,⟨⟨Z399,(R (R Z4572 u32 32) u96 96),Z399,Z399⟩,⟨(R u87 Z1198 87),(R Z6755 u30 30),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2236 107),(R Z7309 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u26 Z2965 26),(R Z7782 u30 30),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z610,(R (R (R Z5151 u32 32) u78 78) u96 96),Z610,Z610⟩,⟨(R u93 Z1509 93),(R Z6885 u16 16),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7411,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z164,Z3654,Z164,Z164⟩,⟨Z995,(R (R Z6100 u64 64) u128 128),Z995,Z995⟩,⟨(R u109 Z1931 109),Z7012,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2659 124),Z7567,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u87 Z329 87),Z3886,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1121 u30 30),(R Z6534 u30 30),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u102 Z2086 102),Z7227,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u87 Z2828 87),Z7679,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z459,Z4732,Z459,Z459⟩,⟨(R u87 Z1233 87),Z6780,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2273 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3082 124),(R (R Z7831 u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5212 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6917 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),Z7432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34293 ok34293)
