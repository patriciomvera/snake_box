import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s25156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 1080969471201902638) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 107763951239180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906726061)) (node (node (lf 2885787659) (lf 12215148598) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091751) (lf 9150503897146556252218) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 792724804888477732) (lf 1728707) (lf 1728707)) (lf 13724918087124272316500)) (node (node (lf 10330573011789929414664) (lf 954857684640038936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548461) (lf 950362886877184042) (lf 1548461) (lf 1548461)) (node (lf 1826971) (lf 8707709977384637136946) (lf 1826971) (lf 1826971)) (lf 1974465)) (node (node (lf 127005875314855) (lf 9150666011339979096094) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 6789167505832317108232) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3424567))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 34637770743847) (lf 105565599039546) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967755) (lf 1071971067906097164) (lf 131405666967755) (lf 131405666967755)) (lf 7449927759)) (node (node (lf 3154239495) (lf 15033983072) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023607) (lf 8855365009061525962828) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 8707908128071660404772) (lf 729159) (lf 729159)) (lf 16712130791)) (node (node (lf 1269909) (lf 13825064984) (lf 1269909) (lf 1269909)) (node (lf 4228341807) (lf 950373882933149752) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401323098192) (lf 8781587031169715273788) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293449)) (node (node (lf 57727112224777) (lf 136350717116456) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 8560117987306438590472) (lf 15503843527) (lf 15503843527)) (lf 66528037642341) (lf 3522881))) (node (node (node (lf 13221568645) (lf 112161125400600) (lf 13221568645) (lf 13221568645)) (node (lf 1080969475564863656) (lf 116561655005256) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5436465229) (lf 7674611224670521081870) (lf 5436465229) (lf 5436465229)) (lf 13577312605488510992464)) (node (node (lf 5435924489) (lf 1116994970222878778) (lf 5435924489) (lf 5435924489)) (node (lf 33539064487979) (lf 936823494854443016) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 8707664936990316838954) (lf 1827015) (lf 1827015)) (lf 16712114361)) (node (node (lf 1843393) (lf 1117015860944044056) (lf 1843393) (lf 1843393)) (node (lf 175926223028280) (lf 765686706262343688) (lf 175926223028280) (lf 175926223028280)) (lf 1876131) (lf 3424537)) (node (node (lf 101716705222793) (lf 136350985551916) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147973) (lf 8707800026287440527368) (lf 128106595147973) (lf 128106595147973)) (lf 136905372803273) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 918841537642201128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089971177395601554) (lf 136355548954736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7584096337) (lf 8707709957593427836942) (lf 7584096337) (lf 7584096337)) (lf 132507057660081)) (node (node (lf 14295408787) (lf 1080980471888609364) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 122607358820366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272277) (lf 1098981674983522364) (lf 15101272277) (lf 15101272277)) (lf 2056429)) (node (node (lf 95119098552453) (lf 112160789856286) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 8707502788712033533960) (lf 1597507) (lf 1597507)) (lf 7315693637) (lf 3211559)) (node (node (lf 129205167038635) (lf 14227767342) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 855774093314916364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3228021) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 1117004865827602478) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 130853695766540) (lf 130306155323589) (lf 130306155323589)) (lf 16175177901)) (node (node (lf 13624270987) (lf 12482797626) (lf 13624270987) (lf 13624270987)) (node (lf 105015642841239) (lf 9150485886046581620800) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 8707628904894762926116) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 1269787) (lf 100059182383128) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 1044951123436044330) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 7674701319752812838968) (lf 2056395) (lf 2056395)) (lf 136355549806784)) (node (node (lf 1035920284480454790) (lf 7084324435803647606824) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111747289221) (lf 846773496096194568) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3277113))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 61027123585067) (lf 116560715481146) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717255) (lf 792723703900438542) (lf 131405532717255) (lf 131405532717255)) (lf 132507192058063)) (node (node (lf 43433863667727) (lf 16107724912) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524816023593) (lf 8855446074954330406990) (lf 66524816023593) (lf 66524816023593)) (node (lf 974919) (lf 6936804525309719674918) (lf 974919) (lf 974919)) (lf 1117028513516142774)) (node (node (lf 1302559) (lf 16643981336) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1044951124644003900) (lf 4228309023) (lf 4228309023)) (node (lf 1843417) (lf 9003074060844199149628) (lf 1843417) (lf 1843417)) (lf 3162383)) (node (node (lf 101716168335525) (lf 837764092583591980) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 7010609499510527197192) (lf 1646665) (lf 1646665)) (lf 108807751488355205487820840) (lf 3227973))) (node (node (node (lf 1105927) (lf 136352529055768) (lf 1105927) (lf 1105927)) (node (lf 1080969475564863656) (lf 113263388508236) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192783) (lf 846773496498847758) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107241)) (node (node (lf 1204243) (lf 1008911880586788928) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 122606552645644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 7674728333653995716650) (lf 2023575) (lf 2023575)) (lf 16711884985)) (node (node (lf 352291) (lf 8855211861385427648542) (lf 352291) (lf 352291)) (node (lf 106115691389105) (lf 936823494652559368) (lf 106115691389105) (lf 106115691389105)) (lf 1892515) (lf 3359007)) (node (node (lf 6789194545579406164104) (lf 7822320301741961707564) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 747675606019325964) (lf 128107132035269) (lf 128107132035269)) (lf 9150666052579048063144) (lf 3424597))) (node (node (node (lf 40133852209157) (lf 1008913530458210348) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638441930803) (lf 8265006136212335362102) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 8781505941087655018510) (lf 123709085573321) (lf 123709085573321)) (lf 16174948529)) (node (node (lf 2080579607) (lf 10603446296) (lf 2080579607) (lf 2080579607)) (node (lf 1423172670715281452) (lf 950352990869733412) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16711950553) (lf 1071961176730878014) (lf 16711950553) (lf 16711950553)) (lf 1941693)) (node (node (lf 8412490009117514285188) (lf 131951999451166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 792723703497785352) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3162411)) (node (node (lf 1053944578930204834) (lf 837769590141796398) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772262603) (lf 855775192826560524) (lf 15772262603) (lf 15772262603)) (lf 15772246187) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 102266795671606) (lf 103915728511141) (lf 103915728511141)) (node (lf 129756131049668) (lf 855787287454646284) (lf 129756131049668) (lf 129756131049668)) (lf 15906480301)) (node (node (lf 5167489035) (lf 12885450816) (lf 5167489035) (lf 5167489035)) (node (lf 9076653869361651925158) (lf 8855365002464456196160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 1062946280089419812) (lf 134704738771141) (lf 134704738771141)) (lf 1117027414004498644)) (node (node (lf 1269907) (lf 113254932529176) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 116011094638652) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 9002947957855609290808) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 31338833174565) (lf 927833887449923624) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 1044931879700856840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3244349))) (node (node (node (lf 1409392645) (lf 13086605347) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 109964048269376) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 8781388847497343172622) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 131957436268750)) (node (node (lf 86871016292486) (lf 16644595832) (lf 86871016292486) (lf 86871016292486)) (node (lf 106115288719529) (lf 950349690455752712) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777875) (lf 8781587019075087368230) (lf 1777875) (lf 1777875)) (lf 13872496543863466033208)) (node (node (lf 1288063580368977934) (lf 900822184887795736) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 864796144299327646) (lf 950373883335802942) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942181) (lf 8707800055974254477374) (lf 942181) (lf 942181)) (lf 3522833)) (node (node (lf 97318121824393) (lf 102266124582956) (lf 97318121824393) (lf 97318121824393)) (node (lf 57730333745221) (lf 8707709954294892953608) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404841) (lf 3293511))) (node (node (node (lf 10134560903) (lf 819741997224189982) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158002606098) (lf 123159127523406) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843418185) (lf 1044931880103510030) (lf 62127843418185) (lf 62127843418185)) (lf 16175194345)) (node (node (lf 12013707411) (lf 954873085252239432) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 116011093688332) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 936849889374634040) (lf 5973385289) (lf 5973385289)) (lf 1007723)) (node (node (lf 1400995) (lf 918821190502826014) (lf 1400995) (lf 1400995)) (node (lf 106115557171377) (lf 6051171642093026263048) (lf 106115557171377) (lf 106115557171377)) (lf 1990851) (lf 3522847)) (node (node (lf 1400875) (lf 8855355984270085161004) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 855761998686830604) (lf 128106595131529) (lf 128106595131529)) (lf 1925227) (lf 3318163))) (node (node (node (lf 110512261111943) (lf 1597486) (lf 110512261111943) (lf 110512261111943)) (node (lf 65424767508519) (lf 9150503894947532996662) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579145) (lf 8707800029585975410702) (lf 132505178579145) (lf 132505178579145)) (lf 7852679219)) (node (node (lf 10671546515) (lf 1008893184392282136) (lf 10671546515) (lf 10671546515)) (node (lf 173726931304492) (lf 1004406082002976804) (lf 173726931304492) (lf 173726931304492)) (node (lf 1007709) (lf 1044949474571255888) (lf 1007709) (lf 1007709)) (lf 210014909153342)) (node (node (lf 30239724216359) (lf 9150404802561591132190) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042054213) (lf 7674584199774221926408) (lf 55531042054213) (lf 55531042054213)) (lf 15638241445) (lf 3391789)) (node (node (lf 1417261) (lf 900822184887795758) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 846770192460890124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722662989) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322785372643846045710) (lf 1044939574134423564) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 7584210991)) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 8265060189303468556360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070630109380) (lf 8707709969688055742500) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 974963)) (node (node (lf 10671579275) (lf 12482723864) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148527) (lf 122608701276228) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827023) (lf 8560172059089269456956) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 57728185999399) (lf 105564391079976) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 6936804508817045258248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959) (lf 3375425))) (node (node (node (lf 4630683653) (lf 548888) (lf 4630683653) (lf 4630683653)) (node (lf 106114751766697) (lf 123158187999296) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092016033906830) (lf 8560036925811680657422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946257)) (node (node (lf 113260302033030) (lf 900827140340645946) (lf 113260302033030) (lf 113260302033030)) (node (lf 136352328261800) (lf 1004403881100640264) (lf 136352328261800) (lf 136352328261800)) (node (lf 1777815) (lf 936845490925469738) (lf 1777815) (lf 1777815)) (lf 16712130793)) (node (node (lf 12819095695) (lf 927853678659469336) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 1071972723750453328) (lf 1581121) (lf 1581121)) (lf 1892581) (lf 3277077)) (node (node (lf 128104984289445) (lf 113261241024556) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135164195684672269221896) (lf 8560145008904202862600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388489) (lf 3457353))) (node (node (node (lf 11208351879) (lf 918841536971112478) (lf 11208351879) (lf 11208351879)) (node (lf 133602945163411) (lf 131955623329876) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965261) (lf 8781451897892126474254) (lf 7583965261) (lf 7583965261)) (lf 132507191877809)) (node (node (lf 1220629) (lf 1008918479804039244) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 129756532932620) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120967257) (lf 855787295105073212) (lf 8120967257) (lf 8120967257)) (lf 2056379)) (node (node (lf 10773348923201055662114) (lf 100066161770526) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953526449) (lf 6789041405042750504968) (lf 12953526449) (lf 12953526449)) (lf 7852597349) (lf 3260709)) (node (node (lf 90068884478223274941366282) (lf 12885426222) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 96766955520012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 3473761))) (node (node (node (lf 109962438189190) (lf 112163272884270) (lf 109962438189190) (lf 109962438189190)) (node (lf 105015777091763) (lf 8265006138411358617658) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670280) (lf 8781713106670514438158) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16846315699)) (node (node (lf 12282159239) (lf 11274616856) (lf 12282159239) (lf 12282159239)) (node (lf 12685107373) (lf 116010289283114) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 1062977067220303976) (lf 1007643) (lf 1007643)) (lf 2040049)) (node (node (lf 88859811084653856798556166) (lf 8855355976573503766558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 6936723444023752441864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845) (lf 3195187)) (node (node (lf 33538124898317) (lf 1116994970222805038) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 1071950177184858124) (lf 59928820162573) (lf 59928820162573)) (lf 13429720636300764741676) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1116998268757737518) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 114361021104140) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823949)) (node (node (lf 2885804043) (lf 12214362166) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091735) (lf 9150512904345811009594) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 6936723459416915230756) (lf 1990867) (lf 1990867)) (lf 1675403390463279188)) (node (node (lf 10330573028832560988180) (lf 1008900880973791256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 950363986388828202) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 8707718984583891894322) (lf 1728715) (lf 1728715)) (lf 1843393)) (node (node (lf 127005875298439) (lf 774711497971826728) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 7231889363602151653384) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3522871))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 109963645616186) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 1062977062656868364) (lf 114912858300559) (lf 114912858300559)) (lf 7449927727)) (node (node (lf 3154370575) (lf 16107044899) (lf 3154370575) (lf 3154370575)) (node (lf 31339772715033) (lf 9150512914241415659596) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 936845490657034278) (lf 974937) (lf 974937)) (lf 16712130743)) (node (node (lf 12684845205) (lf 14227767320) (lf 12684845205) (lf 12684845205)) (node (lf 4228341791) (lf 1004417078461595704) (lf 4228341791) (lf 4228341791)) (node (lf 193520556802136) (lf 8707908141265799938108) (lf 193520556802136) (lf 193520556802136)) (lf 3178765)) (node (node (lf 57728185999369) (lf 8265006128515753967656) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165191) (lf 8707691939896383438856) (lf 13893165191) (lf 13893165191)) (lf 62129454227529) (lf 3547567))) (node (node (node (lf 11074183301) (lf 112163272884248) (lf 11074183301) (lf 11074183301)) (node (lf 131953275011240) (lf 123158724870216) (lf 131953275011240) (lf 131953275011240)) (node (lf 53331750412361) (lf 8560054940210190172174) (lf 53331750412361) (lf 53331750412361)) (lf 1657386792662171728)) (node (node (lf 149538950201356) (lf 918839888039215168) (lf 149538950201356) (lf 149538950201356)) (node (lf 34638576115755) (lf 950373879711924232) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 7674674290458467172394) (lf 1826967) (lf 1826967)) (lf 136905641238713)) (node (node (lf 15033958558) (lf 92369580261406) (lf 15033958558) (lf 15033958558)) (node (lf 175926223011896) (lf 96766150148104) (lf 175926223011896) (lf 175926223011896)) (lf 1925351) (lf 3473689)) (node (node (lf 128105521225897) (lf 7527091331768779194412) (lf 128105521225897) (lf 128105521225897)) (node (lf 110514274869385) (lf 8781587002582412951560) (lf 110514274869385) (lf 110514274869385)) (lf 132506789159081) (lf 3457359))) (node (node (node (lf 1122313) (lf 878307491996762156) (lf 1122313) (lf 1122313)) (node (lf 1089973376418857106) (lf 7084387493895012302902) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858317001) (lf 7674701296663068655630) (lf 114912858317001) (lf 114912858317001)) (lf 16175145169)) (node (node (lf 14295408773) (lf 1080987068958376032) (lf 14295408773) (lf 14295408773)) (node (lf 9224218816401005428890) (lf 1004417075643023374) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 936853187909517374) (lf 14564368585) (lf 14564368585)) (lf 16846266557)) (node (node (lf 125905692598437) (lf 113260301500446) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 8781289765007005958152) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3309863)) (node (node (lf 129204227498123) (lf 15033172014) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663051) (lf 1062939679260966924) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 1008919572671741998) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697860) (lf 134152230699020) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507057627309)) (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (node (lf 135802505322675) (lf 7600977398250670227520) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 846773497975242788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712114405)) (node (node (lf 2080595987) (lf 105557411610648) (lf 2080595987) (lf 2080595987)) (node (lf 4362592315) (lf 1062965521945559082) (lf 4362592315) (lf 4362592315)) (node (lf 1663131) (lf 7674728341350577111096) (lf 1663131) (lf 1663131)) (lf 3187075)) (node (node (lf 8486322021408760414342) (lf 7527046293573482151976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 855780695350951944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810447) (lf 123157785346106) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 7010501416418004992014) (lf 113813078204559) (lf 113813078204559)) (lf 1080995317913796814)) (node (node (lf 81605370723245044522893318) (lf 16643981347) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 66524816023577) (lf 9150666047623862812768) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 8560136018197622521894) (lf 581655) (lf 581655)) (lf 2039929)) (node (node (lf 1288046537603203086) (lf 864791188308672536) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4228243487) (lf 1062965523153518652) (lf 4228243487) (lf 4228243487)) (node (lf 1843409) (lf 7674728344649111994430) (lf 1843409) (lf 1843409)) (lf 3375377)) (node (node (lf 92919941079177) (lf 864785690750468140) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 7231970428395444469768) (lf 57729259987013) (lf 57729259987013)) (lf 108807456308923179341512744) (lf 3260741))) (node (node (node (lf 2617319431) (lf 107212987285534) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 855780695753605134) (lf 6510223439) (lf 6510223439)) (lf 16175194349)) (node (node (lf 3422724115) (lf 1008911876090257472) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559987) (lf 116009885581324) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002143725928598) (lf 8781587021274110623786) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9187586568371679461560)) (node (node (lf 417827) (lf 10603577374) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 1044909887320064008) (lf 12953575601) (lf 12953575601)) (lf 1990891) (lf 3440927)) (node (node (lf 8560118009301034123428) (lf 8265042159511796252716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 765690004797243404) (lf 114912455598217) (lf 114912455598217)) (lf 8855486620552901755048) (lf 3359063))) (node (node (node (lf 2751668233) (lf 1116999921515298860) (lf 2751668233) (lf 2751668233)) (node (lf 31339772796967) (lf 7822320307239519846454) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 9002866869972572291086) (lf 132505178595529) (lf 132505178595529)) (lf 8892402629997261095088)) (node (node (lf 3691192343) (lf 819741997224149016) (lf 3691192343) (lf 3691192343)) (node (lf 1423172670715281452) (lf 116010289233956) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16711885001) (lf 936856486444400708) (lf 16711885001) (lf 16711885001)) (lf 16443613373)) (node (node (lf 1026913085091496068) (lf 136350046027806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663171) (lf 6789140484234552836104) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3195179)) (node (node (lf 1053936882281627786) (lf 864791188308672558) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 1044926379994693644) (lf 13758980235) (lf 13758980235)) (lf 9224444023324234301610) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756332400836) (lf 936852081955274764) (lf 129756332400836) (lf 129756332400836)) (lf 8855504637150434525356)) (node (node (lf 5167489029) (lf 13087801408) (lf 5167489029) (lf 5167489029)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 1071953479344177188) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 1269899) (lf 123151745138712) (lf 1269899) (lf 1269899)) (node (lf 35738356146207) (lf 122608164405308) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321741) (lf 7674701321951836094524) (lf 6510321741) (lf 6510321741)) (lf 3285391)) (node (node (lf 22542605918217) (lf 1008898681950552104) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 1071953477465128968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911047) (lf 3277117))) (node (node (node (lf 2483134469) (lf 107212987154456) (lf 2483134469) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 112163071557696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191291231262545068174) (lf 792724803412082702) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 131957436235982)) (node (node (lf 927828394254614662) (lf 954870335600754742) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136901614297257) (lf 950352988990685192) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827033) (lf 846773498377895978) (lf 1827033) (lf 1827033)) (lf 13872496543862660726840)) (node (node (lf 10671579279) (lf 1008908577555300376) (lf 10671579279) (lf 10671579279)) (node (lf 105565935583414) (lf 950373883738456132) (lf 105565935583414) (lf 105565935583414)) (node (lf 876647) (lf 8781587032269226901566) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 128104984289447) (lf 105564659515436) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 8781496930589865377800) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915977) (lf 3342663))) (node (node (node (lf 11208302727) (lf 819741998096760862) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357025861650) (lf 131955220676686) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436448841) (lf 1062946278613024782) (lf 5436448841) (lf 5436448841)) (lf 132507192074417)) (node (node (lf 10403111059) (lf 1008916280780783688) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 122608163454988) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 1044936280431722552) (lf 8120901717) (lf 8120901717)) (lf 1007675)) (node (node (lf 1466531) (lf 927828389891784734) (lf 1466531) (lf 1466531)) (node (lf 12953559217) (lf 6124958618387998687240) (lf 12953559217) (lf 12953559217)) (lf 8929278100447367282850) (lf 3178789)) (node (node (lf 32438747504683) (lf 8265096202707324796972) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013001) (lf 1044913185854963724) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939) (lf 3375457))) (node (node (node (lf 110512261111941) (lf 102259078152238) (lf 110512261111941) (lf 110512261111941)) (node (lf 34638307680295) (lf 9150593966940080570422) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 8781587005880947834894) (lf 132506252353741) (lf 132506252353741)) (lf 16577896691)) (node (node (lf 12282159251) (lf 1080950779503951896) (lf 12282159251) (lf 12282159251)) (node (lf 173727132655660) (lf 1062972118612672548) (lf 173727132655660) (lf 173727132655660)) (node (lf 761883) (lf 1062963873080770640) (lf 761883) (lf 761883)) (lf 210014909087806)) (node (node (lf 56628540203047) (lf 9150422816960100646942) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 6272640657369000624136) (lf 55531042086981) (lf 55531042086981)) (lf 16443613413) (lf 3359023)) (node (node (lf 33538124898341) (lf 927843783054671918) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 936842186350477324) (lf 1679437) (lf 1679437)) (lf 62129722466349) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 1062952877965025450) (lf 123157516910646) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12322920481182758551566) (lf 1098982770468175884) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 62129856700463)) (node (node (lf 2080497675) (lf 14228414548) (lf 2080497675) (lf 2080497675)) (node (lf 1515577) (lf 8855355999663247949896) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 7674701308757696561188) (lf 972894631594852500) (lf 972894631594852500)) (lf 974951)) (node (node (lf 12550660251) (lf 12885426200) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 116012436815952) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826975) (lf 8707746011679214305340) (lf 1826975) (lf 1826975)) (lf 3449251)) (node (node (lf 57727112241161) (lf 112161460944936) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 7010591485112017682440) (lf 13893181639) (lf 13893181639)) (lf 9076870068535266164902) (lf 3440961))) (node (node (node (lf 4630814725) (lf 1597464) (lf 4630814725) (lf 4630814725)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 8781397854696597929998) (lf 1712209) (lf 1712209)) (lf 62129856913489)) (node (node (lf 1006739465) (lf 954870335869190202) (lf 1006739465) (lf 1006739465)) (node (lf 1531963) (lf 950362884595482632) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 1062946280492073002) (lf 1728711) (lf 1728711)) (lf 16712130745)) (node (node (lf 8191210140077751713934) (lf 1008918473160097816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356260921) (lf 639585914816921608) (lf 35738356260921) (lf 35738356260921)) (lf 1925349) (lf 3293461)) (node (node (lf 101716168319113) (lf 116559775957036) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 9002866866674037407752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789388457) (lf 3391821))) (node (node (node (lf 13355835527) (lf 954870333990141982) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 136353669906516) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192777) (lf 7674674275065304383502) (lf 62128917192777) (lf 62128917192777)) (lf 132507057856689)) (node (node (lf 46730922074131) (lf 1117004868713644108) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010609527555859234970) (lf 129757338238988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288921) (lf 882808892869345340) (lf 6510288921) (lf 6510288921)) (lf 16846315707)) (node (node (lf 88255274378863047984037892) (lf 102265185058846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526449) (lf 7010402333927667777544) (lf 12953526449) (lf 12953526449)) (lf 7047258181) (lf 3309861)) (node (node (lf 90068884532266470469812234) (lf 13422362670) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 765702099425329164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3490145))) (node (node (node (lf 109962438189188) (lf 123158389325870) (lf 109962438189188) (lf 109962438189188)) (node (lf 101717107957927) (lf 7822320309438543102010) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898653896) (lf 792727002838024212) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9224480056519836713138)) (node (node (lf 819742003734659206) (lf 954855485616750616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548475) (lf 122607359049770) (lf 1548475) (lf 1548475)) (node (lf 12765696388744587329562) (lf 1071984266475061352) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 2040033)) (node (node (lf 88859811120682653817520134) (lf 9150503881753393463326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 7010510420318724866056) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813) (lf 3227955)) (node (node (lf 59927477723179) (lf 927847081589604398) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 101166881374220) (lf 59928551661581) (lf 59928551661581)) (lf 16175177963) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 90119) (lf 90119)) (node (lf 59927477723149) (lf 927853678659469358) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323595) (lf 127555160834060) (lf 130306155323595) (lf 130306155323595)) (lf 132507057823917)) (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (node (lf 135802505339063) (lf 8855446063959214129210) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 792727003911766052) (lf 1728659) (lf 1728659)) (lf 1675405039932047444)) (node (node (lf 10330573028832560988168) (lf 1080958476085461016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244535) (lf 950367284923760682) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 7674692312553558081592) (lf 2056403) (lf 2056403)) (lf 16712081633)) (node (node (lf 819747502366670982) (lf 94569274638376) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125907571875973) (lf 7674611221371986198536) (lf 125907571875973) (lf 125907571875973)) (lf 7047274567) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 112162668904506) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 1071984262045827084) (lf 114912858267791) (lf 114912858267791)) (lf 7449731119)) (node (node (lf 5301854223) (lf 16107462768) (lf 5301854223) (lf 5301854223)) (node (lf 66524279136281) (lf 8855446073854818779212) (lf 66524279136281) (lf 66524279136281)) (node (lf 729111) (lf 1044931881714122790) (lf 729111) (lf 729111)) (lf 16577880247)) (node (node (lf 1548437) (lf 15033171992) (lf 1548437) (lf 1548437)) (node (lf 34638307647519) (lf 950363987596787772) (lf 34638307647519) (lf 34638307647519)) (node (lf 193520556802128) (lf 8781695117560772362300) (lf 193520556802128) (lf 193520556802128)) (lf 3244301)) (node (node (lf 10920940896786378440712) (lf 8855364989270316662824) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 8781478916191355863048) (lf 15503777927) (lf 15503777927)) (lf 66528037642313) (lf 3178821))) (node (node (node (lf 13221666949) (lf 116561319460888) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 131954818023496) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843434569) (lf 8781415869095107444750) (lf 62127843434569) (lf 62127843434569)) (lf 1657386792662138960)) (node (node (lf 149538950201352) (lf 954870336271843392) (lf 149538950201352) (lf 149538950201352)) (node (lf 94902964506261946789871642) (lf 1004417075240370184) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 8707709972986590625834) (lf 2023623) (lf 2023623)) (lf 16712016089)) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 106115691421873) (lf 828737101985054728) (lf 106115691421873) (lf 106115691421873)) (lf 1990887) (lf 3490073)) (node (node (lf 128104984289417) (lf 7084387488397454164012) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 9002947931467330224136) (lf 114912455614601) (lf 114912455614601)) (lf 136904835670185) (lf 3539279))) (node (node (node (lf 1677795335) (lf 918828887084204067) (lf 1677795335) (lf 1677795335)) (node (lf 8929061901273685835922) (lf 8264979114614571089974) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573325) (lf 8560145012202737745934) (lf 123709085573325) (lf 123709085573325)) (lf 16175145137)) (node (node (lf 116558232961156) (lf 1117024662070427760) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 1071979316391034894) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 1044939578966605886) (lf 16711885013) (lf 16711885013)) (lf 2007277)) (node (node (lf 774711505958748292) (lf 116558836432926) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 581699) (lf 6789068426640514777096) (lf 581699) (lf 581699)) (lf 7852564549) (lf 3326247)) (node (node (lf 129205167022219) (lf 16107044910) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302231115) (lf 1071946878649925644) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 130304007577771) (lf 1080987063388209198) (lf 130304007577771) (lf 130304007577771)) (node (lf 114362968260804) (lf 936846584397053964) (lf 114362968260804) (lf 114362968260804)) (lf 15906676909)) (node (node (lf 13624500363) (lf 12885426211) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 9150503900445091135552) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 936845490522816548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712114389)) (node (node (lf 3959676955) (lf 109955994992664) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 1071972721200316458) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056347) (lf 8560226100085774745656) (lf 2056347) (lf 2056347)) (lf 3219847)) (node (node (lf 1035927981061849222) (lf 11274666024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 882802293115224072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 34637770711055) (lf 131953878499386) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 7674584203072756809742) (lf 131405532717199) (lf 131405532717199)) (lf 131957436268774)) (node (node (lf 113810124955787) (lf 16644333688) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524279021593) (lf 116007603634184) (lf 66524279021593) (lf 66524279021593)) (node (lf 974871) (lf 8707709970787567370278) (lf 974871) (lf 974871)) (lf 66528306077753)) (node (node (lf 1288063580369010710) (lf 1008906378532012056) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115691405495) (lf 1062972120223285308) (lf 106115691405495) (lf 106115691405495)) (node (lf 843877) (lf 8560172060188781084734) (lf 843877) (lf 843877)) (lf 3440913)) (node (node (lf 128104447402149) (lf 918828887084220460) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 7674692286165279014920) (lf 57729796874309) (lf 57729796874309)) (lf 108807751456828358694338600) (lf 3293509))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 11289668611578869858322) (lf 123158993305676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583965263) (lf 882802293517877262) (lf 7583965263) (lf 7583965263)) (lf 132507192107217)) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 14161412108) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 855785096081817656) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 1351843) (lf 819741997224280094) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 1062924286097981448) (lf 12953575601) (lf 12953575601)) (lf 1925315) (lf 3473695)) (node (node (lf 8560118005452542083208) (lf 7600977387255553949740) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 96766552817676) (lf 128107668906181) (lf 128107668906181)) (lf 9150666052579047833768) (lf 3424599))) (node (node (node (lf 4899151881) (lf 376867) (lf 4899151881) (lf 4899151881)) (node (lf 34638441930791) (lf 9150485880549023481910) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353743) (lf 7674728318260832927758) (lf 132506252353743) (lf 132506252353743)) (lf 1990771)) (node (node (lf 2080563207) (lf 864777994168942616) (lf 2080563207) (lf 2080563207)) (node (lf 173727132655674) (lf 122607359000612) (lf 173727132655674) (lf 173727132655674)) (node (lf 1117015867454554312) (lf 1044942877501489220) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 137455329968316)) (node (node (lf 1026915284114751620) (lf 6863008537417445982238) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 6936714436824497684488) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3244331)) (node (node (lf 8633913990596238000266) (lf 1008906378532012078) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772278987) (lf 1071947978161569804) (lf 15772278987) (lf 15772278987)) (lf 1941613) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 130304812916909) (lf 109963377180726) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 1062952873400696844) (lf 1695823) (lf 1695823)) (lf 1957999)) (node (node (lf 5167751181) (lf 13423370312) (lf 5167751181) (lf 5167751181)) (node (lf 9076626847213796245654) (lf 9150593972437638709312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 6936804524210208047140) (lf 134704738771093) (lf 134704738771093)) (lf 991351)) (node (node (lf 1532059) (lf 131948911902744) (lf 1532059) (lf 1532059)) (node (lf 4362592303) (lf 116011228856382) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 8707718990081450033212) (lf 6241820749) (lf 6241820749)) (lf 3293443)) (node (node (lf 57727112241189) (lf 1080956277062221864) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 6789203534629336137736) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3326269))) (node (node (node (lf 4630618117) (lf 286744) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 113262583201856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092566125297806) (lf 7010510423617259749390) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1974385)) (node (node (lf 113259295359110) (lf 1008906383028650038) (lf 113259295359110) (lf 113259295359110)) (node (lf 105565532897448) (lf 116010289004552) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777863) (lf 855780697632653354) (lf 1777863) (lf 1777863)) (lf 16712130805)) (node (node (lf 10671546511) (lf 918839882200645656) (lf 10671546511) (lf 10671546511)) (node (lf 105565935583390) (lf 1062965523690389572) (lf 105565935583390) (lf 105565935583390)) (node (lf 942183) (lf 8560226106682844512324) (lf 942183) (lf 942183)) (lf 3195157)) (node (node (lf 101716705222821) (lf 109962706092076) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874249) (lf 7231979435594699227144) (lf 57729796874249) (lf 57729796874249)) (lf 136904835915945) (lf 3375433))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 13355786375) (lf 13355786375)) (node (lf 102816619585683) (lf 136353267253326) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192781) (lf 1071953477867782158) (lf 62128917192781) (lf 62128917192781)) (lf 16175194321)) (node (node (lf 12013723795) (lf 1117002671837872200) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 116011630624780) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 1062950678941237304) (lf 5973385241) (lf 5973385241)) (lf 2056435)) (node (node (lf 1351717) (lf 1008893184392413214) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 6272532570977943535624) (lf 12953559217) (lf 12953559217)) (lf 1876069) (lf 3195173)) (node (node (lf 90067113590792198824411146) (lf 12214255662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 1062927584632881164) (lf 128107132035209) (lf 128107132035209)) (lf 7315742763) (lf 3408225))) (node (node (node (lf 92368171745412) (lf 107214866432046) (lf 92368171745412) (lf 92368171745412)) (node (lf 93696104730989123407855638) (lf 7527136375461634375738) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 8707908115977032499214) (lf 132506252353737) (lf 132506252353737)) (lf 16443662515)) (node (node (lf 10671546503) (lf 1116979577059786776) (lf 10671546503) (lf 10671546503)) (node (lf 12953559227) (lf 950352991003951142) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 1071971072335528016) (lf 1007691) (lf 1007691)) (lf 210014640652350)) (node (node (lf 88858040197222780681601030) (lf 7527136360068471586846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 792724803009429512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933) (lf 3457327)) (node (node (lf 24741897609229) (lf 954865381221548078) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 1044928579017981964) (lf 59928820162629) (lf 59928820162629)) (lf 13429734148749317144620) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 131953610063926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920481182758518798) (lf 1044949469739221004) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 7449960527)) (node (node (lf 3154239499) (lf 14228676692) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558569) (lf 8855446071655795523656) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070630109332) (lf 7674728330355460833316) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 974903)) (node (node (lf 12550627475) (lf 13422362648) (lf 12550627475) (lf 12550627475)) (node (lf 4228341815) (lf 129756533489772) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 8560226102284798001212) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 7231952413996934955016) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 3473729))) (node (node (node (lf 10000343173) (lf 107215269134360) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607913) (lf 136352327729216) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535523156041) (lf 792727002435371022) (lf 44535523156041) (lf 44535523156041)) (lf 62129722695761)) (node (node (lf 5435940877) (lf 1080971125435793466) (lf 5435940877) (lf 5435940877)) (node (lf 34638710399027) (lf 950363984107126792) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 1098975077511102506) (lf 2023635) (lf 2023635)) (lf 16712114409)) (node (node (lf 1581215) (lf 1117005965339246616) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 738665108095467528) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990885) (lf 3375385)) (node (node (lf 128105521160357) (lf 123156845821996) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 7674728314962298044424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835899561) (lf 3539277))) (node (node (node (lf 11208417415) (lf 1080971123556745246) (lf 11208417415) (lf 11208417415)) (node (lf 837769598262853778) (lf 131956428636256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 8781478919489890746382) (lf 6510223433) (lf 6510223433)) (lf 16175177937)) (node (node (lf 46730922074117) (lf 1117004870861127756) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227824150620029098) (lf 950352989393338382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 936852088397889596) (lf 5973286937) (lf 5973286937)) (lf 16846250171)) (node (node (lf 10773348921001831055364) (lf 105563719991326) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581241) (lf 7674485120582419595272) (lf 1581241) (lf 1581241)) (lf 7047258149) (lf 3326245)) (node (node (lf 90068884532267569981440010) (lf 13690830894) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262138234951729288) (lf 96768029392908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3514795))) (node (node (node (lf 1138699) (lf 136352529055790) (lf 1138699) (lf 1138699)) (node (lf 101717107957911) (lf 8855337977568157040698) (lf 101717107957911) (lf 101717107957911)) (node (lf 696403) (lf 846773496901500948) (lf 696403) (lf 696403)) (lf 2007157)) (node (node (lf 31337759285257) (lf 1008898681950502936) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 950357389318963242) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1071986465498316908) (lf 1827019) (lf 1827019)) (lf 2040001)) (node (node (lf 88859811120685952352403462) (lf 9150512888952648220702) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 7674593206973476683784) (lf 125907840344261) (lf 125907840344261)) (lf 15369543845) (lf 3326259)) (node (node (lf 59926403964941) (lf 954868679756480558) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 103365904662540) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057873101) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3195253) (lf 155655) (lf 155655)) (node (lf 11068532865973856059404) (lf 1008918473160097838) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 129754184122380) (lf 130305886871749) (lf 130305886871749)) (lf 16175177933)) (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (node (lf 105015642841255) (lf 9150593969139103825978) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 6936741473815424745508) (lf 1744981) (lf 1744981)) (lf 16712114419)) (node (node (lf 10330573028832560971784) (lf 376856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356244527) (lf 950373881993625642) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 8707709980683172020280) (lf 1728667) (lf 1728667)) (lf 16712081601)) (node (node (lf 1035927981128999074) (lf 6862963506918730334248) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377247941) (lf 828759097586679816) (lf 125908377247941) (lf 125908377247941)) (lf 7047274535) (lf 3211577))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 34637770743823) (lf 113262180548666) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 1071986461069115404) (lf 131405666967695) (lf 131405666967695)) (lf 132507192090831)) (node (node (lf 5301985295) (lf 16107044931) (lf 5301985295) (lf 5301985295)) (node (lf 35737953443865) (lf 9150593979034708475980) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 6936777503711955402790) (lf 679959) (lf 679959)) (lf 16577781943)) (node (node (lf 12617728148) (lf 16107044888) (lf 12617728148) (lf 12617728148)) (node (lf 4228309039) (lf 950373883201585212) (lf 4228309039) (lf 4228309039)) (node (lf 193520556769360) (lf 8781713131959281877052) (lf 193520556769360) (lf 193520556769360)) (lf 3293453)) (node (node (lf 97318121824421) (lf 11543101484) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 9002839845076273135624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642281) (lf 3195205))) (node (node (node (lf 13221798021) (lf 123158389325848) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685160) (lf 136352864600136) (lf 131954281685160) (lf 131954281685160)) (node (lf 5436465225) (lf 828759097989333006) (lf 5436465225) (lf 5436465225)) (lf 1657386792527921232)) (node (node (lf 149538950184968) (lf 1008911876090232867) (lf 149538950184968) (lf 149538950184968)) (node (lf 94905178124558541550665770) (lf 1062965519663857672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 8707718980185845383210) (lf 1630359) (lf 1630359)) (lf 16712016057)) (node (node (lf 319523) (lf 7084324430306089467934) (lf 319523) (lf 319523)) (node (lf 12953575613) (lf 855758700151930888) (lf 12953575613) (lf 12953575613)) (lf 1892547) (lf 3522841)) (node (node (lf 128105521160329) (lf 7527136367765052981292) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013061) (lf 738668406630367244) (lf 119311039013061) (lf 119311039013061)) (lf 9150666052579048063176) (lf 3391829))) (node (node (node (lf 2751537159) (lf 918828892922937388) (lf 2751537159) (lf 2751537159)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 8707718964792682594318) (lf 132505178595533) (lf 132505178595533)) (lf 132506789224625)) (node (node (lf 1237015) (lf 86864505847832) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 950352989795991572) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 1062953977476120638) (lf 15101272265) (lf 15101272265)) (lf 2007229)) (node (node (lf 1026915284316102818) (lf 123155906297886) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3424553)) (node (node (lf 837764100167843978) (lf 16643981358) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 96768163627020) (lf 13893214411) (lf 13893214411)) (lf 16846250155) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 1117015860944044078) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756332400842) (lf 846777889042399244) (lf 129756332400842) (lf 129756332400842)) (lf 130307497500845)) (node (node (lf 909820593553129611) (lf 12886237248) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7010591510958326464662) (lf 8265069192104676802624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 1044931881579905060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861)) (node (node (lf 1302683) (lf 112155286683672) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 1098994318964588586) (lf 35738356211743) (lf 35738356211743)) (node (lf 1126021966727823514) (lf 8781587028970692018232) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3227907)) (node (node (lf 1384489) (lf 864783491727212584) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 936845488643768328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 3178813))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585063) (lf 136351925076026) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532684431) (lf 8560027918612425900046) (lf 131405532684431) (lf 131405532684431)) (lf 1080995317913796814)) (node (node (lf 113810124955783) (lf 16643981379) (lf 113810124955783) (lf 113810124955783)) (node (lf 11511308769138242404392) (lf 122604673400840) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12618104419557378146326) (lf 7674728331454972461094) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 13872496543863466164312)) (node (node (lf 1288063580369010702) (lf 864793387331960856) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105015911309471) (lf 1071972722408276028) (lf 105015911309471) (lf 105015911309471)) (node (lf 876645) (lf 8560226103384309628990) (lf 876645) (lf 876645)) (lf 3457297)) (node (node (lf 101716705222823) (lf 100067101294636) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535120437257) (lf 8560136001704948105224) (lf 44535120437257) (lf 44535120437257)) (lf 132506789404873) (lf 3342661))) (node (node (node (lf 9597689991) (lf 13087522846) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357227327522) (lf 136353133035596) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750395977) (lf 936845489046421518) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107185)) (node (node (lf 10403094675) (lf 927851487487967304) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 14966718476) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288981) (lf 882806693846089784) (lf 6510288981) (lf 6510288981)) (lf 1007731)) (node (node (lf 1368227) (lf 837756396002197534) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 1071931485486940168) (lf 1581247) (lf 1581247)) (lf 1925283) (lf 3490079)) (node (node (lf 8560118009301034123400) (lf 7822338316140471222316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 828740400519954444) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052578913616040) (lf 3391835))) (node (node (node (lf 79791760605869319544422404) (lf 1335342) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339772698647) (lf 8265060179407863906358) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 8560226076996030562318) (lf 123709085556937) (lf 123709085556937)) (lf 8255348851)) (node (node (lf 3691241495) (lf 927828389891653656) (lf 3691241495) (lf 3691241495)) (node (lf 1423172670715281452) (lf 950362886474530852) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761931) (lf 1098986073030033476) (lf 761931) (lf 761931)) (lf 210014909153390)) (node (node (lf 1368103) (lf 8264961087021922041886) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7010501413119470108680) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3309867)) (node (node (lf 1053944578863022218) (lf 864793387331960878) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 96768432095244) (lf 13893197963) (lf 13893197963)) (lf 62129722712141) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 846773498580123812) (lf 112162400469046) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12322920481182758551622) (lf 936853181466918924) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7584211023)) (node (node (lf 9887797121270128132100) (lf 13691805772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651826838) (lf 7822338331533634011208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 7674674287159932289060) (lf 134704470204565) (lf 134704470204565)) (lf 8121147447)) (node (node (lf 10671579283) (lf 12214255640) (lf 10671579283) (lf 10671579283)) (node (lf 4362592287) (lf 116011631509572) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 7674728343549600366652) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 31338833174537) (lf 102265856147496) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 7674647250169005228040) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3350935))) (node (node (node (lf 2483200005) (lf 1335320) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 116561118134336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125265038) (lf 7674593210272011567118) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946281)) (node (node (lf 113260302033034) (lf 1008913531129298998) (lf 113260302033034) (lf 113260302033034)) (node (lf 136352328261814) (lf 950360685572194312) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023641) (lf 882802295396925482) (lf 2023641) (lf 2023641)) (lf 136905775554793)) (node (node (lf 12819095703) (lf 1116998268757737496) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550622) (lf 1062965524495695952) (lf 105565935550622) (lf 105565935550622)) (node (lf 106994141370981130044981282) (lf 8781695128555888640080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227925)) (node (node (lf 97318121808009) (lf 112161729380396) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 10134610055) (lf 918823944785068062) (lf 10134610055) (lf 10134610055)) (node (lf 133603213631667) (lf 123159530176596) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223437) (lf 7674647253467540111374) (lf 6510223437) (lf 6510223437)) (lf 16175194289)) (node (node (lf 12013756563) (lf 927853686511222860) (lf 12013756563) (lf 12013756563)) (node (lf 138001528610987) (lf 116012436029452) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 1071957878195994680) (lf 6510288969) (lf 6510288969)) (lf 2056427)) (node (node (lf 10773096719422698307588) (lf 1116979577059917854) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1581245) (lf 792711608869699592) (lf 1581245) (lf 1581245)) (lf 7315726437) (lf 3227941)) (node (node (lf 90068884532267570048622626) (lf 12482723886) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262142083443769540) (lf 1071934784021839884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491) (lf 3440993))) (node (node (node (lf 109960357789828) (lf 109964249595950) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 7600923351756606799930) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898670284) (lf 8781695092272004923406) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577880243)) (node (node (lf 12282224791) (lf 92362064068632) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 950362886608748582) (lf 12685107373) (lf 12685107373)) (node (lf 614427) (lf 1098992670099800144) (lf 614427) (lf 614427)) (lf 1720442135784570942)) (node (node (lf 88859811120685952419553314) (lf 7600977379558972555294) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 6789149491433807593480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676901) (lf 3162419)) (node (node (lf 59926403964965) (lf 1008908577555300398) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1062942977795899404) (lf 44535388872717) (lf 44535388872717)) (lf 110016382146554406048989228) (lf 3309933)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025444) (lf 136351656640566) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12322920480632667160590) (lf 1062963868517138444) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7449960495)) (node (node (lf 2080497671) (lf 15033720928) (lf 2080497671) (lf 2080497671)) (node (lf 35737953558553) (lf 8265069198701746569292) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098995421161226388) (lf 8781587017975575740452) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712130803)) (node (node (lf 12550627467) (lf 13690830872) (lf 12550627467) (lf 12550627467)) (node (lf 34638576082975) (lf 129757338796140) (lf 34638576082975) (lf 34638576082975)) (node (lf 1585320401323098192) (lf 8707800054874742849596) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178761)) (node (node (lf 57728185999397) (lf 131952670539816) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 7674674271766769500168) (lf 13490512007) (lf 13490512007)) (lf 66528037642343) (lf 3506497))) (node (node (node (lf 11074084997) (lf 109964249595928) (lf 11074084997) (lf 11074084997)) (node (lf 105564995944616) (lf 113263120072776) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750412365) (lf 7010528438015769264142) (lf 53331750412365) (lf 53331750412365)) (lf 1657386792662171752)) (node (node (lf 5435940873) (lf 1116994970222805027) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399019) (lf 950367282642059272) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 8560090984400371990570) (lf 1728663) (lf 1728663)) (lf 16712114393)) (node (node (lf 1843359) (lf 1080987063388209176) (lf 1843359) (lf 1843359)) (node (lf 175926223028284) (lf 747672307484426248) (lf 175926223028284) (lf 175926223028284)) (lf 1876163) (lf 3408153)) (node (node (lf 128104447385737) (lf 131952938975276) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 8560226073697495678984) (lf 114912455614661) (lf 114912455614661)) (lf 128108474212521) (lf 3359055))) (node (node (node (lf 13356032135) (lf 1116999920575774750) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 136354475212896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965257) (lf 7674692289463813898254) (lf 7583965257) (lf 7583965257)) (lf 16175177905)) (node (node (lf 1243039678052057092) (lf 1008922877850550356) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227824150620029082) (lf 116010289053710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 1062952877964492860) (lf 8120901657) (lf 8120901657)) (lf 2056437)) (node (node (lf 10773348923200854310916) (lf 109961766567966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581233) (lf 8559928836122088685576) (lf 1581233) (lf 1581233)) (lf 7852630117) (lf 3162407)) (node (node (lf 102815948431499) (lf 13825065006) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 846766893925957644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 3539297))) (node (node (node (lf 1006739467) (lf 12214255651) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669491) (lf 9150485882748046737466) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 8707709960891962720276) (lf 1745107) (lf 1745107)) (lf 66528306045013)) (node (node (lf 10330428896601853558792) (lf 11543085080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581245) (lf 950360687853895722) (lf 1581245) (lf 1581245)) (node (lf 2056415) (lf 7674674294856513683506) (lf 2056415) (lf 2056415)) (lf 1974497)) (node (node (lf 100616656707719) (lf 9150593953745941037086) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 792727002032717832) (lf 112713432342661) (lf 112713432342661)) (lf 9003074085041038983332) (lf 3359031)) (node (node (lf 33538124849165) (lf 1008911876090232878) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 104465416306700) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057873069) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p25156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f3438d8829093e19bc4dd85f31781371e1b380470afa0e3a337c7e10c6a161c2ac81470aee184c2e885370cde1bc26e2c80916ce0fcc6e28bbd06c600e41bc4dc58e66270c5cf826d176e20245618367008e15f41c8849d09ca138431a834d0e1135e62438489177a201e1b380470afa0e4239ac73313862e7c356855910122d9c0a687eb0e1a201c39a86848fd3197c122424390122d9c399814d04861cd6244873484872df4399814d04861cd65de80471af1090e12181b9177e161c39989c3173e1ab42ac818f028e20245b380391b8a18d42d487e90fd61c2c386875f0e6a0f8400380de9b8b090c0dc8bbf0e66270c5cf86ad0ab2063c6e287870e1a201c3424dc5973e0abc19c82448fdb201434242438e66270c5cf8867177a15946e28bbf0d5a2e7c0cc8587048618d42d487ed0e261e241578339047d37163998db5829a15c40b347a596922ef45618bc108260fec102849f139d1e1640e87688d03051c4048b670e66270c5cf80cb0ce209ac12887770e161e94402878510ce2ef41b185650072122434083770d561ab41d48bbf0cca17323c2c73313862e7c13581470ce220245b380cb04a21ddc38587e90f0a063c0dc8bbf0ab21ab42c382af0b520ce431a824490131ccc0a6804310122f042bb816c9b531d8440f877890132d242f680430e66270c0a68db5170a05b40b288090a7a15c42be857b034e08145de8413175a0fec6d48bc5173e2efc3568a4f16fa2e5c1358a170d460a5425c86ca9b83062400a81ea9b6b07f4404c5ed00861ccc0a6816d0afa1ea65de83fb082626da399c14d03e2084c108820917822eb45a48b850baa02046da87a9177a15f40b5818f034e06d40dc8b7d173e2efc2c3873316ce37144048da71b8120262ab8367090e125c5e286ad0d0a201c404870d0e221fac3fa85ad0bf20ea41f9838e9b830d9c6e083929b8b052406480d1172e0b0413581db0eda20443bd824c9b8300941f5840e9b4f005c0724733977e155c1b385d516922eb40f880d900621ccc6d38b971b820fcc1c7839309c60f7c1cf8dc39ae6049a6e0c675010217540a480970e461c2c3b481db0576098c06b81269b4f2d9c01880810baa07c45618da71b7f17e46dec0970fee1c9e3e887269b4f0d9c1f9838f07263696271849c8e6700c41b3808102920b0406581db0ed21c2c3918733012e037c1f9848707251ea65a4803504262f041fd856106c608445d68209170a36d404085d5029207c40a68da502d614f42bd8bc50bf21fcc3fa870b0e221da43d481db06f20aec1608489172e369c5b34da5969200d41098bc107f608441048b85010207c40a6818f034e06e45be8bbf0b0e36f43858da49b7b2f045a4856106c602042ea8149175a1d7c3b487e11b3a07640ed853716ba088415d82c10cda2edc5cb8263002e36ee00e8db9827202c26dac0810baa05240f8814d0022009c0238043177a2d9c1b1856107f6025c39187250e161c443b487a903b60de415d82c109122e5c5e28db38cea098a4e1c1b5029a219c5de89c3138e059a4e6c1e71709271e0218b671692009c0078363029a14ec2aa85770af62f045e283fb09120de43d487110e4a07ac5c2808103fa025a4e1c1b5131705340b24867829a011c2be816890cb0d2c12241e5935a219c1128231170a2d740f2808703cd07962f28bc30bbe2f042f485d1158a07944d68db3138e2df41178b8f176e0b4c5cb8865138636d402d862508622732432c86504d605c45cf898b036a070c5b88bbf0ac618dc2fb81591b6f1fd44e8c8110ead271e2f285e9135a36cc0f28bc30bbe2f042a1886700b206340c48db7176e2e3c0d98bbf0c6e274411e8315138d36de02c8db5865e02c26d9cbc3158a10d431289cc9b63158c01b815e9b5f17a404681ec9b5b19d416782629b570b3c5d64da9859e369e06882629b4b1c8c04b4da396ba2f0c0438da18bca07aa6cfc2cb04ba097c008853d02d936760a4804d044605e26cdc72b017320943a440b7816e005405c4d998cea1a426cbc153022204541314d95925201b45234b938096161c0bc4b7f96fe2e2c1148b929b27044c046850e9b2302242874d8f810e177c0f747b98682205440b879a8b9f200c3dc45cd8b9e14e42e64d8d8cd2091a6c5c51708fe13842654d638a32358a6c4c3cd0782132a6c3c5e50c5d361616982650a9607ba6c1c5e703d536066bb862a9aff1b7436d85528233045c09d811900490f862c3817a87b70f8425a83da9afb0d9c24b8579072535ee0a68d798afa05b2477c0a311dd35de2f185e10a1d35d61f6850f0bc210e2477c8e7014e23ba6b9c111022600926b8c7d51adf20843e34d6d8232023a6b5c3ef087135a62738469073635846b283df07da162c2e1862c9acf12b43784d658a2e11a46b1c39b086d35861cd851708d210ca6afc6d90dd935761f3840a8c6717940f746318c66150c3184d5b821a1b4c0978d598de2355e3a787dd10590b760f381eb022a179c2f4850e85a30b4404581ec85b70b7428682da822f03c408b813a9aab180430685529aa722c445685529aa3137c15286b09a9f18ec31c8d229a9b133c28885229a97144c22b85249a9324a451e829f143d351e077812c9a8b11846a1c4db0a4d350628984570a3f136c28f4d3f808605b269ec14904520afc0eb4d3b81a2098269cc14502b5) (q (ReplayFast.packedGroup 6 0x37f633789a69bdf05945b880d116ce00dc12c801705762e3c0a98ddb059e0b2c5c28bb71bd21c6e0b28b71028a057c3a9881d0ed21c6c5e08215134d0f365618ac5090e12245de8575079937a61108b7d035e0612404c5d5010209cc3c281d88dc7070c36182b884b32e3c1ad825887c32d745c28809178509666fe827b16fa09e45db82670dc62e3c0a9816516e2051412c82631b662f142b383e10e23375c0af43e18a9605945b881450ea620743af8de9177e161c0ca83e102ee01341108b5d0e222e126f4c5450a7a070c3328de884b337f413d8b7d04f22edc13f827d04ce1b8c0b28b71028a004401180c901ae034412c8b67006e37fc5e28def1c02121c06f87390ff61d640af8ddb024d380636086909bdf05945b881450a7615542b6815f177e1d4c2c38195103a1d7c6f74dff82ca2dc401b81450ace057c3a987570eb2207440887fb0ebe1c9439c80df090e12245de83930a7615bc5df8587032a37be6f7817704422e121c9c16516e205145618ac507260e441f98d89177e06541f08005012e2d226fec6e3171e054c0b28b71028a097c12e853d0aa219d400880c901a22f145b38567006e057c3aa8759103e1fec3f5873901be121c2448bbd056e0ad41c886ab031e070c0d783a9177e2df46fdc5870b591b8e0b28b7102a61b8c6fccb851bef07d45a44df586462572371c1f102ca2dc4168cac3158a36bc6f98bad1692080c5e085df0dc60b442874df382ca2dc40ff8b4883af088415f81d703aa14cc002817c9be316342a94def82a605945b8814503de0074043826516ba099c026817a8d6f18dc35b4dad8c6e36b26f6c39f004937ae04080969bd31b1c2e44de786c612241bb4de58eda378e408875702bd37860a9801704c1377e0a985430a96063400b82649bbb2f0c5db8d3d8bae34f26edc16516e21c4e2b38bc502ca2dc42b187129bb305945b8814502ae05945b88dd780662d223bdc1450ace0562388c08703dd1ade2e985f48a632ef41e6c407072509ce040816516e22edc0a2827303b207542ea82bf17822eb410a8b8e84e71d4c0b28b7100662edc0a28ac3158a1db4388877b0d6e2df40af81570a6215542b185670aba15a40c7819117822f145df8bbd171e2e7c361865b042a17342e48bad07820f342a285490b1a0afc2658dd7172e09cc1274dd784fa03541304dd58c6a17226bec4e309951ade3a9816516e200cc5db8dd5177e35f45cb818b8b22053c0b28b71028a2b0c562815f02ae15542b185670ad2063c5e08bc5177a19d41b385530bfe17242e586b71b120a3402e818a9afb37545df8591029e1d4c0b28b7100660514161815f02ae14c42aa85630ace15a40c7824f04a62f045e28bbd04ce09a4065818b173e2d9c00686c31afa182c2e44dd58ea605945b880331ba705142ae815e901f01146be416582ca2e3a38cc719101d047608f811d004937460a4875f0ed205e400281d89b9f152c31646518b1619443164dcd828e09ac1274dcb90221e426e4c087016137162f3850e9a7f053469f4407880e143a3bbc81d0eed1d1e082871d8e3a1d1a6e0c509081d367e1f98d9e9b5b174c2c18dac82d705340b54dad8bea1f8629b87f3103a1f820b5c57102d536ae2bb8da3829a05aa6cfc487091235e61c98bbc9583016c26549cd86ce0e4a4e3c58b0b91270e3fd880a935b104c1fd89ac936f2ef420983fb13b921e602c81889013021c31948058b222efa3fcc57b02cf05340b347e981a236ca3f3c7190ff11f3640e875e8f571e140ed47a9829a011c2be816a8f4b14dc38c87e68ef336ac5c2471b8baa075a2eec5db0bba143a0c1c553004a060c38d473396922f041b38bbd08260fec43c471b8aa6009435380f9052d1c3600e81df04c505b60a6857b0cea05b4008826083cb1d8440f876a82cb07940d38164859b069c0a682cd02d214e429d8dc0859b003400781890a8607aa0b2c73310ce2ef40a68167138e0592137cbc1170a090e2ef81ea83cb20245b3873313862e7c0a68b7d028e090c5e2857b04de2edc13681e5175a059c0b6818f0372003c0088bbf1692161c166866f02ee1d84386876b0ef21c6c5c287351b5a2e5a39ac0cb04991c6e04081dd0baa1c4e3758bc08cdf08843378b84859b0aec6d98b97058627320f2c73316fa0b345c28243178a07943998243178a15ec385c14d001e05b20f2c14d0af607ac2ef81e48d03045416f466f845e08b46d142cd8e66270c5cf826f176e0cec5be814704420afc5a4808103f20ba40ea82718f0a1e3a137c243178a1ccc1378bc104e22eb41668b8503f619bc02387a9169119be1218bc50af61ccc1d5c14d02d90b361218bc504de09c45d6857b16fa1ccc0a681e582da2f040a6800f008e07ac5a48bbd082617941fd820503ca2f0a138cbc10af61ccc0a6816d001e011c5a48bbd08260fec4db81fd170a0b340f3426f8e660eaa121cb7d10122d9c39989c3173e19f43408b970486099c1368bb704e22eb41378bbf0372219c5de84890f4a196c1a6824087631e1439143ab869a1fa2137c73313862e7c0cc85870d5a15644048b670e6a16b41d48d790d0a2014385826e84e305346cf426f8e66270c5cf86ad0ab220245b381990b0e1cd42d683a91af21a1440587130f5616a4138826f04da19f45608ac31b8a371c5de836300720ec41d58379095e) (ReplayFast.packedGroup 6 0x51413945f582fa2e7c0b28b7103162eb40018b7d04162e140f88145031e067c5df859102be09ce5db82bf03aa1da440e82731691062e1058b8503e205945b88145042a2f045a485630baa00cc6f281d88007082c5c281f102fa2e7c0b28b710322062c0018b5d0447013411181450bea05e4296853302b21cec1bc45f5828a1d7c3b0881d103e1d4c3b581590a5e0de20c5c16516e206440f88145176e088413680df175a075c40e87531bb1037e0f8816516e2051410a8bc110122d22001c17d02ca17d41058b8500062f0c008816f0315000e0be8b9f02ca2dc40c881f1028a175c112858904b205dc40e87610ea6207c3b581d90006037a2fac34b04ce17d20c5c651039a062a2fac139066d176e044842b0162174602b84ca879b1fec3c9401180222d221c9c13906690de6041822303b1096611285891ba1062e32b834d048d057e0a98287030d00462e8820b170a07c40b28b71028a00cc0408011178208542ec8bad1786037c3a9881d0ed2076c0ec8d3d057608945db8b7d050e377a06fc1f102fa2e7c0b28b71028a057c0ab855d03222efc0c58b7c819304e4198401182ca082c2f6821d16e2158c019854b03e2054c0a28011090e0bdc13180c901a22d9c2ed80de802305941058b710ac62e1404080330ba215342a5853b03e2054c0a28259072600440af8753103a1da40ed82bb04c50ba6351825b89d61714365425982ca2dc42b180331ba5082e0f88153041608345d68bc11692096412d8b6706f20ba412f439387e60fec6bc437982ca2dc40a285630066057c3ac87fb10161d5c408872502a614f42a585510cda19d40f78bc5001e01f43418d9f012d0ba60a9870d1692082c0f8820d1782054c0f786330a76150c2a685d1178605945b881450ac600cc0be8b9f175a057c3ac87fb10161d5c40887910fea2b0c56282f30bf217d435b833b07e60fec31a8bbf176e2ef4144828b1b120e2c2e384870d561af43428bc484ff054c14382651b0a151400a818c84f305140c8822f02ed096e06881f104162eb41068bc1169209640b28b71028a158c019815f0eb21fec405815304c636cc2a5866d178a1a0c24380e5001e07ba12cc16516e205142b1803302fa2e7c0af875710221e4415d82d3176e0cec174422d810e07aa0becb8f06b60f3412c8b8f02fa09bc5d682bb1bfe05945b88b67006e05140af87370ace2efc3718bc482fb0f345d6825b04f62df413c8bb704ce2e3c0b28b71028a05f411681f1041a2e145a4822103ae207413941d78ebe1da40eb422d82a6096c13d8b7d04f209641378dfd176d05f61e68bad04b609ec5be8279176e096412a826702a605945b881451782080438d8753103a1d7c3b481d716922e1416c817d0cde08b44d68bbc845b01143bc80e482fb05945b8815304b2096c13e827904aa09ec5be83cd17821c6c3a9881d0ebe2d24019814504ce2eb41008769176e075c5c2875b0fa21eb42b1827f15862b140ef817d045a2d741c9848706f22ef41b3804509262b04012439382ca2dc40a2825b04ce0f345d682010e361d4c40e876904f62df413c8bb70ebe075c5c2825903be054c5c7825516921d5c40887250fea0e4c1fd8bbd06ce01146d38024872705945b88033028a025c002839302f6063c0ca82470cca2efa1c9c16516e2158c29985870bee2efc31a87aa82fb05945b8814504b6099c1e68bad1782080438d8753103a1da413d8b7d04f22edc3af81d7170a09640ef82d902a609f412a8b4900661d6c3e887ad0eae2044392827f0e66375c4db816516e20514022802500920e4c0be856f0b0e2efa6ebc16516e200cc5e08563090e0de45de8779892e1bb238dc16516e2375c1e68bad02ca2dc410085630a610de61b183fb06f10f3612d827b04f2096415d8b8f1bb60b3c5c283cd169205945b88bb716fa0884019871a879b0964137cdef1691096e12c816516e209bc5e0825b040207dc3bc425b82ca2dc412d8de9178a159c12c82bb171e054c5a48033079a2eb416782cb170a2edc6f1871a879b05945b88b490066096c6f48bc50ace096415d814507991cee3c2875284df096439d811504dd37a60a9867504c1378e11382211bd22d7402c8b7c8e77096c0a9867904c109be12c8b8f02a605945b88ac3158a09bc1f98407177a2d242b4803b0e7637bc6f14df98fa21eb26f7c16516e207d40ff87789bc705945b88dd3828a025c6f187248e7701f40408b85041a090a137c25905762e3c0b28b7104de07c410a820d175a0b845a4834900661cec6e98bbf1bfe1cda6e9cb8f0f57070c123473b841a2e145a4808102ca2dc401981f1028a196c3278bbf17861cdc2eb87ab0ea51ce63e687528e6f05946e98b708a6305140af43cd9bfe057a137c25b171e054c130853d0a96197c309425b84b205945b8801d04b609bc5d682cf1bf109be0f8815302ca2dc40f9820104dd096e0b28b7101a22d9c01b825904b6035c064802300220aec5c78153028a2b0c5628def175a38045e083cd178a15cc36c82f10f2220443ab873702be037c2b484870a61176e39d815f0fa21d6a1e6c16516e200dc0a2856702be1d5c3ac88110ff61e4439c80df05d2121c24483cd06722ef42ed82b7056a15d41c8855309d6070c701c39d07bd380606881651bde2eb45b3825905762dc40a28db11bff1d5c408879105e1))) (q (q (ReplayFast.packedGroup 6 0x4c4412874f0fa61f74291882d09e21bc25dfc51b01ee046c09d4b7d87ce143a3a4c749104604b45b3c4f90de10a46081817d0d610a3e14784c90521218e43186ae969335640964ac58d2a0c2c3894ac1825a0d361a68340938b0d1419f481388fe36923c6c8210f191dfe412877e8f971cdc40944af904a1f2c25749b78e7e0d024d6c2fb05bd1ca627c87288f431e8c3d049ab90561f0e40187c2931301b408249878e76148a4c1c32b0ed5251e241850e90cb121423f80e490c712a41dd47db80da04023c1c7990f3e20943ee87490fb61e0c096481d8e3603a440cc7df025a1d463d187508f03205c3c0480b820620263eb8741902e1d02402c6a10d3e154a3fac7990f3e20943ee87490fb604b42798522868b0d1441147698ed21d223f4c47f09391f261bd84988f8f11fc24c47ad8fba1f6a3c9c0d104b91ade07486b680f70e7c265407980f2003403d4787853e0d023c1c4a50a451de63f585ac8ed718643794769904a1f4a3afc5230fa620943a488230b311d5e3d187828e8b353419e873f8fb61f743cf473b8fa61cde41288228e671a7418886f08e531a7419486f08e37136c29147138de2208c412879906791c463ea85228dc70e6c1ef46b786120434096466f902e1f22336c47d099e123c6b88d4c8beb1f1c410873e8b33359c09644158d0e1a2c2a943e18fba1d3a1aac7db0fba20621a6c749068b20943cc415b8076056a168c4e3093509fe1bd849a84f30aac26f810484df0fbc6b042598b32165c26542278bca18b20ebc54b0a9e035c131417d90321f743a2415f8ad6172206fc56d0b91000e0018b8e810709b42c48278800705945b88b490066075c0418003028a037c15d82d31bde2e140ab80810ea620743b481db0baa175c5e0826f1785037e06f8bad1be6075c6ec8753103a1d7c0be815f170905f60eb80830006054c0b28b71028a079c0f4801d010e152c2f2826504fe2d745e1826716fa08c4026817482bf020c1a681d701be2eb46f98dd90ea620743b4816516e205140af86571786175c12c801116fa2d7414380c882bf020c1a682268247165431640df82ca2dc45a4803303ae020c001817d02a605145618ac502be03440c5825d04c62f14143854b0cf2048c2b38b7d0a1e05746d78753170a20740fa898501be07343288bc282bf020c1a2816516e22d240a28b670dd22f041018db10eaa207c3f5815f044d022e045850e82bf075c3328bbf02be0b42137c64f10c9082e2c581cc83af020c0be8b9f02ca2dc40c8819f16fa082c5df4083810609bc0eb43199b961d5a0ebc35f03ad0b3e27584ca842b199412041d783ae2e145db8003134e08a45e186570489075e0418bb7000605f45cf82cf175a0cec4d94083976e000c0be8b9f02a60594562808303ae073410a8bad067637cc1af89c510c60afc5c281e903ce26ac6ef8015001e021c18f828d0232251a10acbb7000608544d389b1060e0d544d942d182ca2dc42ae86350cae16a42c18bc2844f000c1224215842a089a115c5df03d1075e0c7800302fa2e7c0a981b316fa09b433781d7175a05945b8822b0dd20c62115c15302ca2dc40a2822b0ea620743af876902ee05d42998589000a01340ec83e0845705945b881450e2605620ebc153000619bc0be8b9f04da05945b881451be637643a9881d0ebe075c0bb8b850b122f0c2f281e881072edc1688083175a0d7c115408382fa2e7c0b28b71033e2efc041822685d7365c28742d1976e000c0b28b7105a22e141758bad1bee000c4c3835306162622175cdf3057e261a168cbb70006054c0b28b7105a20baa18ccb4904062f02175c00302a6260c0f381e90cde00542a1818916f908ae0be8b9f0676000c0a98df3138a0afc5c2816516e226240c881e916fa150c11542278dd22f02041c16516e2158c001817d173e054c0a2818f03222df42c8827316ba08541158b850baa020c11381d90eda20443ab87108457079c00a8188842b05945b882031691057e0be815f173d082e0a982870b2206cc0c3418b82a61fa206fc5d704b102ae2ec821c8023175c115808303b1000e0f8815304162e140018b7d002201640558bad063208e406f8415031902ae055820b170a062c0408b4881bf02ac0018b7d04162e140be8b9f050e2edc06f8bad06762762055c15300062df40088059042a082c5c281f102fa2e7c0558bad1bb21d5c4088791082a06341438bb706760afc175441580b20c6410a8dd90ea620743b48545030216545e185d71a7a2edc6dd815302ca2dc40a282650576076c03e8db8863308546ec8753103a1da40a98189030a16541438ddc84e716440d98878842b05f45cf815302ca2dc40c7819f100a0622055c20b170a2d24040816516e200cc10a8bc10baa158c0018b7d002207c40a9814502b61d4c3aa881d103e1da43c381db01562edc18c8229060e2f0c2ca887903662efc0be8b9f055e057e35686e7178902ae1058b85042a2f042ea81f102ca2dc40a28b4901021da40ed82bb00062df41438345066500460018b7d0022082c5c28b5d0156089c1158bb7178616540af823b0c5902ae1058b850106000c5be801103e2054c0b28b71028a062c5d685f504e60a1c6ec8753103a1da439481d903aa17542eb82bb17822f0c32785950c5e057c0c68415047201240558129066109ce0f8816516e2) (ReplayFast.packedGroup 6 0x208e41187d29d4b181c2054ea38fae35322e0c4eb0b820f5a742c32b0c323a146ef4ea1801e01da74fc06b01893a7630c86f49d3718643224e99810e009274bc07100493a5636983210de1351e1568d469d271ca43e94e9180822732747c36b0a1d3a36052841c9d171f7c39880c49d130cac73f4e878a221482480c9b302822402742cd570de93a0e05180c48ed70c843b54e8181b2049a192c3251cff028c09841a5855a169c03581a49cfb143c1708e7b8bd202340f54e77863e04ba480c9bd120239dc47f475f821a0c8c369875e9cf31a543584e7793661bf44e08e77136604f44a24e7781d21a543a789a69ceb16dc2df85529c9b003c6e141098256042409349d3821a3932481c169001a0622480c9031202136c4e9490389aa133c481451f80d6147a3d7c7af0eb939ce2ba838e863703bc18d4e718af20e2a737c3eb082139b63d685229cd713141ef4e69873610c2733c7ad0a493996285840e9cc715e41c84e61814a04ba72fc511099e113c1b78e1e9cbb0e442ba840e9c9339243764d5d88ce35723f0c7e10bf1396e12b867a9cb316f42a94e578afa273272ac43f1049394e1cd84769ca316743234e4f8a121bb271ec0d91c7939361918dde9c9719e469d4e019c0220aa3a5c7410e9538f626e867d093e0db41de8e3d0771392628484109c8f0604353859a9c8b17142de838e8637043418d4e438f861d3203dc05700f5390625686b08f4713d4377472981721cdc39487a29c7f154c1f68627086138063e1841a9b431a543774d5981460cac6ac81308f83021c6d0474b8e961f047004e3d89561ab40824e3b89ca127434680d90f8e04041b68e3989560ee271bc5ed0c8538d63698e338d2a1bc2718cd77085a0fc26e5c2a51b9538be30d80a718e538b61f5840c9c5703ac15281049c5316a43d887ea9c4f01041c648638b4a218a712c3e90a1d03ce07c80f29c471bd441683e102611c462468d6f0e21388620e89ab0de5387e2468d6f0faa148270ec0f10049386e2bc838e9c330f9c218431b8da60c6c5a44e178aba34e26b8c5211ae2123a70ac1c503821b2a709c9d102ad14de38a85369c2315bc1c74d7b808e35ea707c7410fae149a6bac0b91ab71f4c2934b938db226b2412c3e5082d2086365836d0b3a0eda40fc045071d205e30c83270de92056202850e902315bc1c548038d461b2a3fdc39b07ad147e151851e8fe300f4020849a8fcb03e43f1c055099503ce07980248233146c08c42dd82a20b720b8c69d02e119b6288866c8fa314646ba47358646356a0adc56902b508ae0a8822a86f3051c1bc470d803e1c320a5c14b0e691f3e0cd8b9282eb051c0ba425182960942127c14b049d094e0a58252849b052c1264179828e05e20bbc14702ed07660a481d883ab05240ea41db8292076a0eec14903b90dd61b1837486ef0d8c1bb4159828a0562247c47d091d122e23e848a82bb05140ae4157828a055a387c8110e1d1ec640f87b08f4f207c3d34755903e1d52397c8030e5d1d9e40b87668f77205c40a44fb904213ea3cbc8210f751dc641087708f1720943c54773904a1dca38bc7970e2d1ece3cb87f08f5f1e5c3d743998fa20e62390c7d10e411e263fd87888a6f1f9429b47b18fc614da27dc7cf09f50e663d883988e2f1ecc1cc400b8e2e002a387c70f0015383634a87dd8da604343ee4e0b8b0e05ee0a3817a9c1319d406a827d04c11f2627187c89aa31a5c6a8479382a61e4a168c47f05a100460a48010845b054411642e985660ba243cc14f10f1363e0a88d8e9b3315ec6cc4db382a636ca703c5951b0d360e0a88d829ad714646b5463382a218ca1c5c36707150e461b383908cf7120c33d4169829a05a20c6c14f0319079e0a881e68313053c0c44187829e061a0c2c14f0309127e23f849e893711fc24d43f186d60fc21c6c36707190e3e1b3838e8867146421943a786d20e9a0f7c15103dd07a60a881e883db05440f641eb82a207aa21ac519086910c628c8430886f146421b44398a3210e25b8c16516e12e5e0018b9684c7054c131426582a60992130c15304c109760a9825c84bf054c12f4d3b82a634ea5dfc32f177d09ce0a782729b5f05446d742cd84120b3208bc51b022d04ee28d813a9c0b0e742654e01825637f627b84189bef0f941fe451f81d6136c08288090a3d1d1e26d87471a9937ce1f3840e8e8f1d1c3ef47cb8f961ac224cc47f0d1e12626f7c5190736132a6f2c32f01ee0a4a0bec10502fa1aca6f1c4650815377e074812c9b73110c6dc4ddd868a0d026edc799067d376636b86d50aa5375e28686ec8f6f205c3db4dd3901203fa562c6d31589208e41288230de13746369831d0d3a1bc23afc75f094a128c5a44dcb8d2e1aca246c47d091936ee28184ca9b730e5c1dd4d638f7e1caa24ec4e509391d266b187488e2b002c3e887149b4305446d04d4780d604123d1c3291a8d1cc63d187308f7f20943df42438d2a36e2083c151048503fe08384a501fd05c619381709b73186432286f51b631cdc3fe4da58efe1e626cfc7410f35127623f849c8f9311fc3e4427f88fe09fa6cbc7df0f420d0a400c803100112661c084989b0b0c541a0449d8d1a12726bcc6170c89358e4128bc58f320d020b8c17104ed2f062358d628eeb200c3ba47dd86462d22148c4df05211d3e19580a30e92)) (q (ReplayFast.packedGroup 6 0x3e527d3c6950e6a028c4894fa581d238345154fa38d2a3e0a7d0c519073635f27cfc701127d3e7619088229f3717fc2a94f998146030a73fc0e91cfd24fe49f813d14753ad60758eb49ca70f7472983da9f2f15d47604f959b8e127a7c9c457101124fe49f89689f230d3c16f410981d203640844f8f83a60b2249fc93f14ba35043e987370d2a207419589e4927f24fc289869509b2148c3e980b90e6e245419586f11f1b13e47c5c0a3025d207640e86f09f1317b433e86ec9f0f1d3c4f24f85855624727c1c0e90fb93dc634a86191ea70c547a94d6989ce35a4234839b1ee23e06006800f01613dfe27384690dc53df60518313069a04c2684c52b1a113dee1f280a50256390c20c4da58682369413a474981d20aac3a44f79821a0c245604e978d4e0e846c54e7581c2038c01247498d2a0c5c3a447b19cea139c234839b07ae0f7c0208e968be338cc27c8dde8bdf17c42f787b09eef0c2c6ee8f669eeb14ac68f4d038a563342670c0b90e6e04bc27c8e3299b7137c15586b2998f0fec675417d89be05f2660cc911d9e32ea161c2c3198e340c1608d1485870b0c66282bd19810b0e16182bf1a01302e1b4848109952f66605848917b1023e08983ef011d31f666d8ce1091231f27b9c3170616256a7b8c3df07b23dbe2b789cc9edb185c7b5c6f513563b6a770c53b1dc13ac628a8eb09a8f137c6a34af18bbe2bc27a0c32b1e81205e34e88169ae314446b846498aba1922192c0ef0649372e26f8dca8e2f0d9438b42c78af20b1a0afc58b02bd3c361f78f0c9e0700fc7814f69810e079a0adc14502b5387e26785111c3d126627184989ecf1b4c1858e329de7185c77986f29afb11fc6be4f658a1e38c60448e3080ab01541e183a69ec7046c28d8ca49ec301b40624f1587ca3c527afc4db09aa237a7aec4e50f8d378e1b3836b1bc53d6e27087c69aa7146473045518a7e15442a685471aa53d6631684389eaf185c0528c769deb0c8c2cc412d895a04b2752c15517be08045f142d585aa143a643cc87043139861b584811cb30454652c6d90a1d323e1918e6091af119c64748cf8876170464788d7087e113c46748d791ae110c4664c8f86ce0dac7524b6986d61204087850e963f2da45c88c8f032632922e0c36706d21702578c20d0c252bb61558ef48ff711ac3fd42c7892e0e42162c2c709f20b12572c5b51cb117862c585e10aa5207627884f910392b6e5898aed04022c7a569c617014a2b92481c591034e15c44814ac995e22b4c564820115b51f3e0a9815105c5051e0a387ce9eab014c03a4f5386820d1437a4f5182a207b42a680249e9f365c6a64f4d8b22061a7a5c67104a53d265678aed03fe2c4a7a3c6150cd52bce0868dde95e32bc410181ff16592bc6578820515e53d1632f824082fb03a40be4f438ba617da7a0c317065227aa79fc05303113cf602981849e77014c79cc59103113cde30c8617132126564ca862513490c6e34e831a9e6b012c7964f338362014c2ca81889e63012c0bd4f2f809a08c4796c58902f13cae6ce81e500213ca632a86309e4f021c3194e87899e3a1a792c44b0a4d3c8e31a86309e4300cc0ab4f1f805a34e278ec5df041a08b278dc0331a713c661e58dc69e2f18943794f15872e110c20c4f1381aa0a241304f1189ca1a343e34f0f8c520e842184f0d815a35b2067c3d10ade01041c84085819e02140124f0589ae149a6d6c5571b591dae369876a9033128425588190a41105e415882d0f861eb420b84a10a4132265fe8c8b0406337a643c21f03d12fde020856f07a20e3a5f8c5df0aee083c3094b7590021f625b4cb69034206545ba4b699e0a2da25efcbf7190e2fc40fb8bde990f07f46434bf7982a32640fa8cc497c72f8c0fc81ff19112f8e5fb81f317c519260ca815882bf19240af4f0b826602140584d71899e35c2784c7310fbd321e1018c869e0f17940f44f0583363202781c1b713153c062bb8d3e8d5316343544eff89b2148a715c4ef0a412026289852088ab144c22a85208fdf02bc05680248b0b136c22e806d0a4e2024715439986ca16141cc87ef0b553bf6021804709353bee2a3854d0c5d3aa605284189d2703bc34b84d906522d24749852284ff138c3e4827f0cfa03647544ef98656275277bc15302a20b6c4434ef589be040a779c4f5082d3aa634b8ea89de309640c64eef822e3bb409d81190a160e8c2194eed898e03d421983ef00493bae271827e9c970b8472582da9dd316ac773c7b30eb93b9636988229dc7157469c873902f13b862a586908f5f1ebc1ba4edf8e421fba76ec42708ed3b6e1f2841a9db31b6416f4e1d81ea387276bc06307b102a605489e69dab27443924d8f842e363c10f4ed38c12087a768ced11da632cc0ff8bee9da707cc0fa8bfc9da3322c5ee81f919093b3e0f981f719bd3b3606680fa9d9715143484cbd99c2302c0fc8cbc9b4f00346d34ec980863b1e2bd83aa9d8b16941214ec3801e00740724ec1808a273275fc4f10a453af637a873b0a413aee2c7858d0995123e288848e9d73118c2064eb782b20bce18c82f29047208c2904eb590163502759c0eb02053ac61b7848c86ab1ac41aa85209d5f19d469d4b4989e613c45a44ead8472087a755c1e10aa51d5e3ab882e9d5303ac1484ea788c21492168c38301c60b42748ce9107ad) (ReplayFast.packedGroup 6 0x2e00584d908c2149c3e987b5120d026e051832b0c3208d2005c00b01d2136434a8e930e9e2752005c4d901d2002c2308d450fae1eec3db87410212351c04d81830d2a1d3c4ed80e9131a0cb417a82bb1dee045423f82b113ba21c409586d913be0b7c28c825704aa143c1f783ed013d060e19682f505763bdc26c80e908c235143eb87bb0f6e1d0408486950e9e276c08a847f01d20b442718eeb0f920dec06c80e10cfa040435780630b3a0f74260845107d63292084c06d10c638f4080409f89320b440c1409b8d2a03a426c874f1c1a275a005c0e909b2207400586950e9e2782005c2f501d235143eb87b70f761f4c05c846109b211f434a874f095e0d940e488631ae21abc06e80db0212167c052809f01361c5c436800a8393351426c835d0fae1d046a3867d131a21c417a8115065a1b6416f825705c21f3c376835f1fc6129c6aa818103913f8e2ef81eb1d86129a40ec81d1a89072606c8da71d860344080802500c6010c0e44fe18c22375c0934fdf8c2a190a3f5c50b08211e9e3d387ea90c701b44314e3787ce118c715840f0c2a38da7eec60f043e15f42084e77821a39da715c3e708c639a220cc74d01721f0c3e98e2b08313f6e28c8f0f128f154c6bf89469fb30dec2064e77814639da164c2c9104d3f5e3128a008f1b0e8426544178a26105a164c78d05913f562ba89cc9fa704543e742c792360ab44cc417f808a0b1a030c17f00c13f46173833e9f97116c2934e55872e3c143e987bf1ca939b6736879e9317010c4c542a985520aac47c4e8189b21e643cf87370f5a3a027d9cb750c891f2e34a87cb1ecd204e73a88129edb169c3224edb82a6054416d4e9780863eaa2e8c5750ae61f1a02dc05b0ba13a0675f8e329cbb39742064e518c921ce47054e41821a323a6f6c5690a6136a602c80b09ad312ec2874d658c16103a1aac4d906a935862528e4099c30a84155891690370dbc51844d389a6145424547ff9eee28aa3e2c6a71c091ee624186a509951ed6051832b19c11ace17b81268b9f15d41c544a7822a0bec09343298652129c7e844fb81461ee2253c5cf0d6609e41f98d61094e1bfc34a8317124e11643da8919123a0bec36c89210ffe167440d44a78d2a383439a84a7014602944918515121a13ec48847b9814a24422e7c5cf0d6609e449086ff0d2a0c5c3da89268b9f3584270847f0d6609e428b87c5123a20dc41d891905a2126418b87b9022a1b643cc850f06820fbc150891701e6173a3e2c4e108fe247441b883b09321a5439a8e0d0636026407387c5122d358635982790dfe114c49385a5062e206e12189068fff0e6c23484e71d220f5c2bc8fd50dd913ee34a810d06461b4c39a8e330132209c6b083e309f51f166b085cf9bde1a942e747bd85f6357a3dcc6950e6e33846b286f4869b0434184834d025d1ed622c80a51ed91ec627984f1025e355c71946b18f721ac23c0c2e10e8717a41f846b384f2246a2f8c4e10fd1173e1f68e970aa511461b48dec84f31d2413c43bd8e621ef2148c2a5142509e61de8da905220ab413c80e907e626642288459025227646b4832b0146018c2f8872b018909e614882a51b520ef427387c504f20454074851708fe0b4436c8e6109321f3c2878a1308a20fbc1f6839b01e6132c74b8fb288a304ac51a429188a236a41de84e70f8a09e408a80e907e61b6422c8695025628d41cd84690d661ffc148867d0dda17b47ea8e511d210a467408290825711640954451877a0b4423f87c504f2045428b83f30d561b6473084990f9e143c7e5830305c20b7c04685e907e23d0412b825508021ec415c412b814a04aa1dec7c504f2045407484df14621a5437f8a3b0b4a114403685cf146e0dbc1de87b50be20cac4ec45cf89be049c06c81010e861c742e7881b077a1e043574da98dfe28ea3e2c2fb04f309e43e282ab01d236a23e2cfd304f104ae30b8edb0f8a1f0c3a8882b025613e46d04e9188d20e6c2738e911efd3f562ba856b07ad1ace26f87bb0e821acc082859d00c63dfa7e9c2ab01d23de2129c2531efb1e6c1a04da99efa275a6b2c0990c2a35923c0c36d0cfa3d6a13cc0e91c1a288213ac69705421ac2129c2ab0f761d043c08dcb1aa22bb413c827504ee19c406582531b52051a7e8c3291f9f04a40a14fcd8d1e18343764fcb81d2137c2f8873d1d02040a2f8c0b90e6e17c27e4c6331f4e3f1e089850e9f4b14340934f9f8a7e151c2e445c78a7e151c2e34f598a8e0da42a6836b1eb1395e02780b0865305041944e23808e395a194c35d065136c629d85430b9133a60218da286530d7c49283391f3e03a467486951b620a944f68329014618647114db199d20ca41a78ccc99d33e9419c8f9f07e60cb422c89e30c6a028c30c832b1896338c76e8ce882fb01ac0be463f9b6218fa7e2c0d104c53f0e35386a51aa93f060748d589f7f17cc04a8c069f4f02340f7432986560ca44f6440182a609540c143ff87fe13bc2004fa59f4a3e9c4994e11879238427dec57d1a7d3eee2ef81ee9f73010c072429181d20a427dbc04f00e93ea67d4892485170a2c14484ca896712cc287441787ca10fc31284170de93ed61cf83de9f671a942a94fb1887e20227d7c57707553eb60ef82e0903b03a43e987370d2a2074706832b13ad3eae2bd8da29f530ab44ce4f959026)))) (q (q (ReplayFast.packedGroup 6 0x3b1a0b8c0eb02e100be0178d9c883b01b41cb80a7088e03146b1841c96f3320c5bc4b1f847e2c7a7c6c03d01c935460758d508a3f115c28f40b79f1a02da824c0fd005601ba6f3c7b30b5500e601c8de6a08f07c46bd5045879601da7a5c0cb1e95410e28b8708a08301047394edf8b5a3b7c037503f8d5a24a269fc5771a7e3e5281ec3a900ed3f9e03682ab08be16941a0879b0f6e1d047f389889f1f0b9c7c7412d862e04b23d1c751105e1d343e180a50c2e1e8a4c1c12f1aae260a81dc4a3020940e61558f76a06f38742654e839c861cac7414e218c4a388227ac6d30de5107e27a841ea06b136434a84f509de208a819ce81068140c635182949ac33e6421c4aed855635845764d9f9b3e03fa817c46508193e6630a86f2825f028c195812e9b37218c6cd8f988bc7178c1f84f7d8e823df2816c4eb1bdd39263088e48a05713ac1ef5029884e18c2758c153029e0a3a6cec55b1d610026004800504d60944299c53502f505e62c485d7044a05e21bcc7cd0f0a36742998378a04b409463750278d2a1bd2812cb5d076631b2811ccc907662e12810c2b10651407e1bd840a86cb14641b2501d8e7a34ec33c850ea0370c1c7e8501988ee1f2423c50178032007c05a43b1812e0ec40ec50158906098a1dbc3fd0c6e0eda767c305061a253a6a7c1fd19091ec66bb87b0855b19a4122417d8b4e0ab40be49a989ba3aca2e5c315061626a2167c5cb0b921a8c1674d259a4a353c68e86371a3d34966908d250c7a349a645cc8b1d9e32ca641c19d032e320a6dac1b91b693eb6012811d1f593cc63138e688f4f04e405b4377805615641d9848906ee1e9c2d64739805a3cc439c8d3882cf06d40b34e01807a07047db46ef8c4a029c70086eea0271a7c69d50119cda0cfa20fc4a9083d389671285528313017c0c44b67860e0cfa3fac4d9130e3d9a3c1c7990fea1e0c39b84a316cd1c4e34a82ab0e25403e06680e4a01b3b0c6d380b4a0170fd41d78374a0130f241c5500783e2184a0b3c21102cd401604085d503b536de7b98a2097c736dc2984bdf802a003c03a4bdb97be2f8c10281fb17b5400e31c8f42a00315740ae4fff832205720bcc179000a07627fec52b1a653ace14f8eb2931313744c44ffb8fa61cdc3b54ff9821e04ea7fbc3171c862f127facff31ca611ea7f9c4eb09d211ea7f8c017003a02d27f7c6171f4d3fb610c86ed1abe1b5c0f74feb88ae02546a58f099e12030a0eac1d503ca05da6b2c3e708ce35927f4c1c100e93e2e04381ee991332247c54fe7894a12ac1dd4fe58bce07b25b4c51b16d13f8e7ec8fdb8e763d9a7ecc4d90a4d3e9e3df87370f453e362188435074602c2644cf8d180e07fc6444f8d8402080c5fe4f8b99222f741028c889ec30ce46708d489ea7179c0f44ef3862a3a72776c45f1ec13bae22e8f609daf0c341a049ab86ba0ada3d1c41d083612a43d146f78c4a3d4a27bc131025e12ac25684f709f2107c4d586f69cb70a0472d4eb187660dd273ec20f1f5d396e0d4818484bf097412f80170a8a06326b4cd69102d38c617d8e30845b177c1164e318db239f26bac3171de5329630883010dd9128618b844b194a1f4c2504af39aea2bca647c50b1c61123e267848e8713133c1c448198d4a396a268c4d11d6111462f48fa688331134322427f854a09fa078c0f11dd90b46191810d014a112c6478819083104061bd82d11dd6138c71680d901c2114476b81009deb0fa42f54ea986f63c42721c32b1c853a4e086873701721b4c77a4e4f9a6634c431b8d2e8f9f1844207410987ce1b643e78108922b165411341098c0e119c48a81090dda15e47ed4b4988c23a9c5a485269c8702e47c68e4e894302942258e930a4e13cc27784a1025e390c7544ef381721cdc7794f89810e36a27c3c60b08213c3e06c866c969312942518b489de704bc09884f91acd3afe22e8f049d27112c2928ca50fa5202e4058526825b02e439b86f30dea13e409647f5862e1e643cf87f50e6e1eb475f8d669d1f0acc3654e67843636ac10b4e4f8e6e02e41958d671d1138f63e985249c33008c00980e49c1b03447dc4dfd901635126b8cec91e021bb26aec36b06ce1042200c25708011cf6242848304c10a7614e83408e371bd42548ef2815302a452a42a38e7a1d0405c87d70e3505c615181709aa301ac6ae471b8e3613cc6ef47698562147409481430ed21bf44944769825214740a1870105621bf45308d510ed235126b4ce67105901a603480dd02012c5e58b850e9abb0a8c0824d5193ce2df449449158dba189c48a4d47803600841b480b1086532963df80b9014a04c409784ab1bf92df61958e7e922b14641f384671ad23862438c51d02850a46148891a90db144452545b98556247a269c4d31f120ff22d7c5b90b5e154a431c3131f152076308821c8fd7120474747b5874a391a11ac461046a20b23d8c5930c5d1d3e24186908e2f1fac09346b38c221bb2357cd511235180e23085268bfb104c20784971c9d122e08a86b287131444245436587ce35a421c42f5824e0b9419f42b1825214740058142846b1eb4293400b8e02002a0e4c5c307ad060e28c8b7c82570e2424d41098a320f9c2338f0f1aba180c2fe8946801713640058109122a028c19587b50fa61ec4291410980161a5407484d91f0d027e1f384631fb1) (q (ReplayFast.packedGroup 6 0x212e1d48e729093162c11341e58bae08940f248478d460cda0f2cf3503ca076216ac2d705a9211638486bd0dd90a1e3528df084bf0a1c12f484397b2300241fc0991ff120f66a9800a85e70bcc2984783862e1e0a2d2c03b0b4920ce0438ec48a3f144c28f48198ac2402a3f5c30f1d9d1c0e01087028acb0fb479840398aca00e237ac36b0de91ebe7ac800a8e87140c647408d811a1d0a39fcde30015134e28a84d28d5f137471d427584ea1aba38ec5e51f91042646b81088e0f136c75a406989aa01a2381c01f1c991bd66a3800a8db7135c7e542c786023f82154c2a9058d18ae3d68ea68c431b6c40c45c79dd2055a2e0c0fd00dd16962b487af02b5151e229845f0bed10f62b18d388817158c78f43e597ce30241188bcc874f32046498231185107261d483a680170f9436c87eb00160f9421e81c90a8e004c29f8e6105f60ca446c883d0816181c43483ab15b5002e00583e503921aac8218e608a8f10f415881c8801715342a383e50c5610f409481c91132008400d87031cc2002c47180b315a510f621e884e872f189418a86f483930e5c28b81c91cc2222a27bc44d09ed0e5e1cb88a08aa3025460f444389b61fc439f8454876f3e9c71e4397876e22c422186f91132112c28e836706d211dc2d280a510b2217438e83971d0e154442a45a58a3a11dc00d80210166226422581c90a9a151c57185a50c56185c63945a59cc222f2221c8b1076e3e6c22144458ab638a2221c6f91132112c28e81c906ce0da423b88bd0886111445c85518fb213ac1eb88010b3a35e2239c4eb07b9111e1b3836b0c8617b420843b7876e20ea21ecf9b07c90ede45883e51f360edc009801b00ee2264225851d0ed2050c42a806d0e0e22642a685470c5611e442e861717850ede26d8899089610f43b4885d0c06185c3e983b71f4d11161b38e871e2222ea221c51d1132112c1d48479039222f444c8021003621d405a8efb1c5d10f623885c087cb222c0e4c1c907c90b4634a84d90da63e720e4c2d103922282168c2b105a107260a081c8876f029c42542d1909e04f40e4c3e51126226422183b7087a139c0e483e511260b4444c836706d204fc42e8833089a0aac29583d707b23e7c0e381c51a0510f621e83e5112640e4423443d87ca224c21e88988393226444983e5039210f62258fe283930edc0e488a08833138c3e341c986ce004c1b4801b09ce072423a884487cb0b442a843b788320b4421e8708872f112474387d70f6e1f543cb851109ae0e5c1f2836f076e395220cc13f087a224c16888990832217447284439ece20b41f08e408833224c16888990832235442f8397088a187430b882b0f863a3220cc8931132110c42a8f670c2e20ac40084188887224c2a6843d0a8e18ac16885c70886169444c8021003602cc7ab44439ece20b41f089d3107d10f64498443112a0d9c1b5843d08e6103221ec2d1087a14744218849065204fc419443d85a2226409f886b0556111c21e8620888f111c42c4621872e1884427486b872e237442f843d0c41110e44a88a10886226444982d109ae3ec43e987bf1e2a21ac053887c90f703dc7fc486b89ae3f6c7d84443912e228444c844309ae224c41e886b05a2149c3ef87a120363f8c43e486b9132110c168886a881719a432f840a90d73f8c4354877860e3e3a422c07507b110662d28418907b0d9c1b58f8683930d9c1b484e708ea0722310c10d01d23dea20dc0a708350d8609e889285a31884450889906c20d9c7888877107a2114267851105a204f4419487786ce3c4444c836110ee231409e876910b521de26d851105a2224c09e884e869331a443b834918a921de62c8c5d04d630ea418cea517b51c761b38f1110b518861b0814111250d861b0883a8c3b0c2c8274361a09a213c1b38f1106161b4c44c813f1ebe0d8441787df1e2e3744827861d0c4222dc46984eb181518861b38f11119d18761b38f11027e3d7c44c861d0886149a30ec13f10f50d8638e889906ce3c4418586d311c241441b088d11a9a1f4c39b8f1710ed0d861b38f11113204fc7af830b0da61aac1b084430a4e1f4c3eb87370f6e1bcc78b86f1209e359c310861d0d3220c40368397088636e408283b90ab60a9c7145051827e2282470c3671e2204fc7af84eb181622841b38f110616226437c9051105a1eb46a6852708922382828cdd1209e2872826c89906121adc3a8882f209a413e36986170de5413635b80b90fa6412c37d8f5f1142233e6a68527119e2382825c3671e21102e1b3836b08151fae28b81150fd53e6e36c8f9a9fef02d47fc4f9b8a36046c3f54c0b8d46146c07b8c0a9e13141427f84ca9b73135c6dc45219e12148277fc6051f353bf635187089d8f08241224ec58272395a6edc6d31c661cec77f47f1853e3b5a152c0eb00da137414f8f7d0209094e15280eb0d2e0c445e28f7704a51f963f287f100e9355e15589c09293252447f412f9aae04ba6cec45f1b3925264d3813f1bb63b141558bc50dfe3fdc4a44ec58df627026edc1411365338e2958ce29b3b0c547624bc585563dc2394c3110e520a7c5e249c59d26376a3d1c44d0f451f8632186cf0da21f8238dc7370f7e185c226871a931302645df47a3862e13de30b87a3014a13da3edc9c50de51d2e26e87da888f0294223839701d21d2c4c44d639dfa) (ReplayFast.packedGroup 6 0xd6c3608b0b0ac6120c23f86910ada15e44a48009160a00ec5848af9000e2bfc1ad89b3097612c44c28d39038206bc3a9875b0eba2acc1ee8af50f9a37e439087b30766161c0a3804b0e7200bc4e5806f088616aa004c00715fe063c15c400795f20d7c0cf800715ea05d4586859500122c040aa85030976099419d8b030516195c219862d01560ab2132c00715ea05d45868f33156616540a7829b0906120425d84bd096209942ec85530ad615cc2ba8b09161e1b2c58283dd0d5a0ecc544426580122c040aa87cf043a26ca128c64f049f1764317419f82ea2c3432b8630833b18d412341778b5619a41da8b0682eb18540048b01000e2bd42838505090612141af817516060b8419d814b04ca099c1288177033a2c244fd819f0b06185c4c781b1049d09460038af50a0612ec21c843104e619a458482ad0aba067c0f881590eb21e2415786ab0a561c220bac6150a0612ec0ba835f000e2bd40bb8b09033e160c0ce89df0c2e093c0d8898c849f067c2ae80091602055423f8ab3005a40043ae87b30b5216ac35683a9076a0ecc5878b07160a19a4738824f140106760bb8b090b06067c2ae80091602001c57a815508fe189430f8619033a06c4559802d20021d743d985a90b561ab41d483b507662c3c5838b050cd239c4548824f88120aac10e87cf120906760cf855d00122c044d286690cbe2c1c3e78b0b02b21d743f387b30a8e16aa0bbc00715ea16440d986651e7e2acc0ce8f37132905d6145843882972c0c19d829b097a12fc57e8293057a09a4531400995f20024559800715ea06c40a58b09033e1b9c584829b097a12c458786cb0d5a26820a5c1b11e7500260928ae7000e2bd40ce80fd11f21b9c00481b315f10026587829b097a12c458486cb207d001e003847f001215a42ae8b051612033c1278aca8013002456541458ca603260e282468013064400381750ea61f343bb875b02ee2c1401d8251028a0024172850708fe12147c6812680132c041b18347024a2b9c165816f053612f425f829515fa09ac00480cb02961c5415d804d01922b72165c483090a0b2c1314251849e001a0bbc75d0f66001c0c88acb06a605dc127847f019e2c242c3852d160e09441d485ab0b5a18f43568b0b0dca2c3a128c50308fe0942296c50508fe0f2c1c68e6308121bb20bbcacb06a61d743d9819108fe05dc2968ab3019e0f2c7138b091cc60e442048587161e14e429d8b0b0d5a16a431a86370c5a2c32296c24d000d0d4e0038041049f2acc126c0bb15ba0a2c57c417795960644583824d008205da126cb0715961d743d9850308fe09345848587049e0ea4128ce5d0719093e2d686ad0dce2c3a126c47f019e05de0608ab282eb05d40c8824c800f064400387610eaa05dc126c5630ace2c2c5878acb1e4207fc3758b0082ef001c3b0875502eb3ffc0198aca800f2c0c136819108fe001c3bb875302ea382c0bd8b090a5a3ffc01d802d160a033c5594175832211fc000804b1ffe400455985691612033c5824007800e05dc57c4007849e2c04581826d097a0a6c25f816f052e064429a824d15fa09446e6800702ea0c1c57c83531425093625e829b097e05bc14b873c82ef093c5808353160609b425e829b097e05bc14b8191090612140bb817b000e211c581826d097a0a6c25f816f052e09341838a12849f2c0c13684bd053612fc0b782970322141c2828483090a0b94170826515fa0af4126824f000e14ca423c26115f91f3e10081f3161512ce25884b28f4f1e9c3e78bef03f62ff23e7c20503fa32ca3d3cc07197607e466f46e39d2e1f1a16bc583005a06841da85c685171e9c1a5828b05ae0f9c2318e2b0cae1f3a16bc7a705160e6c16b81391f0214641a5814308d23dfc29483d70dc6013c7f48fb7036e10b432b8f0b048a0cd424582f710fa3e5c23f88548517211c14548cf8cd211ea2edc5030bb521661fd8b32908f04e43d3834b108e216419a8709022a217617d810890b31e9c1f3834b08ca1f3c32f840e8f9f1f3c12248478f4e0f9c16b834b0272211c46784650a521c1419a8337048a091c24582b3081a05fc365428b869604e419b8859119e04e47c08529022a21741a587a70516235c12286d90856122c46c80e51ce61b947ad48d98696091417b813910ba3e043d38519091621f40728283050a11fc26548d78dfe233a46ac2a713410a2e42c88cf0a5204e442e8f8106961e9c37f81150a32091476382f70db2122c21582e301ca11fc14548d38a7214ec31648cf82720d2c0a148bd87f22cd245cc45d08c22a6a45bc47f0a1d226600d8021016121f61a58245027208747c4887c8dc739a437183ef1cad21f61a58247048a0b5c10e8833039921d622c8461153110ae28c84bb0856143a42fc3b3148d0d161a083450de50b5e332834b048a0b5c17b885890bb005c00e80b085af0d2c09c833510be04841a582470386091413981390f4e146419b8875041a021c16b82d30162015c14a84bd0b1a1a9442e850e90eb04e41a5885f048e06e41228f810f4e08742b58875024221941a5851910a921d609c834b066e04847c087a706d614241f783ed08563f4c17180f3050e03440a18d8b01c921ae3168227015521a6283812690bf04e41a5824509160cd242ec01b003214241f685530ada1bb242cc34b0725215628786d90669))) (q (q (ReplayFast.packedGroup 6 0x8de3b982368d0f10cc005466186160c5c4b9465b862e27122f5c3150bd5193e18a831113d918be58a84ca8b9f0c5419f441f854e36121cbc3150b9d08ce18a8625072e107c78b41d183a208ca2fbc31b150917ae19c83111e8225321a8c44d0c2e1c6c1a84189899609640c445cf861627da29bc31506222422232c619062a1f6a1b8c4651be509de08b826084cb0dc429b417389be0aac18680eb0d2e0a941a082650d621e643cd877f0f761d0413b8cdb1d6635440b985591e96379c3be412f865604ba2e6c3ed0bd5090e2d382428b83142428582de825f04bc74e454789b2151a252ce930fa6180c25284a30fb916ae1908dda868f0be41a345a98872002a2c0c4611ad115ce2248fa68ad33fec6a2456389e239b22a3c9b70c050b160e982c48a6b1ccc14f8ddc8a67023416a444f889e3c12154c2a91252235451e452d8db20b8a100c36906d610c400541fb9916080464881fb190908066458201198112f621887c11cf610ca258c5b10aa501fe623807f17f50b265898acf03f22bea140c6d303a60c841648e94840735ec10141e983d2079c29d870a8407358c3e341f7850207dc1018d4e83ef2f740fb8bee88eb12fc25e829288870454170440d88c23a2c6a243f788c2191a1bbc04f17be02d21bac73b102d0ade08682b686b702b46b543538a8a373a1a8c7fd0c850d1e36c86b285971d444178816856f1b4c4c1409b83a2026a141c0a71c410a066488cbb03ea301a132c30d1b4909360f58e7b03d2047c28742499eca04ea120c04f084e06f210ac6371e8508462b0803506e906f604380b4834315740d08d38833f175c11281d883031a1c33d417b8c2200ba0bbc4e5072105d627284ca82db0a0c265405380a617320b5c181052d059e18289d682bb0c1c1868a1082970a9c4c640fd80b23bc2067c485202900e601c8859166d02ae2b18be30bed01e62b7900880df0f2c713403987ee22f2015c5670a6100260de816a800f2be40038ae9090612140048ab3005608445658b01007206d411c8aff00de098c126814a80df0024559800715d200ac56582110a0e141412682e08073001c574802b0426084428286ed000e2ba401582110a0e3a5c093402b800e2ba401c87f900122acc0038ae900723b24573802b031e069c0da81b915ea2bfc584804b0b0e01bc58283b30b821c7c3e6817b04ce09ac0b68afc80df001c6bd8ae8807300240038ae9097a12c4587803900de06d40dc8aff16121b2c3568fbd16122acc25d84b1160a0f7442f406f800e262c5744039800e2ba4283803915fe01bc584857102ce049a037cae7000e2ba401c8aff036a219c582848900122acc25d84b10b3a0ecc1ee8359159611fc4e48503012a2a5c20684110cc2092201cc00915662b9c015800715d211fc07e8039031e069c0dc8af51612012c2c385590d5a0ddc582880707523b7a01cc009156603f40038ae908fe219c582848911f6065c0d18af512062c22004c00715d23c0c0038ae90012141c1088126801300fc432400788fe121403780071f1a2b9a003c039006e0024584855d00de001c57f8af903820d6403c83a9019e2bd40ca858701561d743d9819d0b55033e037800715fe070403c83590012141c25d84bf09623d5402083d7048e11d479e8143050204ea01cc03915f2001c57f806f009e002425881c106b22f7c03c80b50ff6091a01cc00715fe01bc0278041033d00be0208fd4801301bc00481f1000e2bfc23f81c7019e2c1401d856902ba2b9c0178b0f0a621d6c6fc8155007105760ba806e82ab0ea403c406f95660574583806f017e2b72037cab302aa2be41398af5032601bc01680ab0eba1f9c3ad8df902ba2c1c0038aff038600240f885050a06120c240847f0976091c32d865316162c3421885eb0ac6206480190170b5e2c141f9881082bb2be40038aff06b2055457c8667000e1eac57f415595f20854559802d0012001c57f8155161215740d080ab0eba1ecc0bb83a9076a2c1c56580bb02ba2b74585821d06a2090415b85810b0e099457a42b78b520abe35586690e11090631a863708f2109c586417796122acc01681a101561d743d9855d15f208540038aff02ee2c1c1208b0d0b0616ac2d686350d560d6c384417782ee2aca132c1af10f10906559824115ba02ec565424195f219645848ab3005a0684055875d0f661d4c3e6855d042a00240038aff02aa12ec25884271dba11e41ee8409043a0d4412381af15ea012c2c38e0b0b5a099c35582b6842b2acc2958b0702ef0304565415d88fe0ea41d98b050812173a055c00903e2001c57f8d390ace1574587802f1611014e2b783d8801301bc004856715f2001c57f805304822acc016821503862c24055815d0eba1ecc0bb8af900de091210ac05304822acc016806f0012159c57c800715fe05743ae87b3042a2c24055824902ef18d40bb424180de2be40038aff038208fa029c06f001219f457c8505031e09040298f450dd909060c7806f042a2be2029c6e916160024281847f161206540d08af5156605d4573805300822b2c5828411040612241fd89ce80a7001c57f8053033f3fa457c417588fe12147c64147838201e2055c5870b062bd458681af0cae0902037caf9000e0d6457f4009961e1b940048b0b04062b2a017c48308fe15b4361869080132c3c57c800715fe) (ReplayFast.packedGroup 6 0x1a540be88fd153a264a0bec69506ba05f4489818715b904be158870112d2252c47481a5128503be0a0812f01de08d409e8970846b04f409780ef11d625bc34a885110a607c44a68701143a351423087d30fb21cdc4008e9d0b3e144c57d412f828203bc097813d0e0208d44c0897f12ae136c1184235827a03bc4b380ef027a1c044b480ef025e04f426f894b04630dd4301412f81de04f447a88f109b21c044798235071103be09780ef0ed21c0450e8141025227b454c892d0d2a2a72097c0ef0ed204bc0a08a72825f0504496869501d204ba077c2310ed205040778941141e1a746ac870109f23a1455542318ed20c6c380814104620b2c2fb431b8d2e03bc0a0812f822a0ca4380831b154a281c0978d5886371b6417e848b194a3abc7c84231863627da0d2cd450fb220043eb876708c23db43f0823103491d5e2318756856f0adc543432592263e0c4fb42cb85960c9243ac8b910e92a767e0812f89f204ba49fc13d12d121d643a8a9d08a62a92222c93f15490eee1dd844507711c3e06e80db0e1d2a665438a9912fd216642c81ee920701c47da47ab8f562c1208cc903098e0e8c08c49039ad610e428589028beb17d43a54ae989d62ba257dcef915f50c7618e832113d90c9e193831d13ed21b6289886c92f324fc4bc46058a76058c3024b09886610d41d08226830f0cac4784185830e06142a28de0960f008400a800f003a2c0a3d7c8990f5d2c1676d821b043e077c0f081610aa603cc0b54b039db63eb2580c7dd0fad2bf63e9873715fa256a57dcafb12d12bfe7d9852295fb1dac4a54afb92b216044a5438991e623ac40b88e686e70dcc33f8388876f029c1db4af988fe1a347888d890d952bd631b8cf495d31a847024ae79bb62b8e19089d88fc301ac20645a180c610321dbc44b0c4a0eda2cfce9b0c3216842cf87e11b4118163028c868a43115c2904add86be333256dc04120892b4e1428f7481e31a1c0784a018d0e3bba148cf6105211b762428a0080c303e403045cd8dba173247dc1ab11f5060636a8180956711845594acb8c223ab2559c6430bda087a3c1c3170f052a6e1558f4e8b330c5c2cc4987930e374254cc31b14e52a5e1858df48f070cfc2ccc7990f0602e439b84f309e2166242fc4f309e221da410c1511d3204620c4c47f09ca06222f9c4e510423d72290c513012a14821ffc5391d9509de5df8276877b02542f980c3077a0ffa374c36d0fb9107630d841c8aa31edc3a086ae850b2a6409f852b06ae0a1437f851d0dd21bec17d83011292154442f8949081e104c6d78d7b152d0a461488d4891db23b451e4a99850a1bfc1ab8a3a95232c6c55a80c11599217e42f8a8d152225d232dc44d1fdd0a1632d86ff05ca1bec17d8a61145e1b4c23289e682db0a140b64a97848a07da2a8c4590be6154232dc2fb05ca04fc32d82ab158a1d244ad465b9232196c47446278702189a548c69506523e0c53a4a89989e03045e648ed92ba0ca4519485f90be23b2531ca6318e603045eb4a63817e02ec61049cb93962fcc05f8bca939702ec0608c40921324244e541238bb2048a500c1110a1d27d680784ca939f035412e49cb9a3a2eb41d98d168cf7376433d8d54939300fc6d1468786d20dac34349a58bbe269411549c5802a3a824d2c6d904991646093810f02850b3e0d6857100bf3d342c88f3900be0b3a4d0c1f103d5265668980c11821262e1d4847a8fc70a2c68a405180a21f8a167c05d059d24ee14f891e90eb117c43a419383262de465441939276064c6418c9492772db40c88b98842b00d410a49378afa011c6d1823b075508566de82149213242468c83b5175524261d683af175d05d623f81748f1b1e345fe40cb81961c3a381c703091607ba482c51b206d240e70e813a91f700fc7aa48f9808e10420bcc78502f120ce4198d1491cb160c2c48caa871f0ea41c748dd83ea23721bbc42706ed070e0e18359048d238e46e8ed51e352386014809691bb00cc6f548d98792371a45cc4571171235e0db87a891ab07c47d748bd84da382a3bbc77712d521f67c28a4690cf249414f8a1a90cb109c6c345e78bce3e2a40dc6191035217e49a8329126d022e2ef8451011607ba0ebc1d70a1d21662288dc490ab24ec478832912811f7603684dd0f6e1d043ee480783e2357c3768fe503f5101e2ba8407100d211e0f882449037185c5054819903628ca403c5dd0c251f963f287f98c32185c4fd47e59fae2a423abc3e7203d05c63ab81708f1335fc3c447dd9c721d2a3edc7db13ca185c4ef47db8c32189452947cf8d4a095c6f2462788d6189c7d044298852132a3e0c6250882029c7b5416b8d4e05aa385c3170e15092628d82488c93274432447ab82c6087a258c23b0f5636b42588ce48f5708ec3048ce685f30be43048d5e8f1b2e2405d8c488ae7185c2b9473f89c20d9c39f86e50f8d1e2675582e08eff0ce415442158aae08520d0c02d034108461fd821083031a7c0c0405980b2396a381c0150e05159623585648e8713f43a1477d822a38c23bbc2ab11d1189e26286a51c7d02a60548957014e25f22e6c62703c2173239cc5190d4e1e322ddc425099512c62dd84b08b530da41b585a88e3f18644fa470b862a252a29ac3110a691bae23f87e4822f3fc408b46e796ea3a6a082c06b054e0412361cd7f1c49)) (q (ReplayFast.packedGroup 6 0x146c2a587d30e6e28b4183834105361b5c36e850f04c612ec23a86d30272358203bc07704b7294c4f28511076d01de11e8d4d00ee1f7c39887a113ca05a451d89270fe2287407b825b145a0cbc5df80991dd6291417b8a610556361217bc00b073614644f281691476229435184eb0996120c2a9831506822c5414d816b048d096e00589e502d228ec6a687df0f42249c3f88a1d0e621f5c3a087b70fa61cdc45388a3114a0c1c1a0829b05560a9c530899f0d461b4c74a86f31ace12a434d86990c2a187c0348a450736096c2e28e47082901de00589e502d228ec469831500ee25a4493853d1a9a1f7c39887a10a3a22943f88341143a0a6c15582a714c2267c3518ae505ee28b45df8de50132095477587ef148a0e14039839b1c5613ac7fa83d685ef27940b48a3b124e35343ef87a10fe2287418a83410556298435182a7133e0a6c39887d70e821edc3e98737114e228c3698e950de6359c254869b0d32187c034868b04b6291211ec76912d105a63b4893e80ef35343e98e4313c9008e00581511d3100860c58fc50cf21bb200dca4914aa0ca44b1401385ee036a005c0130046008400d883d00ee05a4005889280ef0d84005c23d00ee002c18088a10e7e213c19488968603414411ec83d111601dc11e867d10760aac26c87ca847b20ec0058367093e036420c8077055622540fbcebf00da374a03bc0771161002e195800b03ee08f423686f4847b0cac3d741f7860220f419580130046008400d816981360bfc7a8831b02d107ae1af81fa82d3026c2a6853f02d207dc30941698136004c29f821b03d608f40b4433f862a38ca195c13d027e0c0603b8e190b220b9441d8893114222c454d889c83ef002c1b5836903ed08063698f9880ef1be441d8077027e1eba061c3ad177101de454837509aa228423086030fbe1f643988801018617b403b8643067e18542d480991dd62252061cd5d00ef22841ba84d50c061f7c398846106560e2403b80c7112e1bf41804077914211841ba84d50a22080430a8aff0b3a0e2430187df0e6201dc19586fd06ce018c0368e531fea233434380990602030a100c38911420dd426a86030fbe1cc4230807706561bf41b382010b5211ec04c840d0fc2030c0318e530b8a2184180c3fb1c3e0c041e7c0d90b210e26450837509aa180c3ec880108c20d9c1fb86430b3a185410085a91fea02642d0437591421bf403b84db0c061f4c39b80b906ce3c4441e88c511761adc42d8c0b16d222cc3668732867f002c1b3836b1d7101de45484eb112a1394275833f0026006c03b836700da117c1ba8ff3177a0dbc44b43759aba17b4450845f00da002c1b583691a9a10343ec809910023f7c21c433f80160dac1b488d111be01b422f8d45081a1f6404c880108721a1c30a844708f50cae37e889306560a1445088a910760cac1728d450fbe1e8419f883d0616222a195d04b0a9a14fc1ba86fd0c260cac70c859086eb1bf4122800b0a32004c1b584810046008400d821b1cb23d420fbc6f5113210e432686590136036c009853f075607da11ec23d0f5d0d7618080da83d7153401081eb0439086e3d3821b01b50cae005836706d640ba192c86d0a490c6e00587af08ce1bd210ec21d1062036a165c8b71d85036e06d89450ed20c6a132c51d0672050a06dc8ff027a036a0c4c6070ead036e4d981890556036c4d9831b0b9640ca06dc9b303120aac28d80db137611fc18d877d060640ca0c4c1891382036c4dd89b10d1a3c44087851b08fe1ef436c86f9080d06264e080db1376139410186d31366146c23f831b1e221a3424e836d01b214d411989af136a1a8c07b82e9059636244c28189163d08ce22e8b011d7d036e47f80db06360c944d989af099e144429187df0f420746188878681b7074406d4069899e01a206dc8ff0636133c28885230fa61cdc19289b313623d9c4e089a70ad21be44df40699dd601b422e80690e96027405083b901b609920e8c31b099e144429187df0f421f4c3b9832506560cbc07b8bbf013208cc47f835d073604544d989a7062a173c1a082e50536355c35184eb052e3c240b781d105c10d765df80990636133c28885230fbe1cc477589b4846726e45df80990636133c28885230fa61cdc3df8325136608cc4d3432b863614740a18325890e0ce4480431b929226f217ec44b09b63e9c6ad42df88960c541db84f109de0a0c25486ee85970f0c1e784ca856f05447554239847233c467c863919f508e611c863d0c7633f211ccaf519e508d629588ce834b07e463d8489196d05f60fc8cb4825f021c73d8d830a1d047e08f81df0a5903be6dd843881371bf40a0813d025e05f4507812f02fa25fc077809b056e1c04555409b928203a4744874d0eea0bf436c832d022a1c04170809b1555061e2108e5882fb04bc3b4896a825f05f409787010d2a259c19280a30e6a24cc54e8a84825f05f4097823901de0bf41ae83390db20cb408a870105be095c0c38855088a259c34a9021153a281a0c3c83d0c221eaa0bec701056203bc0be832d030d05f6158817d030f25a426c8afd0c0505f607787af056204bc11c82fd06ba0ce436c8115160e0b7c17081e102fa061c5658978830f136430187d91002252c30c8ab282fb058c0b08400825f0d3c097896706ba1c047d4817d141a0cac56e417d9f52) (ReplayFast.packedGroup 6 0x49424e415d81321482095c2e502ba1364165807705f63d3c1a1879f0f5a3afc6a58fd9089604ac5138a2914460624512416785ca2b120aec2ab05f62464095c30b1d023f441ae411781c604aa034c6db05f6045c034813d123501a608b8069027a28da034c11702ce05741ae8d4d0fbe1cc43eb87410f6e1f543b887d30e6e04f451086d3111a224408782e515c61bc437984ad09521a6c34c8615049627643b58f1703a601dc51a82930c3e01a41038a31012a38ac5194293827a276430a888d1122174c09c8069178228c2125cd4d0fa61e2c35180f705ca04ec04c85cf13320acc14989d904960b122e7c7e1067b1be403b41678a22045c0b3813d1441059e3ba898682bb04f450941178b9e045c17281671a9a1f7c3d0815d14222d9c4ea415d85ca05720b3c5cf022e1dd41728a1914520a7c182833d0f320d743c5901110be27820aec29f0e8a05740b345cf924624641728d4d0fbe1e845b38906822f173c3be89070b9e1df43ba810f13c235343ef87310a2203dc17290111e9e0c0c153813b01323bac07b86a305360a4c067898d022e276a3bec77505ca0c1c5b3879920221e2c42f835c8eeb133c26d89228b9f0b945148d4d0fbe1e842e789d6822f0ba42758def022e36ca36dc2ff0db51c4e28890108db723a44ae82fb12b60d7436d87df0f42406c4a546db850a259c4ae84db05f60b946a6852312ca13c428989611ee61c4c4b58ea912be1be436d80768ee71b643b3c2fb08851cfe62780bb18051cd622381748e1b19f412d470386be32220f8c54b06e105a634f86a106ce0cac376411f83e205a206dc11f01b504be0f8812e8deb3f3406d400b8016036a302c60501b51bbe6c780da8d872c1c06d44c38986036a04dc09b01b5122624480da8d6707c44d2469d8e06036a2e6c5cd01b511d623a80da88db11b406d42f985f2036a083c1f1020d12f60f884bc83d307c40f4424d83e20932101c1f1040505ee0bd80da8d1721ac06d4445888a036a116c1f104591a1e0f88d3e8cf7392406d467983e236d2156c1f1055919360f88f528c5f359406d46279fda036a309ce6701b518460f88e7a8c1f07c43be460d83e235c2305cca501b5122e24580da858f0b1c06d46099fba036a301c1f11e0108ae0f8822a87130e2406d460183e23c1a2ffc1f11ed117de0f88ec88bc33b4c06d45cb8e1a036a2d7c1f11b5d16a60f88d8286570cac06d45a18c02036a109c21301b505860b080da875707c41d5420f841e036a104c20901b5083610680da83c3078406d41e383c6036a11fc1f1047d079e0f881e68b3f17fc06d423b8476036a2c9c60b01b507b60f881ec843f087c06d45538c1e036a2a7c60d01b5058e0b180da842f085c06d42dd83e20b720efc1df01b5153635980da8a97184406d453f81ee1f1229dc593063d110640e80da850711043e084a9050514d622386ca8a4b341c3568d22834b32f463e81a5108505e63e68178856f03cc14b400b80160ada08cc00b0231135600587ee8987002c58144b18016208224fc00b0c4d1226005867a8903002c4824475801612c2236c00b0f11119e00586c2888f002c402428780160a1a222c00b1dfd10660058e1c882b002c4094407801616ba200c00b128d0fde00584008713002c7e14375801639d2079c00b01e50dae00585e086d3002c57240858016021208ec00b02390d9e0058dd886c3002c20a43498016370a1a3c00b1ae50cb60058d7e8657002c6aa431f8016154a012c00b00490c6e5d6863b175d0c0600584c3097e015c08e8d9100490bde00584cb120a04d46b641d7819e075a128c59504a10bd60d9805e84330bd410c844108962a9217ac44d08b2118454f42199552115c55041038c12036a00fc01f111e20dc17b823d110e040c4268fa30df222b2081c837020620dc17a82ab1159040e10c84db047a221c18586d306821e643cd879f1d021cdc3a087ad115a359c0818d4d01b2127444d42f784c60bdc10c8077094a213217bc26300ee1b4c185883705ee40e445642f785ea21bc30c834485eb20dc0a7815305360a7c44080f720610b2e6cb860284c7221c11ec2fb0479086600f888f113e04fc42686fb115a1d2441b41fb843207ec06d401f85fe007a11ec6d91fa5007e437813d0e02026c06d8151003e006442680b10146098c1a5823d187a074c443426382a23bdc0e9831f187d08f618180770a9e053c2a48153065a18b44408619069105a66d78f530596079a03bc07702d225a203bc23d147601dc52e89270df61d24530425b868e036a11ec077028229720b4c077027e297203bc1691476279449384db062a098c51686d300ee0d043cc879b04b61cdc3a080d91ace040a03bc92702d228ec03b876912d227941228a1d01ee08f4529851914b20a6c1558a6109ca12743518f1115f203641b682331489098e005876912d205a451d89e5124e091450e8315021e08f4529807714b222945df80af015a39d417a825b93ca05a451d831500ee2964740849d14c1091626d87f10ac614d211ec9e502d20b7c51d407784b6002c0b48a3b047a249c6a687df0e6227943d087f1143a098c5df80991dd629141cd832f01ee043c28d80770a96150c29d88a5062a173c1a082e505561e2453082450d4613ac317426393ca05a451d823d124e35343ef87a10fe2287403b83ed021e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c4ec8069014a276c22e859101b20c2c36985270fa61f5c39b874102bb359c3a540a5825a278c08f80a513ba144c04f89d7013627643fa86f913cd027e0e889d5025a278c483811f0136027c0a1815d13ba1c340fb41d1825a278c48384db023e026c4ec809f094e01dc06c84611c1e3aca096c13f129607444ee851d0259074608f81d103e2277a0e8c11f0136276409f894b0dfe1e8c03b411f823e277410289e3120e35043e987df01721e8418b894b03a20d544eb4205823e277428e813f129604b637d832913cd047e10289d703a2252c09689e3023e01a437f81150282049c423845a840b08144f186ff0282047c03489d9108e0b9c09f821b0b26235401f8412840b047c034851d061e081422d859088273e043c64205861e047c423865f108e01a410e8937055a104a08fc0690c22111408f89e3061e081411581e9081e0ab410f4205823e278c0e887691295047e0a086ff108e01a408f81150a2e049c3088e5908fe2b345888ec3040a041c58e444593ba11140e8894b025a278c28b845500ee050442380951f7e2b343594455888a07444a5812d0dfe278a096c30f02591116034811f83ce044c0f4822b1592047c09341d183a204fc4f141d1861e241c22289dd1a963fac3ef80990f422efc0e889d4888b241c18781f70cfa136c28e811b00d2111403b885d13be112c29387df0f421cc40e889d5177e026477589db0f9240342c84445861e11846a287d30fbe1f643d08731100207444ea8bbf01323bac2b989db1c6e277a17dc23b088a07ec17d84b0813f1be417c89e70cfa027a1b2c1f713ba35043e987370172144c18789d90a3a01a435b894b08aa0d944f0445581ee0c3c4ec847f0fea0c2c36989e70de61a8c37c902d0fb507de0fb89db08aa027c4f341f7861e276475f87d70e821edc3dd87d51ade117426d851d00d2164406c874b135207dc576848f0956275414d89e713c21a8c34685f288ab115475489e088ab0c3c28e842180d20d961e7866c814b0d944f0837b01490d96751830f0a3a01a42c880d9120e136c4ec87410cde3acc4ea80a506da0dec4f0851109190296052847108410296483807708c235143e987d9100238dc4ef8573061e27644838d450fa61cdc04c80a512962efc30e89d686ab0c3c4ec830b1fa1027e18789d90556136c1aa89dd013e1f5c3dd8e78813f3f646a68ebf089627844ed809f13bd0d5618789d90556144c22b869506a90576187810f00ee05744ec84db08aa1f7c39887d70e821eec1f9851d00d22efc04c8eeb0fc210344ed898d00c60d944f384a100d214740878077177e02643f0898d081a018c19786210b9e166423685b7073a0f6c76e8e468b9f188419780f7021e146c03485cf08da1a9c1ce8d7d1d82129a2e7c5750f79166603b80990fc226342df81630a9e15fa250c67d15da127e06c84a686cb0cbc07b84eb0b8a0acc1748e530f9e05ac2bc846c82bb0c3c4ec84db08aa1f7c3d087d3017207444ea831712960574181832f1fa2275a18bc30f13b204b435b89d682bb136c08780f702ba04ea0e8c1d113b10c3e187813d12950c3e15886fd13cd04b64ec82b113ce04b44ea830f062e0d0414f8906862f16644ec412d8db2173c25089df0b320c5c03486ed0df217b403b8461094a127c1a089d70fa61f6414d81151aea04b440080990c2a191c1b2859d100612d47f984368b9f19f434689e10a2219b43af80d9094e275a24fc3171691101e2b2847f09c63e8439c86a5093e101c3fd45cd9b3e0d020fac0e9062e0d0456087990f3613e439b874120761bc2095c1f5025516c60fa88e28a6b007c29a444184761812125c0bf049506660cc88bc86bb0d74220459f803e0d9a01dc03b1bd9036e2cf85cc8027004c06d45939da2085a0a9c1530cea0c7a29fc3470a1d14be4038626877b11641de44898a9e1222236cedb08d90b9631482e4843f322410f446588ca085a27dc3371c9513ce117822916e512f676884658cbe087222dc21b0c063b4221ac8ef09f6239a210c5930825106e0ca8e508687184425e843509760e8c785812e867b10c421b81390b810c8e5fd8c47017a334217fc04f004505960ec82ff02c90b7630882dd097612f217fc24b16ad0bee0b0821e83b3076454442e5874216c472342cb8a96104a162caad155e143a151cb19162d0a4e21085e2850b03dc4e742818a3614fa13dc3b3075a2e7a125c0bd1685076605f873e830b09ec0c241678cee3f12095c03301022374392872313a21e1469c852f03b1049622c8076822f11fc2728117090101a60348285025601a4142812514be278c17f8a3905ca1b4c232833c824b0494034828502570bec515412580d20a1417f8a39124a0aac0b3406985f60bfc0344101a08e1042034c069020228841ae8a3d00d20b9434a812509e60a044ec412580d22b9a080c069024a04ac1ab824b146e0c8c034801f0df2246c03b84db01d21d7c15181d30a2610ec22d8a33020228c2125c51102561d7c09241d389b62bca095c1250256074c19e42078896189420d41d380d2246c2b489d8825704f436d412580d20bfc510406980d21b6c172878280d3074c094812b1252049403441d385f6074c26d812902560b940348a2f14b60c2c38941d385ca136c17d812b024a28bc18586d306ba3f44808879909e61e2c43b89e6824b) (q (ReplayFast.packedGroup 6 0xc3208dc06902ae326205bc069088a3264031802d19be02dc0978273023632b4683819302ae01a464c84450ea61f3416bc0830fc504be0348d1f0c2a348c692855d05ad046e0348cdf0cca070a05bc06908962cb42228b2b0bfe18540438611016e046c097444b80d20872222c06918c23054222844b00d2087c22a866708eb0714236c35f048d1156034821f08aa119e0c7845a88ab01a460a844b00d2087c22a81b108b70d7c6c6445580d232646918c150066087c6568f2f0ec21d5470b82ad86be0ab2225c0bb176105fe1d4817e888b01a46308c15017a347a220c56d02a510fe6e38e23076e35f21b8c3711cca3602103c069040d10a600f831e882f01a4376441397462e741fd8b44880f06ec4e441018b5e04021fac5450a7a0d9c2a643cf8b72293a1ddc1410a3a0be41a08799079e3a4c1dd43cf92d63ddc4ad43bb92321d2451743b7896e39aa16cc28b18e5030e0618bb71a560ecc69740c381862ed41da8d2c81870ebc061424d8d121a3c18f420592d61294517417d99b205f45ff40db840a026c16c809b01b6177c1af806904990b6616c864c849b3d240ff824c873300fc46a439789ca3a3a1b9c5190b750d9631e86371a1d0d5e29b82fc8297136c40540a7814e052a1aacc1f183a18dc610434389b637f219fc6a31e22139474787a886730e5c4ff832114f108fe0e0823e864f11fc3a7431d822a119a18bc4290a1d0a2614489ce852b3bf414a430f806a15841fd8dbe861b019403b42fd92160c84497429981e60a6217dc2170116087a17ccf7311d90bb66af802085d31e042874207840e300a142c7bd0bee129a13bc457018e1cbc3ec8d4a827704ec13b828485cf01a460741ff959a2c440ff8aea85cb06dc12342df834e091a01cc03915aa2b641fa8ad685a301a4434427f8a0e09d413dc069024d09d623f84851f71099633c81b90136091a0fcc007159a07e4588422b813608ac102420799ba07fc646420580d20d7c2c941fb86be0d5c0fd41d1988a310c31d8c4083470ed413d8d0a83130c741938a6482bb184408381008213348c5d881a31a0d041e083800f1cf9036e04d80690e05019638086f901b6019437f8a3880cb036c51e806514260ac44ae891b01ee027c0c483031ff20264084814b1469042606d8065142628f406d82b112ba03dc0c483031ff202bc0568099013e0c84510810f09b201a400f81091466057451b852105f219f478784a683131a5406d82b112ba043c26c809f11222234034801f021228cc22b85131a96105c168903510463af43ea8a3514421b3436786d10c461e5c6b7832f177e02b4057815d146e0dcc26987a510321e5423582ed1a2505761ba812682131a5406d82b112ba027c3038109144216ac74a84ef0a2220ac4168a370f861eb41038ebf146a1d5c518410981b6246c087809f00d204245df8a350132052e31282fc80cb036c51e82670a3a01a448d829100ca28cc1e7870680cb036c48d8585146203ac34b84d9013e18d413f8a3708fa14446a687470fa61f5c0358065095e1eec13a8dcb076e19fc1cc412d887e37da06dc0db04ca052a06dc6f901b606240a581d105ce295206dc12d03120a6c102814b0c6a01a400f809f062a0b7c3e987d70fbe1cdc3db873105d20ea426b845d0df21dfc0c782e5061a0c3c376833901b605743698f671d2a1bcc45788ab1b2a12a434c869b0c3e0eea0aec2fb062d036e06d815c8673062437c877f05be1f7c398814b040a0a6c28d8069003e3f4418b82ab12320cbc0ae860f08fe3b8218bc929145e2624775430f813e0c54034801f0d9a1b641b3833f08823f44517430d83121dfc102829b00d2007c08185fb1fa2057451782fb85562462174c6f9040a027c18a829b00d2007c43e877f0b8611ac2b282e902ba28bc369901b0de6040c11d8f4682bb0b9407b810f065e2efc76c87730f9e02bc056825513420572174c205013e0c5414d851b003e0cfc1558f67204e1b3c41c88351232185419787730f9e0d0c23a42df8312081407b814b003e3afc6a686f910fa101c52d82ab124504b60c4820501ee052c00f87990f3e1cdc3d68ebf1a9a1be4096887d0a4613c416f8407013e0cfc52d42df825a149c22582df05cf0aac49042df825a3c9452a418982960b7c04f86f9062a0d043cf8e810f5a352c75f8d4d149e291c0c48a5a85bf052c04f82df062a0d0474086f914a90b7e04f82df0295081604f814b0df2081450f83151d0233841a04205813e0ce40a586f9061a0a4409683410f321e7c39b87ad0a4613c439941f780d216420e8c2df013d05ce034821e82bb043c236816305f5052e37c86ff14be1a5449282ab013e1bdc52886ff124a1bfc52f82ab0ffe1bfc0a5896714be137c15586950c6a0aec04f831502e61ac450d867d177e0cbc3de82f9015a041c3b9414b86723f3a096c4db09b224a208fc307013d029614f89b6813f01a408f809b13b204b44f1809f13ae02944ea8305120e136c14f859101b23df475940a5920e04b44f1809f13ae047c04d89d9014a01dc0ae89db06ca19f423084db0a4e1f7c3d08fe30616279c1a082e90295057604f89d7023e026c4ec812d13c6029403b846109b6149c3e980b90d6e252c07b810f0fbe1cc43eb87410e6e01a4775809902760c0c2c886d301b20572052c12d13c6136c04f89d7023e) (ReplayFast.packedGroup 6 0xa9c03581f48237027c48e8521062a046c0fb823d027e290c26d8245061a186412a829b142a0cbc5df80f70d46351414b80990fa605bc11b42558682158c1a2423d861a148418a81f70c3208f43798ef309f213c425183e10fbe148c12a43e18ea2377c4af423d905a0f845be895e823708f409f8a430236027c48e84218ad20c3208dc9f1047a24c4290813f14860c540328a7d08c2046c6a286190fa61f6439b88010de6190c36685ed082d08f60fb823d04ab1bec521423d813621c20fbc30d148e07dc4af852110fa14847b88749121907de09f84fa825f12ec2818b31025e2c6a08dc91d013604fc521867d084207dc261813f1486046c53f868d14f507de09f8a431a8a1f4c087867d047a07dc1978bbf1726026412a865b147e129c26a80d901c619b452041f78136130c09f8a431a8a1f5c3a0852501b207da292c4db0a4219f43368eb314da1a3453544c3827e130a290c09b146113ee52384c381361aac26144ef862a40ca26fc509082d136604d884689af026c0fb44d38136130e0328708897b026c51e44b1879a0bc2257c09b14710fd604d8a12869f0c5430c8341068a1e7c278862a856b026c15a4269821e09ea0aec15d0dca05ca0aec15d0dca086a0c9c01f002a003c76182b08283142c13d412f851610ca06dc26d04d2064a04dc09b01b60d3c0a0812f022a2e4a04dc141013501a603483f4895701a448442fb80d20bea0ffc06903fd07e603481f885db01a417642e980d20ba2164c069059112a60348680867b01a419e44a580d213ea250c069097911960348464891f01a430641a580d206920bec06902f911f603485e082d301a40b4446780d219ea010c06900410c6e034831a88ab01a437a444580d21bba221c0690d850f5603484c2874b01a44ca437780d21e321afc0690d390d760348dd686b301a42e0434b80d214b21a4c0690d15086e034821a866301a442242e580d23492171c0690a5d0b86034861285bf01a42fe42db80d23e9216bc0690c110b560348eda859b01a47a442c380d2392a158c06906910abe0348ad0855b01a457b426b80d22ca2123c0691a2d09060348c5e847f01a4597422b80d23482114c0691765087e0348aee843b01a4588421780d22c9a102c0691a2507ee0348aba83d701a459241e580d2085a0eec06905c1070e0348ba8833b01a45d7419b80d233720ccc0691825065e0348bac832701a4653418580d234120a3c06917f905160348b88827b01a4171412780d22e6204dc12f0136045414280690136180c093412f825e249409e812f0dfa297c5158fa312cd04be09e86fd061a0814158895b11d2046e2b4809e82130fac7e340cb89d603262d98e02816f3c447ad870880cf019c1ae8065108e020e034859280cf01a41ae81eb0dc207ec0348593045601a41a5844280bb0e94265805d0b3501662ae81951bf500de0348716800b01a466f835f00d200dc6938059176205140028d2280b301a401b8d2700b2318460a80c11a3e012632c9028800b01a402c8c61006e349c002824106ee06dc10e400580d201646308049195a02dc0338c151a3e0a2c68a80c9193200cc70b87530eb61f3439380830382341c0cc8005061a116404b408380d200dc0418d26819301a401b8d27036e020a05bc069006e349c0c780838cae091a02cc06900ce30540248cad006e349c05e804d0176347c5d8865905ca01a401b8d270cb2305464c821d0066016412381c50382348c683811b0ea61f340cc8e0b1a2a099c1358d0105a60cca033c84700d200dc32b8d2680b301a401b8d27031e065412386531a45012603480371a4e3ccc5d8835f0092196416f805918c202ec60a405980d21654432821c809301a401b8d271e662ec468f80c1182900de03480491a3e00dc60a80590182337c5d881b7010501660348c150092347c05e8c60809301a466f803700920ab4104404980d2012401b8cc508b606d40db81b9034e341c5d88d23195a2394025822500b23cd43b187650e421ecc0338d1b0ab60ecc2d690490a4a31fc2fb8d2880cf411c01b405980d201240f2808118290126034805918c2012460a80bd08ce347a02cc06919be01a405b8bb1031e01641398cad032e341c1ac819280b301a405b8bb1006e3054014818f1a4604240cd8cad059a21e402c8185198a14e468a8d0105b60b0c0a485d7010233a411481dd10e631fc03380cb0ed902de01b818f010700fc7db404980d2337a01bc069016e00dc0c7845b043d00de0348cdf088a02dc02482ad006d012603485890b0604ba01bc069182a02dc2228c99006e348c3338273038632b402487610eaa3c82024c0691a0e111416b8c98806f01a404d8445043a021c01b8bb1016e32645958b2d0aba06843a9875d0f9a1ecc06485ad07520ecc68d8083119e100c02481331ec62162024c069010e2cac5968dc91b5201246568f2d1c1608bc1338d1505aa0cc2064c09b0192020e04180b681930abc05b408388762b4a01bc0b70cd201a405b835f010600dc69140838cce032201bc84700d232642ae8445006e341c1af81590ea61f3412381b1195a05e40418833198900de1af81c1033a01a464c84451c0231fc01b835f047e02dc0a383a907aa348c2ae85830b8d064e3328246825f348c1398cac816f01a40978d23016e2ec4032847519bd04be0348d1f0c76))) (q (q (ReplayFast.packedGroup 6 0x388c6e384e30afa0534080821300e21be434686fb02d2181c3654071808e15f46d181010426388c6e380470afa053400d823b010a203c0388520810b040411d81b9029a138c29082b10a56240a03bc52b09a500be0428089005d01c620b852b059900be2d788b68037006c0208071139a15e41ae8077082e1ef428284ff027a3b0c017413d8036010403889cd0af20b6c20b4071803e006c03b8bf7008204040b9844b00e2105c3de85090dae0b6c070849305fe04f40e0823b03de00544e28adb0786126458481e706ce18c42908e47027e183209ec01b00ee112c038841709fe1ef41ae847f17be2162038c01f17ee0104080880f1c361a34248827b09ae0ac424583cb021e240c154402f90b2112a00dd04107860f2c020802f00ee2fdc372801b003e0404038838909c611fc0be86eb1afa070413e80f300261b8417d407189c61fa400f847f0202153c2d089ab056a01c40e086e102fa1cd4066813d0049006e27187e9003605f418681010a9e138c2d081e7052211fc2438103028e078c66881a515e234ec3c986770ee635f402881371d99078e22c891f149e094c50b41a58202040c2a78d0d030a344467f8cd10ab219c4578868319861c64160879505e1051e08084bd0b2211646868c97030a34442ac85a71d6d04f66c981e48037007c08083890a9e138c2d081e708fe040c2f6817d0dd601446be80f701e6050c28e8347034a1b841378d93010606c4318859b065604f417c830d06a2006a03bcbf7008204040a6857d04fe388c6e38f19090e138c1e181470b42084c081820f11f60b84203818f00e2078c0be81e705220e246be80f701e61b84372853f034a0fbc03b8101197233c46518c4f19ee156435683790fd9079e346853483c7040408181e30a2e146410c8b2283c704041098323029a0696158837501121b8429f414791ae051a0bec51b0a2e050a0a3c21b1b8e388c27180410afa3c6413f814d17ee040447d87a9080e01c4158880f06ea0bb420b87bd010e078c1b383230a6a0a4414782810669040616f81e902020e6416f81fe8203040416f81ff02e504060f382df02fa14ac13f81010dc210140d281470592143c087814282030b7c10d8285020105f60f382df03f2141c280817d1cc907e60f381f9091e09ea0fcc6e11b81079e0f382df00ca2fc416481f90aee401c2ee817d821e04540be41e785be086c1d9808703cd0ece03282df02ca14ac1d985710afa3fd429043b385be0594032852b08f605342908607208e3fd20f3c2df02e6079c10d43ada0460eb41da8b82875f0f6c08d83af0c360ecc5c7461b875a0ed45c643af87b6046c6788b91075e33b2303c3310a4216cc1b341e982e6086c14281e88bff285c49d85908beb117c18641e7850a079a03bc0770b2711642268aa3127225dc3a4859288d311a408d42b78b720ada246c4dd0bea12322e3c5610c36130a2e0c0d10b821b2c40190128b8313940724107820e083a0bec6b30b520cd40be458f8b1e162c21b40c381860cca2d4c5cf0b8d11ce239811a8a23144438845298a421a343de43e18b820c321d9cceb076633c21eec4e500b60dd21d5c52b0a4106660cb819904810b7e03284d8859b0b342db8366859b14a47018366845b399416f827a8193007c271868d082e03241b341ed8332117c120413380ca04ca0ccc0bf01760662099c4d9026505761ee811a828f15dc2ef81ed001e0eaa099c613028e057410e83770a5608b416486e1102a04cc0a141a59cb2181c166415d828e0ddc10d808702ba16a420b414786ee051c10d85ff050a05ca0a3c37707c208742bb861d0592187c80386e50bba051c04a86870242388c0d28a4a8c3f1974309461d8c2619745f8447188e2046a309c145033603040a3461197162ffc05d8c4a832b161c0ca8ee285530aa41dd460f888e148221fc43f09570f6c255811a847308e4186460d85220eea304cdff00750eee28e83bb0bc107fe0ff80828c0f1b6424784a683ff0b340ff86b2893f127c72f4605800e2cc415f82168c07152c0b945fd9efe046a2fdc071023517de06c827a8be707bc22545e3936e350a1cdc39b0235139e816811a87ef139c08d41a383c2077c1fb40b78346343204dc09b016d0ce604d833886af026c1ab429581360a5217cc09b05f10bf604d82fc8bc3026c47642a981360aa2252c09b0949173e04d8a968b8f026c6db429181360a422e0c09b0ff116ee04d87e48727026c1c9433181360cc22dcc09b1df916be04d904284f3026c13c45ad8136268a2d5c09b1195166604d88c68b2b026c464459381362a2a2c8c09b1465161604d89748b07026c54645738136230a2b2c09b13f5158e04d8a768ac3026c547455b8136299a2a6c09b152514f604d89348a5f026c495452d81362882292c09b14e90ae604d82b88a47026c48d452181361c2219ac09b066913ee04d89ee89f3026c4c744f1813627f2261c09b13fd128e04d89ea866f026c19b444981362a5212bc09b14d104f604d813d03ba095c19b43e1845a020a0bbc4eb02ed0c9e37c83268223044408a8db2868b1d4c0ab433387b6046a184ce69023509560cb8bb7057a2e5a122c09b140502960528d4283ef0c4c73f416b8db212a412b82b302d60d840fb41d38612074a0a1c09b028508f6224861d0e76350a11bc09b066507de19587bc82df) (ReplayFast.packedGroup 6 0x3a0c234839b079104b60f8812d0e821f5c22786fb145504b618681f10df618d4229891900da13741f98a2b13163e4c20687d70fb202643db88010466190c096836f123201b40f886af0e3d04b648c84dd1f261f5c3db87d50f2e144c229806d025a0ff41dc83e3072a10cc5134233923228ac036827707f608cc06c84d6873b0e7448c87290a590e76296839d027e256a0f8c52d079e28ac1e9813f117e23045158919061a25cc33084f7150607c4540845913f2390c0fb80a30f321cac3fe87511dda20bc1e343d392320c345e2874907a6253a1ebc28f0036046a1e9c3cf027e28aa1e8c7a90dc6126a1e7ca2f12320aac27789d687970b4413d850b0226132c21980f901610f26031811a878f186418a86f3083e1b3c5e28ef30c8a190c34d85570bde1de2020c04105510f1609e84ca8787199423643c18b3a021422e8ebf0dce0c321dfc2351e210e0e512838314510ede18685a9066a18c47fe86170c3227ca1dac70f0f210ece2bc82c8870719b41c1867d06da0d421cec39d12310ea63cd87410bee03fa1cfc39b086d0e765158343861a118405287eb061a0a7c075834301b209a20d2c1a502b90e6623f83dc872f03c41cd811a8727052c11a849a8723046c7b7828685a70e6c21941a385a6068a05bc0b706650e3626087b083cf13940f3438ba04a0cca1c4c3cf0b210e160808488845b0bec1164383899e14421c0c6a3072d04b6289812c86ff040430141fd83fa4012034c10100d107c608081f085970404165437d894211921bdc10108f90d46080846682f704040bd42c782020b1a1a5c10107110cae080832a84b7040412d43478202182a009c10100250cfe0808454860304042d042fb8202152a081c10102050be6080854e85c30ea423c42db875213b2166c3a907150b261d4839085530ea41c6411b87be046a147c3d702350a1e1ec811a850b0e0c08d428188c6046a13ec46b023509be1e4811a84bb0f2c08d423586f6046a107c37f023507fe1e2811a83f30f0c08d41e98782046a0f2c3bf0235078e2e1811a80e701cc08d41dd8b6e046a0ebc381023507061be811a835b0e1408d41a98b7e046a0d2c5b3023506761e8811a83130f1c08d416987a6046a0a5c4e30235051e1cf811a827b0e7408d40f189d6046a069c10102d1032e002844b0c6e06e40ce40c98a12142c04681dc810b171408d405988de046a017c02f168e02f45ad402f817e03045e8400b8df6002c01786f9098e12e400d861100b20f7c43a807b98c6305c05d8bb680b3135c407814301ee033411a80590932007c12e818100e10166022900e805f15bc0178ec10df6135a017c56f0992006c080868d093a011440f8e110df6050c07b80c9139e007c244400b8a72002c2d98811103e1272005c6f90036184423685430a72132425c800900161b2c0f389cd0dca003c2f9400b803618440c785390df2132426381af0b3618c4005880f0d1a39c474884d68017152429c81010df21aac00d861100121bec0a184d7008a207c76080f1075204f4106802f16de2ee45bd8bbb168e159c0058f1a805f00bc05d8c67185630d4632800b081500be5f08be918320684005cee700b1002600d8101029a011c2be827f1c46371c271800b05361ea400481a9036a00bc346849d0df605a419f80d900f61e4c0c0807101960e742cd843b010a3c9c10784171e12039c0a181370c2202be1ab814b031102160d48009073a166c065868d0df2053437d808515d23b7409e407182020d9c03840858982146423b902a80f7388c023800b001200bc346833f093a04043de820f00f6146c28084a480f70404023857d1c4600bc34687bd041e1b640058009029a05a43d486f90df612740da8dc70036051c1df8d7d019a0c0409e402f805e134a038c32b082d00be28b800b1c46011c2be87a9036a00246e384e304fe053400d852b1c06240c0b28367056202141ba400b9c4601ec3468dc7005e1ea42e1857d029a04042db85af0b3e1a2419588d900e2011c13f801b043605946c9800b10b202bc02b80d3004902be711807b0d1a371c01787a90b8615f40a681010b6e16bc2cf868900e20cac10d800b063e17a40eb827f003623640b281ad0782138c26586a907260a3a03dc02f11b201c4023857d1b8e388c0a6801b02023e543d48e450b8616dc1b385af082e1684107832b02ca01ec14386770a4202bc09088b6815f04042d0850b01120d2c1f881a5015e18320d2c089082901ee02387a91c8a371c2e1857d1c4605342db85af06ce3e54271827f1b1201ec0668025010b022429f402f829a388c0238dc709c601c413f801b005e1ea437280851c06093427183df0982240c11c83471aed0216017880f00ef14ac26b402f829a15f471180471b8e138c0428071003600bc1db8077082e0d9c2cb81cf1b4501de0808103075500be71180470afa3e540a68dc709c60214038801b020201dc08186e10b5e051c295801b008e388c6e3857d00e23e5403b86e1029a138c0428101020616bc01781478202138c0a68e0307be12241cf80d1004a044c45b808902c900be08081031c46011c2be8f95029a371c2718085077e35f4066814700ae00bc01241479c46371c1df8d7d0202083c0818047029a04f680c8143011e106203bc14d09c6021420b836709c601dc701408582021a340b486ca80e3)) (q (ReplayFast.packedGroup 6 0x335a08ec01f049a10a46d386730392132a08bc2fb00ce104401f8061003e035e23880d680d3019c01f806105f6007c1bf8069082219a406bc52b07ce0b841f484fd0a0611441ac81430a5604dc29081910d6a0f141b0406980ce100c03b849702fe011402c86df01ca050c28d86dc80cf019c034845b06fd01a63d4835080cf14ac2698067058e0bec26f81010822011406c818f068e1b5c27f825b003e01a401f843b07e61aac032836901ae121c1c381e7070201c4069829b023a1cd40738143022e04d407a8137015e01f481e8611041205645dd8c1b017631aa0acc1590abe15642b38ca082b30404342880d13861c9c3ac815917c223845b7411d87420b8206bc34705f613fc282835d04b600fc0c9885880cf0b1c17d84df082201141a3801f08e2064411a81e50382148480780d31e1100fe17d810100ce00fc06b816109be23e408e81630592104208ec2fb00ce058426f811c82c3019c17d81611d2e1ea401b41618a56019c2bd80d7007e04040b082c902130bec080821b047606ca06bc0d709ca138417d85210cd2086a06bc06705f6040406b83470f8e1b5c2be87a9043608ec0da81b90a6a0eaa06bc2fb007e086c3348077092e10441f3852b05c100fe238803f029608d43e3806707263a5c17d83bf08fe007c36f85af02120dd410d81470bf606e40ae40cf81e2148201fc03f00b2064201fc03f00b20a0423881790dbe0bec00f852101ae00fc0338059050211c40bc8e970dbe148435a82fb066204f4067417980ce0bec00f8069068e137c2908111023b1ea420841118086040400f816300e2034c09e900f1e1100fe163803f08e20164290403f8dbe11c414082fb003e00fc06bc3610c623bd201fc6bd00ce04f406b8047007e057206bc13d0d7a1ad4140806705f63eac067c21b034e3ca42cd4061822214ac0c880cf020205e433a806100ce172c088847105f605cc20883e9023a035470480d71bd20a342368073039a0774220411d85f6033c20883e90a1613f4281852b02f20444238801f023a04f41b08520823b132c2dc8eaf04f5035e00f80d501e637a2067c06100ce05e436f81110cea040411a820f0af2100c34886c101ae1cf40d180ce81af040433a806705d6140406b81a303c23abc1af40d785f60672030c11102f20bec00f827f03a223e4208818b1f5608d40f2825d0a02035c6cc8db31bd2018408e41d184fe05e42bd811108e20a0433a852b003e13f420183e9063e04f429086b50d7a18c40ae859b00ba00fc0d58074831709fc0bc86df0a56143c28d81428223062c0888178831705e40c5817f04f5062e29582fb031606ce20883e705c1062e0bc81010cd2062c28182d7064d062e32a86690cc61be40bc867505f6007c01b841106fe39bc0c58eaf09fa36642bd8e9706ea1ed418e419d804209ea0bcc2fb02f1064607884710a4105e617682c682df063c23640bd8aa60b2202fc63508d900d621d830d08be113422c846102f2092c01a80bd032218e431d805f184611d4603405f873e06742368c05159a2b3c2b5805f07ca15945058991027e254c0b78434833b063c0e88c05033a06fc60081b317b907460c784d9036208340e28beb17ea16247954191817a0c34604846d09b206c40db818f038a2fb45f28c250c7a088c613820d17f100d621d830d02f2092c22c803517ae315423684d9036e063c0e28c3118ee18f42ae8c790b6208340e84035861a05e412586390c7600d463a8c53025707141e14035861a18ec21d845f02f2092c22c812b08da314456f8ae10ad6017c6198101179a06746268035032230a40838c3d0bae020411283b0832316940c883230d8e0ae2095c18f025631440ce81bf189a30a40d9c1010b4904ae0c7830d09b206c40db820d038a07446178bd3025630e20bcc30d0876030405f81d914c611b426c86390c76063c5ea8bd3041a084c0d989cb178e2f2401681790689092e18682510c7218ec1e480bd04962d345a5846d09b2083410981b3031e093c59e8223167d0f26186863b0c7211645ab8b3b16c22d7c23684d9041a084c0d9818f049e2d445a9812b844a04aa128cb4f017a2d8a127cb41017a2d5203dc0a703322e5c56182c10a1e11445c2402f805e01ea105c23b049e094410543b9931611dc078839b0901085e22f8216876f0aec222439d861a0e0e092827788c22932119c2bf014d07d6032846c83e33c9c21840618d46016c03040a79232029c0f8806b132d07c60538997123214b40f88a2b061a1184082814283e3246429682a7027e07d44ad410589b60a9c6a185e30fae1f7c18187410e62041474f80e7107d04b60aa839b1f6e01d4219850300a1029e18681f104ee13ec0968525021e09ec06c8919046628ac6a287d910021f5c2308619014e190c2b185ed07ce37cc20886e9050109de119814283e324641868233145635143e980b903e2256c0fb809e83e3043c13d80d9013e09dc48c830d046628ac6a287d70e821f4c39b812d03e23bcc256874b077e0e0a13bc12d144908ce37d81f0825b14b40968233061a246451584db1f261f6440087df0f421f4c39b84571232027c4428889078d08ce0f8812d010a03c41ce82770dfe0c3422c89e9027e08cc4b64277825a0fcc186845903e2021415980f110061c143518517027e0edc234839b051e203c1e54233876e) (ReplayFast.packedGroup 6 0xf40278fb70396012c81e805d021e01f400f80b31f1a02d40308ff081673fe40028063013210ec062872f0fb2017409f892500aa0c9203ec51b1ff2001401e804f1f6e072c025830d00c604fc04c80d9081a02cc03e843b018a1cb43a080ff00fe007415b80b790ce12ba03fc2ff09aa112c17d847680fb036409f800500c63fe401e8fb70396026428d804f00960c3420680b300fe063c26c80b505fe1354012807d1c5a08646648d2b1a16091c6578d35057e161c110826d03a902d67fc8005009e00f481e813f1fe20e6c067828e809719a4025407f9ff200140318099061a103406c813f000a018c0598ff9007a013c81e805d021e01847f882ff00fd018601e851b015a018426a40b385aa3ac42ca80a7116a0a7c18285cc80c309740fc848501a2018403fc17b0895018603f89ad00ed012e1be823b010e008c16e8ff0806f0ccc06184ab057e0af41d68cbe800f1414043807e800b017409f8ff9021e146c00f800700ca00a4025842b006e0014211898b0a1e1b74259848304ea03940b980450a42069419540058052043c7fc804b08560194003805d1d8604fc548800500ee26b470680b302e50016032804b0a36043c7fc80070052027c030842b0106086c5bf8043000a36aa025c00700ba3b0c087851b0a0a012a059c5df003e146c03f842b0306143c7cb84230a420be422384cb0d8a0eba030c42d084e2a44287402182060dec10d866b1c1a2e4c319400780ca11b426c800700ba3b0c00f813f021e146c01b80610a0a01fc36c86d50dc21b5c36f80210a42112c1b480431c4606d40d38163052a14d422380f1077201b41ab80c280c300dc7fc802908da017409f810f0a3610ac0308423131612cc36e80e5008a1484042815c80c300a40878ff9085611b426c801f027e0184106841700ee26b40f08eaf02d6148203bc45103e10186014810f1ff210ac01b846d061a001c02e813f0ee6029c1ce86050492001422580210372388c0da81a70666393c14a8060800b04fc0028037073a01747cb8773014e00dc00f813f021e146c302824900ee02a433b84cb0a421b1436480f1018602dc036833b05f902a60c0852080ef0c043b9813f0a360cac03b83330186391c030c06d06ad00a602e8da71d863fda003c05d1d8604fc087851b000e1414032846d00fe1b64053802900aa262c36a86df0dc2148422580f1022100a602a8028800f019402e8da71d863fe405a8005027e043c28d84d908da063c030850f058a121413f8ab1157a03940228abf02b61d6c6fc80a91e3a1d9c119800681532afc1868ac7082208444c5845f15850186186805d027e3fe408783e7084600a40538767135a0834068800301ca117c0228331066500a6186838304a9001602e8da71d8604fc7fc810f0a3600a40fd81c300c202d4054850f030610b42118229032e019418681250c720c6c230800504e6281c78e84f2815304cc28480a90cd2195c332862f086212ac1cd8045055102a628481fb021e146c186846d00fe1b84065844b045206e4213842f081e10fa03fc6d910b101860a2802980ba369c7618ff9021e146c0148613043a02d4211850f00971b6442c86e1043500a602e8da71d86007c7fc810f0a36018401480b5009601fc1d280a9096a10ac1d0839b00da02cc25586cb008a0eca059c273078616f414b832d06ad02a609980a909560f0c04286c5061a085c26540a9808a039424284cb01e205dc15485531be501fe7fc813f00ba369c030802900963b0c05a866908b6109402a898b01e202140ae880f0d95012e099801f096e131435c86a10d3e1a8c35a8d3b031a012c22d81cd02c6034a025c3a500fe046c06d806d0a6e14ba014c061026601746d38ec31ff21b1c35d86c9015202d422d842706e606d40d782af047e07ac156826b043e00a4025822f032902a6099805d1b4e3b0c7fc851b095601140728485099602d4186842f07360b9405e82a880ff0b9c060818480ef0da40ee82db1d75019e072805d80ba018609f84d280bb3fe409f806509ca007c071810f0a3600dc788868d00120174069838f02ea0e6409e808906ce22da02ec5d1067e112c29485e680b3018c22f81ed005e0af462b80bb181901560328037806e0bec732827b081e137c165817f00aa01641fb852080ab0bec01b840f09be016411682cb0af21a443398e6504f6011480783ff07d2054c0bf80d907d6140c2d78df3061a007c265814703d2015402e813f06e202cc11c806105360ae44d581af053200d4181835500ee02ec21a8bc30b9a16ea030c2fb006e0b2c20784df1cca09ec0bf850300b208b42bc86910ce616bc022900f099607a41ff805d06e20fac6f98147027e02cc02a830d006a0d54030806700ef31cc637863718e1019e05d843501522f0c15585ba80c32e7c05d8c5a80bb148402cc03705f6007c20782cb1cca08b428184fd07d2137c13d83610d7e1ad4022817f027a27d201fc46d02e500de033806904fe00dc201803f00b2050c28d810f0dbe143a01fc03700ce05fc03b403785f614ac01b841100ce00fc030801f00ba125435f82db01ad017608b806900ce0bec08080371d2e14ac021841107d20f9c27e8e6f04fe15ec01f8209003e0fcc17081430df2198c32a8419023a09641ff80e106ea017435389ab0522073c17f807f19a633545fd8ccf042a)))) (q (q (ReplayFast.packedGroup 6 0x8c2a08579035a148401580310066120420c86bb11a6137c171843908da03f40e6403391a60d6a018c541090a140c26a88d3087100ae2dc80f71e12105a011c10f004500a601084090052050c087802b1f2e09ea015c10f04fa14642ba81e5031211fc14285dd0dc222dc00f83ef0c1e1202002c10f000a09ea003c14f000d00a6204865d08ed008e760827a8043019429580551315005e09481428023116413b4007800e13540a14007802e03841584005826a04e40024001824e2e1c0088ba70076001c109820917462e045a2855f0baa02041878b9d00462e5401080010062024c5b285f90fe61ea43e68785031e06e40d381fd17422ddc15d8e0b04ce1e4a011c2c105e209c40fe402180762e1c0038b4504262e8c1048b810baa00445d38081061e2e742be80470abe008401185f907e60fe4711838f173e3e5413785c10755008e0088127170e00ec0038213174608245c08b450baa02041878b9d008e15f455c8ab70fe61fdc3c2872703fa025c15d82bf07e60fe45cd8e23071e2e7c7ca814b03ca0a240b384ca804300ec5c38007168a084c5d1820917021754040830f126e2e72003c06500222e9c5b5856700760c340038ba300422e942e986370c722e845cf8b45006614c43ae87e70bf20fcc20980791c2209bc02285f1131500860088ba7024e0c345b5803b170e00ac5cd846d031e1dec3ac83cd05e20aec0118b8100520b0422c8b95173e008412f81cc80472e1c011846c805700445d3812716d600ec5c3846d031e1dec3ac83cd05e20afc5c08023804624540e6400780762e1c1068011174e2dac2b38b45006614c43a987850056001c2ec865108da048c0e6402b861a00ec5c3820d17022dac0088ba70ace2d140198531005211645cf846d00562e94213820a805700ec5c3820d17022d14040812700222e9c5b58567006614c43a987851a7a067c2eb8b9b16ee076c15d82c1005500ee16f8b8680231b940808b87174600441048b45170202042ea830f173a002602a800880230044225402f9cb2029a008cba316d604045c38b450066004431a86690cae2e7c5d283f90ba602aa008cab70dbe2ae46c9801117422e1c18686370c7a2e945cf85e503de11b40e681871c0d004600886bd005d00de02d80b0805f2e1c3328520802314ac032830d170e2e7c3728ba30c722e942c58011044e112a015c25f172900a63ad872711ba2d12011cb870ca62122010c02116b22dac5c386531572049c55b8b8103e6112c2b582f516ee05bc111402180922e1a008c65304c9001e5ac8b8100222e92001c10f0042002c053802f0046001c07a80f7019a131c25f84b90a3604045c98e590db2077c75783e707aa137c0138045008600f409d820d061a15141bb818d00060a4c04f82f1074e1e444e8803b005633ba001c1d9050e117c001400b800e04d415d8023000e131c25f8037005e04fc07b84c901ce12e402c80290cd2001c2638023005e002c014c4510865002e087802f0046001c26384bf0a36002c6b58858801710ec00384b901ce12fc26384c901ee008c017813f006e016428d80d90c661c7430088490dbe082429086cb05363b0c03480290016026a02cc1510a3603640b980430902280408c8d930876195436f852111a62124365829b19d200a40dd8610806f001c01784bf0a361b84045402f806e029c09f802e806f001c07b810f058500be15d8023000e03dc26484c70972007c4e78f0d08320114021803d06fa020c225846d005e057401b8109131500be00f85210d7a16d41c2402380ba008c1be802300c2001c25c802f07a2080c11d402f8086403a011c007026a018402a813f08ee001c07a84c70972008c01e8475207a0f5a011c10f00aa04fc23b8219061a017400380f7098e12e428d8023005e0114143901d0586029c02c8254805f017400384c9098e12fc25c851b003e0bda011c02f03321424064807b0046029a030c05d00aa001c07a84c7097204fc041804300ca11dc09a808302ca01d481e81bf07ad017600380f5037a019402e8007097e043c02a808d0a36143c09f80f5043211dc0ec86df171e00f403a80610dc205ca030c4c9097206ec0df86cb0a41017600384bf021e0154046851b0a1e036403286df08da12fc087808d0a36143c09f84c90972148470a84d9041a11dc236815101ee132407384b9005e01742da85bd06cd017610c86cb053600a63de80ae80470afc4e54021826a001e7fc8005007a013c7db903d000e06ec700808302e60084011865d0c960344014839b067a01da010cff9000a00f47db800703760174027903d027e146c0418023090a148407886bb099607e40ff80b4800f0174010800680bb3fe4002804f007a40f47db813f03c6021429040219ff20014027803d1f6e043c0d581b1010605cc04380231f7603445c940079ff20014027803d207a3edc02e810f000e06dc0308029015a09f4010406180ba001c0028ff9007a3edc027903d027e3e3403080cf00ce0e6c7f84067851e01547114061807a07fc0b4814d021e146c00e84850902012c21181010a1e058c29086df01a5012e02a8476800f3fe4002804f007a3edc09f851b0396012c00f806100fe1214087851b1fe2108c28780070dc2112a030cff9000a00f47db81cb0a36013c025806106da02d4002803d00cd018628d8ff9000a) (q (ReplayFast.packedGroup 6 0x11a4184408b819e022a052c1b703e901fe1fb846900fd02660fa8b8e81170334002839b08e501fe1cd816480c30e6c066400b821e002c13d405380a6018403f813f141d01fe09f813312250186030807f053e24a203fced70f321cdc08440618542044202fc00300b9004e02f801300020c44052826700c205a40a8405f80fe05b406a87290027004c06a40538a3a134a019c05901ae0172009c01300a6017c06780cd02020014019801701e20e6c0828099010a0574031807f011605be01a809e820b022c000810500fd05b609f808a805300a418640d381a60c320b5c3c7061902a6054830c80ab01541c740cf80aa033c18640cd861a0154066416980aa17fa020c0550081059e02a82cc82cb01541eb416180aa0e4200dc0550035029e053830c82b301547b741538b8e0c3205ec055017905461a7830c829f0d9418640b580aa02d2059c0b30619053602a85e0828f08c418641458b020c3209ec3bd061901be02a806e811b0234186413b90360c32041c05501050206040830c80fb01f4186407b80f60c3209ac7a3061901a6034830c8267094c18641278e360c32092cd9d0619048e7f3830c823b2f14186411993060c3208bc2430619045602a8fd482233dc41864109902e0c32081ce9b061903fe02a8ec081fb1dac18640fb9d4e0c3207cc0550e8503d602a880e81cf3c8c18640df8c320c3206ac055123d030622c830c817f190418640ab8c860c3204dc5a30619026602a899a811701544b0407f80aa293203cc6470619018602a890e80a7014c02fc52b0025014e029805f0285014e030814300aa0c340298bc5140d014e029830c80c301541868001154e136c29387d3017201844bd8037141215a401d406180aa07dc504405f80aa0c345378a7100a70aac2a38049860600de001826880270c3402a8013000200dc024813f12f61e8c55180531d06390c03687fd07ee0e6c74d859d07ad014e02a8a0900930c345e28749027e01544a8403789a6004e00984b5099a13a40788033061a01540368143006e012420e8035153d012602a830d140e2814206823d01bd00de02a830d0002050c01b8a070a4e10343e980990e6e016421b830b040100de02a8143149a00d6186856901be1032009c09f061a000437d8143021e05f430c80330d4603dc009801f00be2c6c67a84cb015601f46bb853a8067015450b4013861a0c5400086fb0286043c0be86a301ee0acc00988030dbe00cc791812f062d00ce02a830d0c320c54699803b0ad22932009c0550df60f04526400182020002008c0550b21000602a830d08be1164008813f0df6004c1cd80010ae6210442b874911b5000602a830d0876117c00883f707ae00d401b80330dca000201bc30d00aa10ec22f801107ee0f5c01a81dd027e1bec009803705a60e7c1f68048806f0c3402a845f08760044015800907ee0f5c01a81dd027e1bec00980370612014418085e508950146024830c806f0c3402a845f087600441fb83d7006a06a40ee813f0df6004c28b850307da0fbc18f80b100b619cc000403580aa0c3421d845f07ee0f5c09f86fb0026145c04d803500a6375403f80290b1e176c1844035861a117c21d8035007a0504184858b009100d6186845f087604b47db802905a615b42b584de802701542c9830c80030154186843b08be00441fb83d70b3a1bec22c813f089a00040098037061600d404c82d3073e137c30a85ed0c7e13d201bc0550a7a16147d18582806b01541c480551eee0d344bd401380aa2922000c055061a10ec22f83f707ae1bec09f851700ce0be400080710b16004c28183090b25004e186858b0b1a012c75d801301aa3c4c130809701f202c401a4013861a004c01b80348003019c18082f9008e1bec09f85170a8a120c03c8061052226ac0008677066e022a000c30d00ce117c1fb813f0a2e0e1426580d501f6014402d8001018202fc5e74011861a015400840e58946147c27c4021899605d401040e381620b4a06fc09900b1023e02a884a8047008c04740db821e035c13d40d98286035e09c8002805318d401440d38c6a0992054c6350151033e31a898a80ef0aec03b40cd8c6a11da065c2bb068500d631a8034814f18d429480a68193127c05340bd85760eea05dc2bb067102d617480a6816718d41c640af8952029a056c773014d02ae31a88d2813718d46d840138026029a04bc443014d023631a82ce81170d6405340838a66029a040c63501bd01fe31a89c680fb18d41a9407b8c6a0d22029c63500a501e631080a680d318d419840678f7a029a032c48b014d018620080a680bb129c0534059977e029a025c6d9014d012631a862c808f0454053404385760cd201fc2bb046d00ee19780a6806706fc0e2817280630194469402b87ee0a1a014c4470b1a1722011c1df014d008624280e505a10016295800500520024003c065007d00160048021031209740f2826f0052008c0eb8285046a11fc0b9844b047611dc00281cd000e00c4015852080631464285850d022a1c7421c402b84f61f444078534800b00840118235001200a40b9823b08ee1464225815104ba07940eb847f0056050c087800504f61f4400181370e6900ae0118021046a11dc28c847f03ca09740c489ab02da050c002887a8047050c032804b00420a0428d802904de079412e81890012) (ReplayFast.packedGroup 6 0xbe09a8012805b0474009402b853a004a014ced70025009613c8010803f0ca400840199ef2004a00ac5130021003e1538012801b0a7c00940098682004a003c007027e00d41cd80db05a6140c0a08003026e00bc2694007806a001c0a0827b05a6044c0588035000e0504169814301aa0b4408083f70736146400f80570bfa00ac75d800900f5001e003803502860fdc1cd8519001e003400a8019003e17f4015816101ea15bc23f86fb004a03cc3dc873900e1009600988e912d604cc4ac401f801a050c01a83f7073614642fd804f025a00a40b2803505a61ae4016400f8022004c01a814307ee0e6c060800700fe1bec0078287007a01d40e381c50eee340a007c143006a01fc0908519001e01142b780e1003e00941f780d5116e01f41b5400f806a15bc0ac80ff001a003c0a080e2806b001c02a813f0022001c02a8035124a144c0248033013e051448b40498022249428980fb0fa61cdc07e809e806b001c02a810f00da012402d809f006a004c0088307024601b40608a5f01fa209c4148d6f0f6e1d043578a570bee134202dc00700aa012402cc03f006d0126009801100da03040198049054a048c50d8a1f0a2603ec06487d70aa2286202ac14300261bec04f812512d50136026841a805f03c427386b902c900b62c7815f0102137a003c007013d00a60aa839e804706c40fa40078022004c0608519062604bc0038029005a008c01781f505be0a2c0c78c9b1a5608146ff815a805f0044060819b19d6323410386088047004c189802f0202008a017c28b01a602940614023802203046018011002603046758363005a028c18980910126008c0838cb9029201543a688630262042c07687150ede076c2eb8cf501f200ba02ac0110182008c0838cb919d60fec3978801018a018c1d7859d011a02fc1128ca2805b004c00880a3062603040868e771b361d3404a872f10020314031802d075e0edc67580230b3a023408383fb017e328c1128cb8805b0044060828b018634ac2ce83fb00f100a60098011000e030418980a30252318c01680110182313c16f8028805b00440608c4f01a602941c54007802600440518313018204a41b6813d0012001c6318029808600b2003c01300220db4051813d062604a401486e1000d00a6009801101460db409e80c1062604bc09480070a3215d402a80b1001a00641d1804f022a023c0a5800500b60c04014808503ba0d2c21483370cee02a414880bd015d01560078113011222dc08a40078022002406081730896001c1458087031e326c1028c171a6202c4049843d07461d6403b84b0805b00440608c4f03ea30b4120802d05e204ac0d8879118de192461b402d802203041208c4f185a2d7417881f5005a1e440c78e1280a3200405540418d82105a018c0cf010a022a013cd4b0021008e0088cc719e5006e06780608027148c00881050182004c03680cf004e040400d803106de008c0cb8b71177a3adc2aa8166804704140a1802300260144261804101fa00ca020c011020a004c067801b008200c41b780c102aa04041238ceb036e327441480590fba026c06e82f280a301b40b740318036008c009806d020a050c2a6803509e1006e00881050182004c067806d006201441f0801a80a3039c018c01108fe04140a1802301ee004c067806d021e05f4060803b003600c46bb80510a920e8439a84d280372f0c269801b1e2100ee06f809e8047004400984dd0046020c2898421130e128a011c1050026033c080806d0046009e00880c1031e055404c4023802203640828013019e01b406084d30046006c0cb8b7105de3adc3c8855513a201540138156804700440828013019e030478880230a2a03241b785990b56130c12b824718da027405080eb05de0ed4246402380261374082854d09e2051c2ad4013804604140a1806f01a200ec035801309f1034600880e50022030426d88090fa61cdc08483f480df008c08284c30b5a01bc12b8171021101be0088105004607d426180df018e16b4035817d02860304019806f0642045c22440c78022030406680e719e901be00886a301e203dc06f810f01820e6c01984e71e1205d407e8503156a2c6c037882b05461cbc40080c707f602aa011c1050046134a041c105095d016600880c1020a20ac41688010f5a040c6a184c2800b046c002815c804700440118105018203c4042810100b2022c415882d02ca0e5c3e187ad072a350c2b08153104901660088059060602140788023020a050c08780c10202022c1998165072e002425d80b307c22f0c27a822b1a6e327c17783190341016608280370285008e0088105028617ec02c80d9006e04dc080818f02fa030401f801d019a039c1f0822b1672134c63982ef010603c43c78ccb1de20de4658401d828617ec01b803f04c6006c0808073021e135c011802509a60e6c07880850202007424280d109021f440c086a1088e0cac1b081630afd036608280db028501660828143021e016406c827a80b3004408280630076130c0a180f700e605f47fc805906061b4c14185610736134c07886a3004100ee0088105028603dc0be80c10a26136c40487d30e6e00d401b8303027200ec0938e3509ea3b942b282450c2a1a4c1cd80f101dd041609f86fb0a3a0532009c42100650046009801081af01b42fa8e8281ab))) (q (q (ReplayFast.packedGroup 4 0x1e8440080108007011c000800f0bda000c00d80b7013e009c06f80510fb1006e00981010002134c03080090f3a0ea4400806300f202ac2ce813b0116001a00bc0130202011c025800109a6003c14d8041056a17b4001806100121e741d4880100c602ac01880070275000e080800f060601140018064802b00243cc873701f9003e01d8143001e009c01b8303002a1f4c39b84f4801f003c00ac0330285003e00a899d0026050c087800f00d60ea405d8008802b0054009805514bd005605d814301ee1a8c28d8267002a005c003801b019e03c40398020802f040400080cd01ce04ec69980c7036e071400f82d8802b04040008031000e039c09d8d33178604e45314013802e23a409f80230026244c4968109105e1e8405b80288027008c48b81010046012400a80fb0fbe1e843e98737009a004c01581271ba223dc488805f000e04e4067801d0061013600a81448093008c0298916804704fc0248032803f008c64f8d37009a32c200bc0170df6147403a801e80f704343698118803f007c017893c80ef11a400340758a56001a009c5370025014e02980128023004c0b5801080e3047c009406f8196004a030c5e30025016e064801080af074c0094055a072004a01cc0390021013e3bb8012808b17ac009403d8e16004a01ac64f0025) (ReplayFast.packedGroup 3 0x2b4006820d0a56019c00380f5007202d2006c03d0019000602e800300021bec001829b0179000602e800f000600042e78d08801f0014005400d80060004671400b809e01ec04f40058df6000e009800f0002000c002806f00ae002c210894c8017003c02c8002800b003c05b800f000600fc0058013000601c400487990172274c00a89548007004c080800109a6012c0238017000601a403386bf001a004400e801b00120ea4031806d011600140038b211a1a02cc0a7401d801e00d2008c013001a00040078061060600dc022400d8026000c0538001001e003405b8a19110621fc04f802700b61f4c3ef87d90e6e)) (q (ReplayFast.packedGroup 2 0x1b403b800f0df60032007c0030026001c00083030012011c1d4806d00ee1e640058013060600b40938952801b049c4be400b8006004c01280130006001404f80d7005e01dc52a40078086000600980030df6000400380e900160062003c0030026000437d805512d50006080800302fa00040258047012e) (ReplayFast.packedGroup 1 0x813f000500060058001000a013a000c0030026002c003804700020c0c00487990752))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25156 : (runProg 6 (evenMask 217) (s25156,get4 s25156 0) p25156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h63 h64 h70 h76 h78 h80 h87 h90 h110 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1113,(R Z5547 u87 87),Z1113,Z1113⟩,⟨Z1969,(R (R Z6975 u24 24) u70 70),Z1969,Z1969⟩,(R u126 Z2769 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z4422 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1391,Z5729,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7399 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2970 u26 26)⟩,⟨⟨(R Z587 u16 16),(R Z4960 u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z6414,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u109 Z2321 109),Z7701,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z971,Z5307,Z971,Z971⟩,⟨Z1771,Z6808,Z1771,Z1771⟩,Z2575,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1159,(R (R Z5598 u26 26) u90 90),Z1159,Z1159⟩,⟨Z2025,(R Z7024 u70 70),Z2025,Z2025⟩,(R u63 Z2804 63)⟩,⟨⟨(R u8 Z306 8),(R (R Z4452 u26 26) u90 90),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1420,Z5819,Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z7479,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z4984 u26 26) u76 76) u90 90),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u63 Z1587 63),Z6546,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7784,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3357⟩,⟨⟨Z1005,(R (R Z5349 u26 26) u90 90),Z1005,Z1005⟩,⟨(R u107 Z1827 107),Z6843,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2639,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4090 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1249 u87 87),(R (R Z5619 u26 26) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u8 Z2053 8),Z7101,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2863 u24 24)⟩,⟨⟨(R u8 Z366 8),Z4543,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1471,Z6005,Z1471,Z1471⟩,⟨(R u107 Z2235 107),Z7584,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5048 u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6718 u70 70),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2510 113),Z3434⟩,⟨⟨Z1032,(R (R Z5440 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1866,Z6870,Z1866,Z1866⟩,Z2671,Z3683⟩⟩,⟨⟨⟨Z139,Z4284,Z139,Z139⟩,⟨(R Z1304 u90 90),(R (R Z5647 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2069 8),Z7141,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2882⟩,⟨⟨(R u78 Z492 78),Z4680,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1516,(R Z6124 u24 24),Z1516,Z1516⟩,⟨(R u107 Z2269 107),(R Z7658 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 (R u126 Z3186 126) 128)⟩,⟨⟨Z921,(R (R Z5239 u26 26) u90 90),Z921,Z921⟩,⟨Z1678,Z6744,Z1678,Z1678⟩,(R u49 Z2528 49),Z3500⟩,⟨⟨Z1077,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1077,Z1077⟩,⟨Z1889,(R Z6938 u70 70),Z1889,Z1889⟩,(R u113 Z2718 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3845,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1122,(R Z5563 u87 87),Z1122,Z1122⟩,⟨Z1981,(R (R Z6979 u24 24) u70 70),Z1981,Z1981⟩,(R u126 Z2775 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z4427 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1398,Z5758,Z1398,Z1398⟩,⟨Z2175,Z7419,Z2175,Z2175⟩,(R u126 Z2978 126)⟩,⟨⟨Z618,(R (R Z4967 u76 76) u87 87),Z618,Z618⟩,⟨Z1575,Z6430,Z1575,Z1575⟩,⟨(R u109 Z2325 109),Z7742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨(R Z985 u87 87),Z5317,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1775,(R Z6820 u24 24),Z1775,Z1775⟩,(R u49 Z2588 49),Z3585⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1163,(R (R Z5602 u26 26) u90 90),Z1163,Z1163⟩,⟨Z2034,(R Z7070 u24 24),Z2034,Z2034⟩,Z2819⟩,⟨⟨Z320,(R (R Z4456 u26 26) u90 90),Z320,Z320⟩,⟨Z1431,Z5843,Z1431,Z1431⟩,⟨(R u43 Z2222 43),Z7522,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3047 u127 127)⟩,⟨⟨Z724,(R (R (R Z4988 u26 26) u76 76) u90 90),Z724,Z724⟩,⟨(R u63 Z1591 63),Z6582,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7792,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3382⟩,⟨⟨Z1017,(R Z5420 u87 87),Z1017,Z1017⟩,⟨Z1837,Z6848,Z1837,Z1837⟩,Z2650,Z3635⟩⟩,⟨⟨⟨Z88,(R Z4112 u76 76),Z88,Z88⟩,⟨(R Z1253 u72 72),(R (R Z5625 u26 26) u90 90),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2057,(R Z7109 u24 24),Z2057,Z2057⟩,Z2867⟩,⟨⟨Z406,Z4570,Z406,Z406⟩,⟨Z1490,(R Z6044 u70 70),Z1490,Z1490⟩,⟨(R u107 Z2240 107),Z7612,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5218,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1656,(R Z6725 u70 70),Z1656,Z1656⟩,(R u113 Z2514 113),Z3460⟩,⟨⟨Z1036,Z5475,Z1036,Z1036⟩,⟨Z1875,(R Z6887 u70 70),Z1875,Z1875⟩,Z2676,Z3710⟩⟩,⟨⟨⟨Z156,Z4352,Z156,Z156⟩,⟨Z1361,Z5667,Z1361,Z1361⟩,⟨Z2080,Z7149,Z2080,Z2080⟩,(R u128 Z2886 128)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4924 u26 26) u76 76) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6298,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2274 107),(R Z7664 u24 24),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z932,(R (R Z5243 u26 26) u90 90),Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6781 u24 24),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3517⟩,⟨⟨(R Z1090 u87 87),(R Z5521 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1924 109),(R Z6951 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2726 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,(R (R Z5587 u26 26) u90 90),Z1132,Z1132⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z7001 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,(R u126 Z2780 126)⟩,⟨⟨(R u8 Z251 8),(R (R Z4431 u26 26) u90 90),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1408,Z5770,Z1408,Z1408⟩,⟨Z2195,(R Z7430 u24 24),Z2195,Z2195⟩,(R Z2996 u90 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4972 u76 76) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 Z1579 63),(R Z6458 u24 24),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2330 45),Z7757,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3322⟩,⟨⟨Z991,(R Z5333 u87 87),Z991,Z991⟩,⟨Z1781,(R Z6824 u24 24),Z1781,Z1781⟩,(R u113 Z2605 113),Z3601⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3918 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R (R Z5608 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2043,Z7079,Z2043,Z2043⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4460 u26 26) u90 90),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1444,Z5970,Z1444,Z1444⟩,⟨(R u107 Z2226 107),Z7554,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5003 u76 76),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1619 u87 87),Z6606,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2492 49),Z7804,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3399⟩,⟨⟨Z1021,(R (R Z5432 u26 26) u90 90),Z1021,Z1021⟩,⟨Z1851,Z6852,Z1851,Z1851⟩,Z2661,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4205,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1278 u26 26),(R (R Z5633 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2061,(R Z7113 u24 24),Z2061,Z2061⟩,(R u128 Z2871 128)⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z6066 u70 70),Z1500,Z1500⟩,⟨(R u43 Z2244 43),(R Z7646 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5227 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1662,Z6733,Z1662,Z1662⟩,(R u113 Z2518 113),Z3467⟩,⟨⟨Z1042,Z5484,Z1042,Z1042⟩,⟨Z1879,(R Z6893 u70 70),Z1879,Z1879⟩,Z2681,Z3756⟩⟩,⟨⟨⟨Z177,(R (R (R Z4372 u26 26) u87 87) u90 90),Z177,Z177⟩,⟨Z1369,Z5684,Z1369,Z1369⟩,⟨Z2087,Z7159,Z2087,Z2087⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z551 107),(R Z4932 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z6316,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2300 45),(R Z7673 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨Z941,Z5255,Z941,Z941⟩,⟨Z1745,Z6787,Z1745,Z1745⟩,(R u113 Z2552 113),Z3528⟩,⟨⟨Z1095,(R Z5533 u87 87),Z1095,Z1095⟩,⟨Z1939,(R Z6962 u70 70),Z1939,Z1939⟩,Z2746,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R (R Z5592 u26 26) u90 90),Z1143,Z1143⟩,⟨(R Z2018 u47 47),(R Z7011 u70 70),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u63 Z2796 63)⟩,⟨⟨Z300,(R (R Z4444 u26 26) u90 90),Z300,Z300⟩,⟨Z1412,Z5791,Z1412,Z1412⟩,⟨(R Z2202 u110 110),Z7457,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4980 u26 26) u76 76) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1583,(R Z6468 u24 24),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7777,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3328⟩,⟨⟨Z998,(R (R Z5342 u26 26) u90 90),Z998,Z998⟩,⟨Z1807,Z6839,Z1807,Z1807⟩,(R u113 Z2617 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4071 u26 26) u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1238,(R (R Z5612 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2048,Z7090,Z2048,Z2048⟩,Z2843⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4520,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5992,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u107 Z2230 107),(R Z7572 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u80 Z758 80),(R Z5029 u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1625,Z6662,Z1625,Z1625⟩,(R u113 Z2506 113),Z3417⟩,⟨⟨Z1028,(R (R Z5436 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,Z2666,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4224,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1296,(R (R Z5639 u26 26) u90 90),Z1296,Z1296⟩,⟨(R u8 Z2065 8),Z7125,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2876⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨Z1510,(R Z6086 u70 70),Z1510,Z1510⟩,⟨(R u43 Z2248 43),(R Z7652 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z905 u26 26),(R (R Z5235 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u80 Z1668 80),Z6738,(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u49 Z2524 49),Z3493⟩,⟨⟨Z1065,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1065,Z1065⟩,⟨Z1885,(R (R Z6905 u24 24) u70 70),Z1885,Z1885⟩,(R u113 Z2708 113),Z3761⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4392 u87 87),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1387,Z5712,Z1387,Z1387⟩,⟨(R Z2100 u72 72),Z7167,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4939 u26 26) u76 76) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u126 Z1554 126),(R Z6402 u24 24),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 Z2311 45),(R Z7678 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z959,Z5288,Z959,Z959⟩,⟨Z1756,Z6797,Z1756,Z1756⟩,(R u113 Z2556 113),Z3555⟩,⟨⟨Z1103,(R Z5539 u87 87),Z1103,Z1103⟩,⟨Z1959,(R Z6968 u70 70),Z1959,Z1959⟩,(R Z2759 u62 62),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5548 u87 87),Z1114,Z1114⟩,⟨Z1970,(R (R Z6976 u24 24) u70 70),Z1970,Z1970⟩,Z2772⟩,⟨⟨(R u1 Z206 1),(R (R Z4423 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1392,Z5735,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7402,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R Z588 u16 16),(R Z4961 u76 76),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,Z6418,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z7708,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z982,(R Z5313 u87 87),Z982,Z982⟩,⟨Z1772,Z6811,Z1772,Z1772⟩,(R u49 Z2576 49),Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z5599 u26 26) u90 90),Z1160,Z1160⟩,⟨Z2026,(R Z7027 u70 70),Z2026,Z2026⟩,(R u63 Z2805 63)⟩,⟨⟨(R u8 Z308 8),(R (R Z4453 u26 26) u90 90),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1421,Z5820,Z1421,Z1421⟩,⟨(R u43 Z2213 43),(R Z7506 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4985 u26 26) u76 76) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u63 Z1588 63),Z6548,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7787,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3372⟩,⟨⟨Z1009,Z5377,Z1009,Z1009⟩,⟨(R u107 Z1828 107),Z6844,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2640,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4092 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5620 u26 26) u90 90),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2054,Z7102,Z2054,Z2054⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4558,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1477,Z6006,Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z7591,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3093⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5195 u26 26) u90 90),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z6719 u24 24) u70 70),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),Z3436⟩,⟨⟨Z1033,Z5446,Z1033,Z1033⟩,⟨Z1867,Z6871,Z1867,Z1867⟩,Z2673,Z3684⟩⟩,⟨⟨⟨Z141,Z4332,Z141,Z141⟩,⟨(R Z1305 u90 90),Z5653,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2076,Z7146,Z2076,Z2076⟩,(R u128 Z2883 128)⟩,⟨⟨(R u78 Z503 78),Z4696,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1517,Z6148,Z1517,Z1517⟩,⟨(R u107 Z2270 107),(R Z7661 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3193 126)⟩,⟨⟨Z922,(R (R Z5240 u26 26) u90 90),Z922,Z922⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6745,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3505⟩,⟨⟨Z1078,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1078,Z1078⟩,⟨Z1890,(R Z6942 u70 70),Z1890,Z1890⟩,(R u113 Z2719 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,(R Z5567 u87 87),Z1123,Z1123⟩,⟨(R Z1990 u110 110),(R (R Z6980 u24 24) u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2776⟩,⟨⟨(R u65 Z237 65),(R (R Z4428 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1399,Z5761,Z1399,Z1399⟩,⟨Z2176,(R Z7425 u24 24),Z2176,Z2176⟩,(R u126 Z2983 126)⟩,⟨⟨(R u45 Z631 45),(R (R Z4969 u76 76) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u63 Z1576 63),Z6434,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2326 109),Z7748,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩,⟨⟨Z986,Z5319,Z986,Z986⟩,⟨Z1778,(R Z6821 u24 24),Z1778,Z1778⟩,(R u113 Z2602 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1164,(R (R Z5603 u26 26) u90 90),Z1164,Z1164⟩,⟨Z2035,Z7074,Z2035,Z2035⟩,(R Z2834 u127 127)⟩,⟨⟨Z326,(R (R Z4457 u26 26) u90 90),Z326,Z326⟩,⟨Z1432,Z5863,Z1432,Z1432⟩,⟨(R u43 Z2223 43),Z7534,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3052⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4992 u76 76),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1592 63),Z6586,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7797,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3392⟩,⟨⟨Z1018,(R Z5421 u87 87),Z1018,Z1018⟩,⟨Z1840,Z6849,Z1840,Z1840⟩,Z2651,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4200 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R (R Z5626 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u8 Z2058 8),(R Z7110 u24 24),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u1 Z414 1),Z4571,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,(R Z6050 u70 70),Z1493,Z1493⟩,⟨(R u107 Z2241 107),Z7620,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3102⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5222 u26 26) u87 87) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1659 80),(R Z6726 u70 70),(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2515 113),Z3463⟩,⟨⟨Z1037,Z5476,Z1037,Z1037⟩,⟨Z1876,(R Z6888 u70 70),Z1876,Z1876⟩,Z2677,Z3716⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4360,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1362,Z5674,Z1362,Z1362⟩,⟨Z2081,Z7150,Z2081,Z2081⟩,Z2889⟩,⟨⟨(R u43 Z522 43),(R Z4925 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z6302 u24 24),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u107 Z2276 107),(R Z7667 u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z933 u90 90),(R (R Z5244 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6783,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3519⟩,⟨⟨(R Z1091 u87 87),(R Z5522 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),(R Z6954 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2731,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R (R Z5588 u26 26) u90 90),Z1134,Z1134⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7003 u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,Z2783⟩,⟨⟨(R u8 Z260 8),(R (R Z4432 u26 26) u90 90),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1409,Z5774,Z1409,Z1409⟩,⟨Z2196,(R Z7431 u24 24),Z2196,Z2196⟩,Z2999⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4974 u76 76) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1580,(R Z6460 u24 24),Z1580,Z1580⟩,⟨(R u45 Z2331 45),Z7770,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3324⟩,⟨⟨Z992,(R Z5335 u87 87),Z992,Z992⟩,⟨Z1782,(R Z6826 u24 24),Z1782,Z1782⟩,(R u113 Z2613 113),Z3602⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4056 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1169 u24 24),(R (R Z5609 u26 26) u90 90),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2044,(R Z7083 u24 24),Z2044,Z2044⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R Z348 u72 72),Z4492,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1448,Z5978,Z1448,Z1448⟩,⟨(R u107 Z2227 107),(R Z7569 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u80 Z752 80),(R Z5007 u76 76),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6630,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2495 49),Z7805,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3412⟩,⟨⟨Z1022,(R (R Z5433 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1853,Z6853,Z1853,Z1853⟩,Z2662,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4207,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1279 u26 26),(R (R Z5634 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2062 8),(R Z7114 u24 24),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2873⟩,⟨⟨(R u65 Z443 65),Z4604,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1503,(R Z6068 u70 70),Z1503,Z1503⟩,⟨(R u43 Z2245 43),(R Z7647 u24 24),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5228 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1665 80),Z6734,(R u80 Z1665 80),(R u80 Z1665 80)⟩,(R u113 Z2521 113),Z3488⟩,⟨⟨Z1044,Z5494,Z1044,Z1044⟩,⟨Z1881,(R Z6896 u70 70),Z1881,Z1881⟩,(R u49 Z2682 49),Z3758⟩⟩,⟨⟨⟨Z183,(R Z4379 u87 87),Z183,Z183⟩,⟨Z1371,Z5699,Z1371,Z1371⟩,⟨Z2089,Z7160,Z2089,Z2089⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z554 107),(R Z4933 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z6336,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2301 45),(R Z7674 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨Z954,Z5265,Z954,Z954⟩,⟨Z1748,Z6793,Z1748,Z1748⟩,(R u113 Z2553 113),Z3536⟩,⟨⟨Z1100,(R Z5535 u87 87),Z1100,Z1100⟩,⟨Z1943,(R Z6965 u70 70),Z1943,Z1943⟩,Z2750,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u70 70),(R (R Z5593 u26 26) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z2020 u47 47),(R Z7014 u70 70),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2797⟩,⟨⟨(R u8 Z302 8),(R (R Z4446 u26 26) u90 90),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1413,Z5792,Z1413,Z1413⟩,⟨(R Z2203 u110 110),Z7462,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4981 u26 26) u76 76) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,(R Z6470 u24 24),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7778,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3333⟩,⟨⟨Z999,(R (R Z5344 u26 26) u90 90),Z999,Z999⟩,⟨(R u107 Z1815 107),Z6840,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2626,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1240,(R (R Z5613 u26 26) u90 90),Z1240,Z1240⟩,⟨Z2049,Z7092,Z2049,Z2049⟩,Z2846⟩,⟨⟨(R u8 Z354 8),Z4532,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1466,Z5994,Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R Z7574 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3085 128)⟩,⟨⟨Z776,(R Z5031 u76 76),Z776,Z776⟩,⟨Z1626,(R Z6713 u70 70),Z1626,Z1626⟩,(R u113 Z2507 113),Z3418⟩,⟨⟨Z1029,(R (R Z5437 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1862,Z6861,Z1862,Z1862⟩,Z2667,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4232,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1299,(R (R Z5640 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2066,Z7131,Z2066,Z2066⟩,Z2879⟩,⟨⟨Z463,Z4638,Z463,Z463⟩,⟨Z1513,(R Z6088 u70 70),Z1513,Z1513⟩,⟨(R u43 Z2249 43),(R Z7653 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z906,(R (R Z5236 u26 26) u90 90),Z906,Z906⟩,⟨(R u128 Z1669 128),Z6740,(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u49 Z2525 49),Z3495⟩,⟨⟨Z1067,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1067,Z1067⟩,⟨Z1886,(R Z6933 u70 70),Z1886,Z1886⟩,(R u113 Z2712 113),Z3762⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4404 u87 87),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1388,Z5719,Z1388,Z1388⟩,⟨(R Z2101 u72 72),(R Z7215 u24 24),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2942⟩,⟨⟨(R Z559 u76 76),(R Z4946 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z6404 u24 24),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7679 u24 24),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z960,Z5289,Z960,Z960⟩,⟨Z1768,Z6798,Z1768,Z1768⟩,(R u113 Z2557 113),Z3557⟩,⟨⟨Z1104,(R Z5544 u87 87),Z1104,Z1104⟩,⟨Z1962,(R (R Z6972 u24 24) u70 70),Z1962,Z1962⟩,(R u126 Z2762 126),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1115,(R Z5559 u87 87),Z1115,Z1115⟩,⟨Z1972,(R (R Z6977 u24 24) u70 70),Z1972,Z1972⟩,Z2773⟩,⟨⟨(R u65 Z231 65),(R (R Z4425 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1393,Z5743,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7411 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R Z590 u16 16),(R Z4962 u76 76),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1573,Z6422,Z1573,Z1573⟩,⟨(R u109 Z2323 109),Z7735,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3307 128)⟩,⟨⟨(R Z983 u87 87),(R (R Z5314 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1773,Z6812,Z1773,Z1773⟩,(R u49 Z2578 49),Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,(R (R Z5600 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2029,(R Z7028 u70 70),Z2029,Z2029⟩,(R u63 Z2807 63)⟩,⟨⟨(R u8 Z309 8),(R (R Z4454 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1423,Z5828,Z1423,Z1423⟩,⟨(R u43 Z2214 43),(R Z7507 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4986 u26 26) u76 76) u90 90),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1589,Z6570,Z1589,Z1589⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7788,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3375⟩,⟨⟨(R Z1014 u24 24),Z5399,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u107 Z1830 107),Z6845,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2645,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4100 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5621 u26 26) u90 90),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2055,Z7104,Z2055,Z2055⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4568,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1487,Z6008,Z1487,Z1487⟩,⟨(R u107 Z2238 107),Z7601,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5209 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1653,(R Z6721 u70 70),Z1653,Z1653⟩,(R u113 Z2512 113),Z3437⟩,⟨⟨Z1034,Z5454,Z1034,Z1034⟩,⟨Z1870,Z6872,Z1870,Z1870⟩,Z2674,Z3688⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4337,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1306,Z5658,Z1306,Z1306⟩,⟨Z2077,Z7147,Z2077,Z2077⟩,(R u128 Z2884 128)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4712,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1519,Z6160,Z1519,Z1519⟩,⟨(R u107 Z2271 107),(R Z7662 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R Z930 u90 90),(R (R Z5241 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6754,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2530 49),Z3506⟩,⟨⟨Z1088,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1088,Z1088⟩,⟨(R u45 Z1892 45),(R Z6943 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,(R Z5577 u87 87),Z1125,Z1125⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6986 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z4429 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,Z5765,Z1400,Z1400⟩,⟨Z2177,(R Z7428 u24 24),Z2177,Z2177⟩,(R u126 Z2984 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z4970 u76 76) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,Z6438,Z1577,Z1577⟩,⟨(R u109 Z2327 109),Z7754,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3320⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5327 u26 26) u87 87) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1779,(R Z6822 u24 24),Z1779,Z1779⟩,(R u113 Z2603 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1165,(R (R Z5604 u26 26) u90 90),Z1165,Z1165⟩,⟨Z2038,Z7076,Z2038,Z2038⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z341,(R (R Z4458 u26 26) u90 90),Z341,Z341⟩,⟨Z1433,(R Z5954 u70 70),Z1433,Z1433⟩,⟨(R u43 Z2224 43),Z7535,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3067⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4997 u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1599,Z6588,Z1599,Z1599⟩,⟨(R u49 Z2490 49),Z7798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3394⟩,⟨⟨Z1019,(R Z5423 u87 87),Z1019,Z1019⟩,⟨Z1849,Z6850,Z1849,Z1849⟩,Z2652,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4202 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1275 u26 26),(R (R Z5627 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2059 8),(R Z7111 u24 24),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2869⟩,⟨⟨(R u65 Z434 65),Z4592,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,(R (R Z6054 u24 24) u70 70),Z1494,Z1494⟩,⟨Z2242,(R Z7644 u24 24),Z2242,Z2242⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5223 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1660 128),(R Z6727 u70 70),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2516 113),Z3464⟩,⟨⟨Z1039,Z5481,Z1039,Z1039⟩,⟨Z1877,(R (R Z6889 u24 24) u70 70),Z1877,Z1877⟩,Z2679,Z3719⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R Z4369 u26 26) u87 87) u90 90),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1365,Z5677,Z1365,Z1365⟩,⟨Z2083,Z7152,Z2083,Z2083⟩,Z2893⟩,⟨⟨(R u43 Z530 43),(R Z4927 u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z6304 u24 24),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R Z2294 u76 76),(R Z7668 u24 24),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u126 (R Z3209 u110 110) 126)⟩,⟨⟨(R Z934 u90 90),Z5247,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1731,Z6784,Z1731,Z1731⟩,(R u113 Z2550 113),Z3521⟩,⟨⟨Z1093,(R Z5527 u87 87),Z1093,Z1093⟩,⟨(R u109 Z1930 109),(R Z6956 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2734,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1136,(R (R Z5589 u26 26) u90 90),Z1136,Z1136⟩,⟨Z1996,(R Z7005 u70 70),Z1996,Z1996⟩,Z2787⟩,⟨⟨(R u8 Z263 8),(R (R Z4436 u26 26) u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1410,Z5780,Z1410,Z1410⟩,⟨Z2197,Z7444,Z2197,Z2197⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4975 u76 76) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u63 Z1581 63),(R Z6462 u24 24),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u45 Z2334 45),Z7772,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩,⟨⟨Z993,(R Z5336 u87 87),Z993,Z993⟩,⟨Z1784,Z6829,Z1784,Z1784⟩,(R u113 Z2614 113),Z3604⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4069 u26 26) u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),(R (R Z5610 u26 26) u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2046,Z7087,Z2046,Z2046⟩,Z2840⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4494,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5982 u24 24),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2228 107),(R Z7570 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 Z755 80),(R Z5013 u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6638,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2496 49),Z7818,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3413⟩,⟨⟨Z1026,(R (R Z5434 u26 26) u90 90),Z1026,Z1026⟩,⟨Z1856,Z6856,Z1856,Z1856⟩,Z2663,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4220,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,(R (R Z5635 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2063,(R Z7115 u24 24),Z2063,Z2063⟩,(R u128 Z2874 128)⟩,⟨⟨(R u65 Z446 65),Z4612,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,(R Z6074 u70 70),Z1506,Z1506⟩,⟨(R u43 Z2246 43),(R Z7648 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z883,(R Z5230 u87 87),Z883,Z883⟩,⟨(R u128 Z1666 128),Z6735,(R u128 Z1666 128),(R u128 Z1666 128)⟩,Z2522,Z3489⟩,⟨⟨Z1063,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1063,Z1063⟩,⟨Z1882,(R Z6897 u70 70),Z1882,Z1882⟩,(R u49 Z2688 49),Z3759⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4380 u87 87),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1383,Z5709,Z1383,Z1383⟩,⟨Z2092,Z7163,Z2092,Z2092⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z556 107),(R Z4934 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u78 Z1548 78),Z6350,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2309 45),(R Z7675 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨Z957,Z5269,Z957,Z957⟩,⟨Z1754,(R Z6794 u24 24),Z1754,Z1754⟩,(R u113 Z2554 113),Z3540⟩,⟨⟨Z1101,(R Z5536 u87 87),Z1101,Z1101⟩,⟨Z1955,(R Z6966 u70 70),Z1955,Z1955⟩,(R Z2756 u62 62),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1146 u70 70),(R (R Z5594 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z2021 u47 47),(R Z7022 u70 70),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u63 Z2801 63)⟩,⟨⟨(R u8 Z303 8),(R (R Z4448 u26 26) u90 90),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1418,Z5807,Z1418,Z1418⟩,⟨(R Z2204 u110 110),Z7468,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4982 u26 26) u76 76) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u63 Z1585 63),(R Z6478 u24 24),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2435,Z7782,Z2435,Z2435⟩,Z3339⟩,⟨⟨Z1003,(R (R Z5347 u26 26) u90 90),Z1003,Z1003⟩,⟨(R u107 Z1818 107),Z6841,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4084 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1245,(R (R Z5614 u26 26) u90 90),Z1245,Z1245⟩,⟨Z2050,(R Z7095 u24 24),Z2050,Z2050⟩,Z2852⟩,⟨⟨(R u8 Z357 8),Z4540,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1467,Z5998,Z1467,Z1467⟩,⟨(R u107 Z2233 107),(R Z7576 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z5039 u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6716 u70 70),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2508 113),Z3432⟩,⟨⟨Z1030,(R (R Z5438 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1863,Z6863,Z1863,Z1863⟩,Z2669,Z3679⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4240,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1301 u90 90),(R (R Z5643 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2067 8),Z7134,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u128 Z2880 128)⟩,⟨⟨Z474,Z4640,Z474,Z474⟩,⟨Z1514,Z6118,Z1514,Z1514⟩,⟨(R u43 Z2251 43),(R Z7654 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z907 u26 26),(R (R Z5237 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6742,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,(R u49 Z2526 49),Z3496⟩,⟨⟨Z1068,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1068,Z1068⟩,⟨Z1887,(R (R Z6934 u24 24) u70 70),Z1887,Z1887⟩,(R u113 Z2713 113),Z3763⟩⟩,⟨⟨⟨Z194,(R Z4412 u87 87),Z194,Z194⟩,⟨Z1389,Z5721,Z1389,Z1389⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7229 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2946⟩,⟨⟨Z579,(R Z4947 u76 76),Z579,Z579⟩,⟨(R u126 Z1560 126),Z6406,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2319 109),(R Z7682 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z962,Z5295,Z962,Z962⟩,⟨Z1769,Z6800,Z1769,Z1769⟩,(R u113 Z2558 113),Z3561⟩,⟨⟨Z1105,(R Z5545 u87 87),Z1105,Z1105⟩,⟨Z1964,(R (R Z6973 u24 24) u70 70),Z1964,Z1964⟩,Z2763,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3843,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1119 u24 24),(R Z5561 u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,(R (R Z6978 u24 24) u70 70),Z1975,Z1975⟩,(R u126 Z2774 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z4426 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1397,Z5744,Z1397,Z1397⟩,⟨Z2155,Z7414,Z2155,Z2155⟩,(R u126 Z2973 126)⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4966 u26 26) u76 76) u87 87) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1574,Z6426,Z1574,Z1574⟩,⟨(R u109 Z2324 109),Z7737,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3308 128)⟩,⟨⟨(R Z984 u87 87),Z5316,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1774,(R Z6819 u24 24),Z1774,Z1774⟩,(R u49 Z2579 49),Z3582⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1162,(R (R Z5601 u26 26) u90 90),Z1162,Z1162⟩,⟨Z2032,(R Z7031 u70 70),Z2032,Z2032⟩,Z2816⟩,⟨⟨(R u8 Z310 8),(R (R Z4455 u26 26) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1430,Z5829,Z1430,Z1430⟩,⟨(R u43 Z2218 43),Z7513,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R (R Z4987 u26 26) u76 76) u90 90),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u63 Z1590 63),Z6578,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7791,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3378⟩,⟨⟨Z1016,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1016,Z1016⟩,⟨Z1833,Z6846,Z1833,Z1833⟩,Z2646,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4104 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5622 u26 26) u90 90),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2056 8),(R Z7108 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4569,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1488,Z6014,Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z7608,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5212,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1654 80),(R Z6723 u70 70),(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R u113 Z2513 113),Z3439⟩,⟨⟨Z1035,Z5465,Z1035,Z1035⟩,⟨Z1874,(R Z6886 u70 70),Z1874,Z1874⟩,Z2675,Z3708⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4338,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨Z2078,Z7148,Z2078,Z2078⟩,Z2885⟩,⟨⟨Z512,(R (R Z4923 u76 76) u87 87),Z512,Z512⟩,⟨Z1521,Z6182,Z1521,Z1521⟩,⟨(R u107 Z2273 107),(R Z7663 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R Z931 u90 90),(R (R Z5242 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z3510⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z5518 u26 26) u87 87) u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z6947 u24 24) u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R Z5578 u87 87),Z1128,Z1128⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6992 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,Z2779⟩,⟨⟨(R Z244 u70 70),(R (R Z4430 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1407,Z5769,Z1407,Z1407⟩,⟨Z2178,(R Z7429 u24 24),Z2178,Z2178⟩,(R u126 Z2989 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4971 u76 76) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,Z6442,Z1578,Z1578⟩,⟨(R (R u109 Z2328 109) u110 110),Z7756,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3321⟩,⟨⟨Z989,(R Z5330 u87 87),Z989,Z989⟩,⟨Z1780,(R Z6823 u24 24),Z1780,Z1780⟩,(R u113 Z2604 113),Z3598⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1166,(R (R Z5605 u26 26) u90 90),Z1166,Z1166⟩,⟨Z2041,Z7077,Z2041,Z2041⟩,(R Z2836 u87 87)⟩,⟨⟨Z344,(R (R Z4459 u26 26) u90 90),Z344,Z344⟩,⟨(R Z1435 u26 26),(R Z5956 u70 70),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R (R u43 Z2225 43) u47 47),Z7546,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5002 u76 76),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1610,Z6590,Z1610,Z1610⟩,⟨(R u49 Z2491 49),Z7803,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3395⟩,⟨⟨Z1020,(R (R Z5431 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1850,Z6851,Z1850,Z1850⟩,Z2660,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4204 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1276 u26 26),(R (R Z5629 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2060,(R Z7112 u24 24),Z2060,Z2060⟩,Z2870⟩,⟨⟨(R u65 Z437 65),Z4596,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,(R (R Z6056 u24 24) u70 70),Z1497,Z1497⟩,⟨(R u43 Z2243 43),(R Z7645 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5224 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z6728 u70 70),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u113 Z2517 113),Z3465⟩,⟨⟨Z1040,Z5482,Z1040,Z1040⟩,⟨Z1878,(R Z6891 u70 70),Z1878,Z1878⟩,Z2680,Z3735⟩⟩,⟨⟨⟨Z165,(R (R (R Z4370 u26 26) u87 87) u90 90),Z165,Z165⟩,⟨Z1368,Z5682,Z1368,Z1368⟩,⟨Z2086,Z7158,Z2086,Z2086⟩,(R u49 Z2898 49)⟩,⟨⟨(R u43 Z531 43),(R Z4930 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1543 u14 14) u62 62),Z6314,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2299 45),(R Z7671 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨Z936,Z5253,Z936,Z936⟩,⟨Z1742,Z6785,Z1742,Z1742⟩,(R u113 Z2551 113),Z3524⟩,⟨⟨(R Z1094 u87 87),(R Z5532 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z6959 u24 24) u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2737,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u70 70),(R (R Z5590 u26 26) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z2017 u47 47),(R Z7010 u70 70),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u63 Z2795 63)⟩,⟨⟨(R Z272 u14 14),(R (R Z4440 u26 26) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1411,Z5790,Z1411,Z1411⟩,⟨Z2201,Z7447,Z2201,Z2201⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4979 u26 26) u76 76) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1582 63),(R Z6466 u24 24),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7776,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3327⟩,⟨⟨Z997,(R (R Z5341 u26 26) u90 90),Z997,Z997⟩,⟨(R u43 Z1789 43),Z6833,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),(R (R Z5611 u26 26) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2047,Z7089,Z2047,Z2047⟩,Z2841⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4496,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5990,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u107 Z2229 107),(R Z7571 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3080⟩,⟨⟨(R u80 Z756 80),(R Z5018 u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6658,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2505 49),Z7834,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3415⟩,⟨⟨Z1027,(R (R Z5435 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,Z2664,Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4222,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1293,(R (R Z5638 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u8 Z2064 8),Z7122,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u128 Z2875 128)⟩,⟨⟨(R u65 Z449 65),Z4624,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,(R Z6078 u70 70),Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z7649 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z904 u26 26),(R Z5232 u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z6736 u24 24),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,(R u49 Z2523 49),Z3491⟩,⟨⟨Z1064,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1064,Z1064⟩,⟨Z1884,(R Z6898 u70 70),Z1884,Z1884⟩,(R u49 Z2694 49),Z3760⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4388 u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1385,Z5710,Z1385,Z1385⟩,⟨(R Z2099 u72 72),Z7164,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z557 107),(R (R Z4938 u76 76) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1553 78),Z6366,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2310 45),(R Z7676 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨Z958,Z5285,Z958,Z958⟩,⟨Z1755,Z6796,Z1755,Z1755⟩,(R u113 Z2555 113),Z3553⟩,⟨⟨Z1102,(R Z5537 u87 87),Z1102,Z1102⟩,⟨Z1956,(R Z6967 u70 70),Z1956,Z1956⟩,Z2757,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u70 70),(R (R Z5595 u26 26) u90 90),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2022 u47 47),(R Z7023 u70 70),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u63 Z2802 63)⟩,⟨⟨(R u8 Z305 8),(R (R Z4450 u26 26) u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1419,Z5818,Z1419,Z1419⟩,⟨(R Z2206 u110 110),Z7476,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4983 u26 26) u76 76) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1586,(R Z6480 u24 24),Z1586,Z1586⟩,⟨(R (R Z2456 u47 47) u64 64),Z7783,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3351⟩,⟨⟨Z1004,(R (R Z5348 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u107 Z1819 107),Z6842,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2633,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4088 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5618 u26 26) u90 90),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2051,Z7099,Z2051,Z2051⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u8 Z360 8),Z4541,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1468,Z6002,Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z7583,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5047 u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6717 u70 70),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2509 113),Z3433⟩,⟨⟨Z1031,(R (R Z5439 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1864,Z6869,Z1864,Z1864⟩,Z2670,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4244,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1302 u90 90),(R (R Z5644 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2068 8),Z7139,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u128 Z2881 128)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4676,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1515,(R Z6122 u24 24),Z1515,Z1515⟩,⟨(R u43 Z2252 43),(R Z7656 u24 24),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u128 (R u126 Z3185 126) 128)⟩,⟨⟨(R Z908 u26 26),(R (R Z5238 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6743,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,(R u49 Z2527 49),Z3498⟩,⟨⟨Z1076,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1076,Z1076⟩,⟨Z1888,(R Z6937 u70 70),Z1888,Z1888⟩,(R u113 Z2714 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4421 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1390,Z5722,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7261,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2960⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4953 u26 26) u76 76) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z6410,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u109 Z2320 109),Z7691,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z970,Z5304,Z970,Z970⟩,⟨Z1770,(R Z6806 u24 24),Z1770,Z1770⟩,Z2574,Z3572⟩,⟨⟨Z1112,(R Z5546 u87 87),Z1112,Z1112⟩,⟨Z1966,(R (R Z6974 u24 24) u70 70),Z1966,Z1966⟩,Z2764,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25156 ok25156)
