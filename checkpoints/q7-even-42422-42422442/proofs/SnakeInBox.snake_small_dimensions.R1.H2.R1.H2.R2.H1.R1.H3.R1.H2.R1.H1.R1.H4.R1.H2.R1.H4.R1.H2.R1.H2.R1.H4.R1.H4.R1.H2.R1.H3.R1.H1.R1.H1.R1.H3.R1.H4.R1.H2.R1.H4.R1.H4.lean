import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s28621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848736225869854) (lf 57349) (lf 57349)) (node (lf 8707709976289488437388) (lf 9372063014101892137072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728711) (lf 114359142055956) (lf 1728711) (lf 1728711)) (node (lf 112434676543674628493180980) (lf 936856487383924804) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11610988683) (lf 1144050657881211000) (lf 11610988683) (lf 11610988683)) (node (lf 6936804533563976614036) (lf 792710503452475400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 138553499295956) (lf 1062952876890751036) (lf 138553499295956) (lf 138553499295956)) (lf 2072701)) (node (node (lf 14564139169) (lf 9297933719155262193694) (lf 14564139169) (lf 14564139169)) (node (lf 565315) (lf 792721504743063564) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 8781496947082539794470) (lf 15638257863) (lf 15638257863)) (lf 3162411)) (node (node (lf 15637733541) (lf 8265042163909842763828) (lf 15637733541) (lf 15637733541)) (node (lf 131405532717199) (lf 134149814779916) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523751535) (lf 8781587024572645507120) (lf 8523751535) (lf 8523751535)) (lf 3178861))) (node (node (node (lf 1335443) (lf 1144021518340046878) (lf 1335443) (lf 1335443)) (node (lf 7583703085) (lf 14966423564) (lf 7583703085) (lf 7583703085)) (node (lf 8120901705) (lf 792724804620124198) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513108) (lf 8781713142954398154832) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14027071631) (lf 954857684640038940) (lf 14027071631) (lf 14027071631)) (node (lf 1515701) (lf 97867272699912) (lf 1515701) (lf 1515701)) (node (lf 123709622460577) (lf 1071986464424575084) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054572732)) (node (node (lf 33537051025429) (lf 7822347315643144585246) (lf 33537051025429) (lf 33537051025429)) (node (lf 15503794375) (lf 7674584201973245181964) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803303) (lf 8560090984400371990570) (lf 136905372803303) (lf 136905372803303)) (lf 3440961)) (node (node (lf 15772000427) (lf 8855446060660679245876) (lf 15772000427) (lf 15772000427)) (node (lf 7584096337) (lf 12751847438) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788341966) (lf 107764085456946) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1144013269854871604) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 950362886608748582) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007691) (lf 1062942981286101034) (lf 1007691) (lf 1007691)) (lf 2039929)) (node (node (lf 12013707411) (lf 1008916274136809500) (lf 12013707411) (lf 12013707411)) (node (lf 16845791403) (lf 11408850952) (lf 16845791403) (lf 16845791403)) (node (lf 1892547) (lf 6936768495413189017636) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 9298275992726942973982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769540) (lf 6936768482219049484300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288176133265261412394) (lf 8781695107665167712298) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440975)) (node (node (lf 33538393350157) (lf 9371900862525073948744) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728707) (lf 10738630676) (lf 1728707) (lf 1728707)) (node (lf 13577312605488242360368) (lf 12752191544) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 139651063988259))) (node (node (node (lf 145140366778372) (lf 1117009268907638868) (lf 145140366778372) (lf 145140366778372)) (node (lf 64324987297813) (lf 12617146428) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056347) (lf 936846589766008882) (lf 2056347) (lf 2056347)) (lf 1121530463204868280)) (node (node (lf 117110136283269) (lf 1080987063388209180) (lf 117110136283269) (lf 117110136283269)) (node (lf 11658900734476825231388) (lf 13959299080) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852564517) (lf 103365099356196) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 10773348923200854310916) (lf 9298086849239174463532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124504285802479684) (lf 7674692288364302270476) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 110016824881924623630630956) (lf 9002839867066505691184) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408225)) (node (node (lf 130304812884139) (lf 9150593983432754987092) (lf 130304812884139) (lf 130304812884139)) (node (lf 9003002018649834406036) (lf 6936777493816350752788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 1071961177536184380) (lf 7852679219) (lf 7852679219)) (lf 123151745310748)))) (node (node (node (node (lf 1106053) (lf 1008895937332641822) (lf 1106053) (lf 1106053)) (node (lf 3288653839) (lf 116009215295500) (lf 3288653839) (lf 3288653839)) (node (lf 2023647) (lf 130851816718356) (lf 2023647) (lf 2023647)) (node (lf 139104664576213) (lf 15839248492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080497671) (lf 810734797835190300) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424645268) (lf 1062926485121237000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778271) (lf 130854635700334) (lf 778271) (lf 778271)) (lf 14020088513050675216444)) (node (node (lf 118759605059732) (lf 8264952079822667284510) (lf 118759605059732) (lf 118759605059732)) (node (lf 1613893) (lf 882793497290637324) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 12416589989) (lf 9371846808334429126708) (lf 12416589989) (lf 12416589989)) (node (lf 8781650092566125297806) (lf 936836692953399310) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 8781695110963702595632) (lf 8523735119) (lf 8523735119)) (lf 3457393))) (node (node (node (lf 872488965) (lf 927840484519739427) (lf 872488965) (lf 872488965)) (node (lf 1974449) (lf 116010289201200) (lf 1974449) (lf 1974449)) (node (lf 1777877) (lf 936839992696242214) (lf 1777877) (lf 1777877)) (node (lf 9298262528114529304756) (lf 8781713156148537688168) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14027202701) (lf 1135001672419213340) (lf 14027202701) (lf 14027202701)) (node (lf 12819341491) (lf 127554087092232) (lf 12819341491) (lf 12819341491)) (node (lf 1013431976714698912) (lf 16375873652) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2089087)) (node (node (lf 10478164998020038606868) (lf 8265096195010743402526) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8486430125394151096454) (lf 90169349013516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 8707691958588081111082) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 33538393350187) (lf 9150666023434607001652) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448521) (lf 8781695092272004923406) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946257) (lf 8781695112063214223410) (lf 62129856946257) (lf 62129856946257)) (lf 3375485))) (node (node (node (lf 1006706695) (lf 1080973874818842696) (lf 1006706695) (lf 1006706695)) (node (lf 29140480991253) (lf 1062965522348212272) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 828759099197292592) (lf 1810643) (lf 1810643)) (lf 13872496543863466033208)) (node (node (lf 29139004465171) (lf 1144024264971190300) (lf 29139004465171) (lf 29139004465171)) (node (lf 1126004373065121946) (lf 1062946276330831880) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1990851) (lf 96768029491236) (lf 1990851) (lf 1990851)) (lf 3178761)) (node (node (lf 1843361) (lf 9150395803058917769260) (lf 1843361) (lf 1843361)) (node (lf 1044953874766045382) (lf 8781442889593360089100) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906726059) (lf 130853293113386) (lf 15906726059) (lf 15906726059)) (lf 3375445)) (node (node (lf 59927477723173) (lf 8265096221399022469198) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 6936714443421567451156) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 8560226100085774745656) (lf 132507192107185) (lf 132507192107185)) (lf 94568939094044))) (node (node (node (lf 10403029131) (lf 1080987068958376032) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995749) (lf 950373883738456132) (lf 103915996995749) (lf 103915996995749)) (node (lf 794717) (lf 11946688562) (lf 794717) (lf 794717)) (lf 8389615723)) (node (node (lf 188423) (lf 1117024657037197340) (lf 188423) (lf 188423)) (node (lf 139100905971885) (lf 15972810760) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638241477) (lf 8707800041680603316260) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 12148056197) (lf 9298113870836938735660) (lf 12148056197) (lf 12148056197)) (node (lf 12249124504285399777292) (lf 12751831052) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 139104396091621) (lf 8707709976285125509168) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)) (node (node (lf 103915728511117) (lf 9298239993616737894484) (lf 103915728511117) (lf 103915728511117)) (node (lf 974937) (lf 97866467393556) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 8560172059089269456956) (lf 16443662515) (lf 16443662515)) (lf 136350381572124)))) (node (node (node (node (lf 1597573) (lf 1080950779504255006) (lf 1597573) (lf 1597573)) (node (lf 7449436199) (lf 950362884863918092) (lf 7449436199) (lf 7449436199)) (node (lf 2023575) (lf 846766900637040676) (lf 2023575) (lf 2023575)) (node (lf 139104933028053) (lf 8781587035567761784900) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671480967) (lf 1008893184392282140) (lf 10671480967) (lf 10671480967)) (node (lf 1396180759429398550) (lf 792711602964119560) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 1826975) (lf 13154648132) (lf 1826975) (lf 1826975)) (lf 139105067245757)) (node (node (lf 2080612379) (lf 9371756724247253647390) (lf 2080612379) (lf 2080612379)) (node (lf 1026937276696404162) (lf 10738565132) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 101166882275492) (lf 9150512901047276126260) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465225) (lf 90169483231246) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 130853695766576) (lf 132507192058063) (lf 132507192058063)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 1008905283517022260) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 950356289404665892) (lf 12148170899) (lf 12148170899)) (node (lf 16711885001) (lf 11141382182) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 130857722298476) (lf 991351) (lf 991351))) (node (node (lf 114361021612172) (lf 954862082686615580) (lf 114361021612172) (lf 114361021612172)) (node (lf 12685041835) (lf 747687700647411720) (lf 12685041835) (lf 12685041835)) (node (lf 106994141370981130044981282) (lf 6789167521225479897124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118)) (node (node (lf 10551960965571011592206) (lf 9371900839435329765406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 6567806579146423091212) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 103365502009386) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 24741897609229) (lf 9372062981116543303732) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 747685509006147604) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 129754318340146) (lf 62129856716849) (lf 62129856716849)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 954876383787122766) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 950373882530496562) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827019) (lf 936845490254381104) (lf 1827019) (lf 1827019)) (lf 136905641238745)) (node (node (lf 10182981059645083369476) (lf 1117005965339246620) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074925) (lf 12348489736) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 97867541135396) (lf 7315726437) (lf 7315726437)) (lf 3326217)) (node (node (lf 1351843) (lf 8265042159511796252716) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 97865930522636) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 7674647272159237783600) (lf 15772246187) (lf 15772246187)) (lf 3490133)) (node (node (lf 90673421238059478307651596) (lf 9371900865823608832078) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307415701) (lf 91269397528596) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 8781713129760258621496) (lf 132507057660081) (lf 132507057660081)) (lf 107214463729692))) (node (node (node (lf 11476787339) (lf 1135030264486920288) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 1062965524495695952) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369941) (lf 936849888300892216) (lf 8389369941) (lf 8389369941)) (lf 16980599027)) (node (node (lf 10671546515) (lf 1144050653250650140) (lf 10671546515) (lf 10671546515)) (node (lf 4094107697) (lf 6493893502061884063756) (lf 4094107697) (lf 4094107697)) (node (lf 15906676901) (lf 8781713118765142343716) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 8412526040113556504708) (lf 9371954890327439704108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929465414) (lf 8560226075896518934540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 936853187909517360) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309923)) (node (node (lf 130304812884133) (lf 9372081013107238862932) (lf 130304812884133) (lf 130304812884133)) (node (lf 581655) (lf 101165002326036) (lf 581655) (lf 581655)) (node (lf 66528306159701) (lf 8781587031169715273788) (lf 66528306159701) (lf 66528306159701)) (lf 139648916504604)))) (node (node (node (node (lf 1597575) (lf 1116979577060089886) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 950373879980359692) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 1062939682751217700) (lf 5973385289) (lf 5973385289)) (node (lf 136905641074869) (lf 134153572876356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10805698701) (lf 1144001175226662940) (lf 10805698701) (lf 10805698701)) (node (lf 466997) (lf 90170691190792) (lf 466997) (lf 466997)) (node (lf 1585320401457348696) (lf 13959954512) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104664395965)) (node (node (lf 10671579275) (lf 8855337962174994251806) (lf 10671579275) (lf 10671579275)) (node (lf 1026937276495052932) (lf 6567779557548658819084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040712) (lf 6936768498711723900970) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3277117)) (node (node (lf 127555698294948) (lf 8855392017465150701620) (lf 127555698294948) (lf 127555698294948)) (node (lf 62127843434569) (lf 101164599672846) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 9002857882564526833714) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 1116999922052169780) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1062965521542905892) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 846770199171924010) (lf 1007709) (lf 1007709)) (lf 16712130791)) (node (node (lf 3422724115) (lf 1135006070465789980) (lf 3422724115) (lf 3422724115)) (node (lf 12819259563) (lf 11140382728) (lf 12819259563) (lf 12819259563)) (node (lf 1876163) (lf 9002776810074652622884) (lf 1876163) (lf 1876163)) (lf 1148553160883421374)) (node (node (lf 8191075032088930599054) (lf 9371954882630858309662) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874249) (lf 8707628891700623392780) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 107763548586026) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457353)) (node (node (lf 59926403964941) (lf 8265096218100487585864) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898670280) (lf 828750302298963988) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129454063665) (lf 103366441533496) (lf 62129454063665) (lf 62129454063665)) (lf 3441023))) (node (node (node (lf 145136138895364) (lf 1135020368882270286) (lf 145136138895364) (lf 145136138895364)) (node (lf 64325255864341) (lf 14161477688) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056403) (lf 1098975076840013872) (lf 2056403) (lf 2056403)) (lf 1121531563521933496)) (node (node (lf 117110136283283) (lf 1080980466318344220) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 12616957960) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 101166076067876) (lf 7852630117) (lf 7852630117)) (lf 3293453)) (node (node (lf 1351717) (lf 9371846803936382615596) (lf 1351717) (lf 1351717)) (node (lf 7315529797) (lf 8560117989505461846028) (lf 7315529797) (lf 7315529797)) (node (lf 8389533805) (lf 6936804530807277813808) (lf 8389533805) (lf 8389533805)) (lf 3490135)) (node (node (lf 103915460059301) (lf 9371954909019137376334) (lf 103915460059301) (lf 103915460059301)) (node (lf 134705007206549) (lf 6567833605142233874452) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919390896) (lf 882809993186279484) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 116559171977244))) (node (node (node (lf 1155085) (lf 1135043453861691427) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 15973638254) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369885) (lf 12349341752) (lf 8389369885) (lf 8389369885)) (lf 17114816747)) (node (node (lf 12416458903) (lf 7822194193255813709854) (lf 12416458903) (lf 12416458903)) (node (lf 21475328048) (lf 81373255860236) (lf 21475328048) (lf 21475328048)) (node (lf 7449944167) (lf 93469628776486) (lf 7449944167) (lf 7449944167)) (lf 3227941)) (node (node (lf 15503515783) (lf 9372062976718496792620) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644899552838074382) (lf 127552744914956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 8707746005082144538672) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3228009)) (node (node (lf 8707709976289488486564) (lf 9298276029010826690656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827033) (lf 12751896596) (lf 1827033) (lf 1827033)) (node (lf 66528306045013) (lf 8781713131959281877052) (lf 66528306045013) (lf 66528306045013)) (lf 878296495940796446))))) (node (node (node (node (node (lf 90119) (lf 954852741804097566) (lf 90119) (lf 90119)) (node (lf 3288686631) (lf 9372081028500401651824) (lf 3288686631) (lf 3288686631)) (node (lf 2023635) (lf 127553281785876) (lf 2023635) (lf 2023635)) (node (lf 139104933028083) (lf 1062963874020294736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11610988677) (lf 1144052854756982908) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 828739301008310280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794719) (lf 1098981673909780540) (lf 794719) (lf 794719)) (lf 68727329366077)) (node (node (lf 101165808402580) (lf 9371720695450234617886) (lf 101165808402580) (lf 101165808402580)) (node (lf 1614019) (lf 801728703997820940) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 103365233573926) (lf 15638257831) (lf 15638257831)) (lf 3244331)) (node (node (lf 12416589991) (lf 8855337974269622157364) (lf 12416589991) (lf 12416589991)) (node (lf 131405532684431) (lf 855765302590472206) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 9002947953457562779696) (lf 7584211023) (lf 7584211023)) (lf 3285391))) (node (node (node (lf 1597587) (lf 927848737165393964) (lf 1597587) (lf 1597587)) (node (lf 1450157) (lf 950356287928270862) (lf 1450157) (lf 1450157)) (node (lf 15101272277) (lf 801732003874881574) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618513076) (lf 129756331606096) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14027202703) (lf 1008900880973791260) (lf 14027202703) (lf 14027202703)) (node (lf 16711622837) (lf 101165807632392) (lf 16711622837) (lf 16711622837)) (node (lf 1013431976714764496) (lf 1099008062188847212) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548160517701820)) (node (node (lf 33537050976269) (lf 8265069173412979130398) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490512007) (lf 8707601870102859120652) (lf 13490512007) (lf 13490512007)) (node (lf 16175145191) (lf 8707664936990316838954) (lf 16175145191) (lf 16175145191)) (lf 3473729)) (node (node (lf 1053936882281627786) (lf 9150593965840568942644) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192777) (lf 8781532962685419290638) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 8560226096787239862322) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 1144021519816441908) (lf 13221798021) (lf 13221798021)) (node (lf 33538661834789) (lf 14161362986) (lf 33538661834789) (lf 33538661834789)) (node (lf 614427) (lf 1098971778305130538) (lf 614427) (lf 614427)) (lf 66528306077753)) (node (node (lf 12013723795) (lf 1080973869248479260) (lf 12013723795) (lf 12013723795)) (node (lf 855787295240175770) (lf 882802288551657480) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990891) (lf 8707655926492527198244) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 1319071) (lf 9372062969021915398174) (lf 1319071) (lf 1319071)) (node (lf 972891882211819716) (lf 7231916387398939181068) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040960235) (lf 9003056036550084984874) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 59927477755949) (lf 8855446071655795523656) (lf 59927477755949) (lf 59927477755949)) (node (lf 1990867) (lf 6272631656766815633428) (lf 1990867) (lf 1990867)) (node (lf 13577312604388730732592) (lf 7674728341350577111096) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 89620801110044))) (node (node (node (lf 1006739467) (lf 1135023667417153620) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593222676) (lf 14161510460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956932425629850) (lf 1044932980823097394) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056315)) (node (node (lf 954862087049461892) (lf 1117015860944044060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 1071984262045827080) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 12752027684) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 12148121765) (lf 8265096202707324796972) (lf 12148121765) (lf 12148121765)) (node (lf 12249052440094292082700) (lf 8707709956493916209164) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 139104396091627) (lf 101166881374256) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)) (node (node (lf 130303739125901) (lf 9298167936022699835476) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 7674647256766074994708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111830139851395719213236274) (lf 1098982775300456508) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 123158389325852)))) (node (node (node (node (lf 1138821) (lf 1008893184392585246) (lf 1138821) (lf 1138821)) (node (lf 7449485351) (lf 122606285062156) (lf 7449485351) (lf 7449485351)) (node (lf 1826967) (lf 134150351650836) (lf 1826967) (lf 1826967)) (node (lf 139104664576181) (lf 15973466222) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301854223) (lf 900806791724777500) (lf 5301854223) (lf 5301854223)) (node (lf 3825623079) (lf 9395339272) (lf 3825623079) (lf 3825623079)) (node (lf 1843423) (lf 1556640) (lf 1843423) (lf 1843423)) (lf 14020088513050138345532)) (node (node (lf 118759605141654) (lf 8855247890182446678046) (lf 118759605141654) (lf 118759605141654)) (node (lf 5704851525) (lf 936836692819181580) (lf 5704851525) (lf 5704851525)) (node (lf 16577781927) (lf 9003056034351061729318) (lf 16577781927) (lf 16577781927)) (lf 3227955)) (node (node (lf 15637815461) (lf 7822347327737772490804) (lf 15637815461) (lf 15637815461)) (node (lf 8781650092566125265038) (lf 1071944681774759950) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 127555160834096) (lf 140203907735787) (lf 140203907735787)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 927840484519862324) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 122607358967856) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 1044926383753330726) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040562678857908) (lf 129757942218856) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14027202721) (lf 1144008871808172060) (lf 14027202721) (lf 14027202721)) (node (lf 12819341483) (lf 129753110380552) (lf 12819341483) (lf 12819341483)) (node (lf 1013431976446263456) (lf 91270471270436) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1720444884832141406)) (node (node (lf 10478164998020038606860) (lf 8855392005370522796062) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1646665) (lf 8560036924712169029644) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 101166478721066) (lf 16175145189) (lf 16175145189)) (lf 3195205)) (node (node (lf 26941055131661) (lf 9298239976024551850036) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 127552879132686) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 127555295051826) (lf 62129856946225) (lf 62129856946225)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 1117002671837872200) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 1071972721602969648) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 846773497706807344) (lf 1810635) (lf 1810635)) (lf 13872496543862660726840)) (node (node (lf 29139004465157) (lf 954876376337989660) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126003272882405530) (lf 1071953475719790600) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990819) (lf 6936777502612443775012) (lf 1990819) (lf 1990819)) (lf 3211529)) (node (node (lf 303139) (lf 9297969755648862617644) (lf 303139) (lf 303139)) (node (lf 1044953874766045380) (lf 96766418878476) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16846282987) (lf 134151828045866) (lf 16846282987) (lf 16846282987)) (lf 3391829)) (node (node (lf 59926403915789) (lf 8855392031758801862734) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 8707601874500905631764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 9002947957855609290808) (lf 132507192074449) (lf 132507192074449)) (lf 94562496643100))) (node (node (node (lf 11476770955) (lf 1117015863829921888) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 1062965523690389572) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 846777895753318456) (lf 8389402717) (lf 8389402717)) (lf 8523833459)) (node (node (lf 1237139) (lf 1135039055815114780) (lf 1237139) (lf 1237139)) (node (lf 138551150149804) (lf 16375513096) (lf 138551150149804) (lf 138551150149804)) (node (lf 15638241445) (lf 8781587017975575740452) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 15369412773) (lf 8855446056262632734764) (lf 15369412773) (lf 15369412773)) (node (lf 12249124504285802430476) (lf 7674728317161321299980) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 132507057823917) (lf 8781496952580097933360) (lf 132507057823917) (lf 132507057823917)) (lf 3539297)) (node (node (lf 130304812916909) (lf 9372026969911710318676) (lf 130304812916909) (lf 130304812916909)) (node (lf 729111) (lf 6936804515414115024916) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 107764756545596) (lf 16577880243) (lf 16577880243)) (lf 136352529055772)))) (node (node (node (node (lf 1138823) (lf 1080971123556745246) (lf 1138823) (lf 1138823)) (node (lf 7449436175) (lf 116011228561420) (lf 7449436175) (lf 7449436175)) (node (lf 9076798002143725928598) (lf 882795697656070180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028021) (lf 114362363281476) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706439) (lf 1080950779503951900) (lf 13892706439) (lf 13892706439)) (node (lf 1396180759429300246) (lf 1071934784021839880) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 1843297) (lf 1044949473497514064) (lf 1843297) (lf 1843297)) (lf 139105067180221)) (node (node (lf 2080595987) (lf 7600959365160463040542) (lf 2080595987) (lf 2080595987)) (node (lf 954873085387358340) (lf 6125057699778824273932) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642341) (lf 134151559610406) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 1044936280432230564) (lf 9298086853637220974644) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6510223439) (lf 7231916388498450808846) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735759) (lf 134152230699056) (lf 140203907735759) (lf 140203907735759)) (lf 3195253))) (node (node (node (lf 4630618117) (lf 1008913530995081268) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 950362886474530852) (lf 16308936883) (lf 16308936883)) (node (lf 1777865) (lf 792727003643379754) (lf 1777865) (lf 1777865)) (node (lf 1040503) (lf 134156257230956) (lf 1040503) (lf 1040503))) (node (node (lf 936845490254889100) (lf 1008905279020367900) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 12685041819) (lf 882795691481792520) (lf 12685041819) (lf 12685041819)) (node (lf 1892581) (lf 6936741473815424745508) (lf 1892581) (lf 1892581)) (lf 1148555360443678942)) (node (node (lf 1288081172555055126) (lf 8855446048566051340318) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 44535120437257) (lf 6789167508031340363788) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081641) (lf 12752076842) (lf 16712081641) (lf 16712081641)) (lf 3375433)) (node (node (lf 59926403964965) (lf 9372080995515052818484) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 765699907515662356) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 130853829984306) (lf 62129722695761) (lf 62129722695761)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1008919579315667022) (lf 11208417415) (lf 11208417415)) (node (lf 64325524332597) (lf 14161428530) (lf 64325524332597) (lf 64325524332597)) (node (lf 2056415) (lf 1044931881311469616) (lf 2056415) (lf 2056415)) (lf 136905641238713)) (node (node (lf 83418980840616371454885892) (lf 1135020364117164060) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094074909) (lf 882808885621522440) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 6936804524210208047140) (lf 7852597349) (lf 7852597349)) (lf 3178765)) (node (node (lf 1368227) (lf 8855337969871575646252) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 6936804511016068513804) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 8560090987698906873904) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539285)) (node (node (lf 103915728511147) (lf 8855446074954330406990) (lf 103915728511147) (lf 103915728511147)) (node (lf 134704738771093) (lf 6567806583544469602324) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 9003074058645175894072) (lf 132506789224625) (lf 132506789224625)) (lf 109962102112284))) (node (node (node (lf 13624270987) (lf 1144037461594194016) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 14161674320) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241820701) (lf 1044936279357980728) (lf 6241820701) (lf 6241820701)) (lf 16980599019)) (node (node (lf 10671546503) (lf 1144052852273938460) (lf 10671546503) (lf 10671546503)) (node (lf 175925887434800) (lf 8781289767206029213708) (lf 175925887434800) (lf 175925887434800)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 1368103) (lf 9150666019036560490540) (lf 1368103) (lf 1368103)) (node (lf 100948774286038799349235726) (lf 8707800028486463782924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167084) (lf 12752126000) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342691)) (node (node (lf 130303739076749) (lf 9150666047623862812768) (lf 130303739076749) (lf 130303739076749)) (node (lf 974871) (lf 855787293226008596) (lf 974871) (lf 974871)) (node (lf 66528306159669) (lf 114361826410556) (lf 66528306159669) (lf 66528306159669)) (lf 139651063988252)))) (node (node (node (node (lf 1204363) (lf 1116999920575774750) (lf 1204363) (lf 1204363)) (node (lf 401453) (lf 1004417075508805644) (lf 401453) (lf 401453)) (node (lf 8120901717) (lf 1071946882005975076) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 8707908152260916215888) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879440525) (lf 810742494416699420) (lf 11879440525) (lf 11879440525)) (node (lf 8120639541) (lf 91270202834952) (lf 8120639541) (lf 8120639541)) (node (lf 1585320401457348688) (lf 1062977066146562152) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104127525053)) (node (node (lf 1302683) (lf 9150485867354883948574) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 6789140486433576091660) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 8707655929791062081578) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3350935)) (node (node (lf 1400875) (lf 9150539922645040398388) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 103363622961166) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 103366038880306) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 1135014320561684532) (lf 11074117765) (lf 11074117765)) (node (lf 33538930286643) (lf 14161313828) (lf 33538930286643) (lf 33538930286643)) (node (lf 761883) (lf 882798996190953514) (lf 761883) (lf 761883)) (lf 17114783987)) (node (node (lf 3422740499) (lf 1144013269854748700) (lf 3422740499) (lf 3422740499)) (node (lf 12819194011) (lf 882798990016725000) (lf 12819194011) (lf 12819194011)) (node (lf 1876131) (lf 93469494558756) (lf 1876131) (lf 1876131)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104918) (lf 9150666011339979096094) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877828) (lf 93467883945996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 8560226092389193351210) (lf 7449976939) (lf 7449976939)) (lf 3375437)) (node (node (lf 33538393350181) (lf 8855392028460266979400) (lf 33538393350181) (lf 33538393350181)) (node (lf 696403) (lf 846764700808478740) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 882809992917844024) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473791))) (node (node (node (lf 1188989884648439812) (lf 1144027568137027662) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33538661720085) (lf 14966784056) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728667) (lf 11812470832) (lf 1728667) (lf 1728667)) (lf 1121531563521802424)) (node (node (lf 12147925125) (lf 1117009263874179100) (lf 12147925125) (lf 12147925125)) (node (lf 8389107741) (lf 1062957271447273480) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 7674692301558441803812) (lf 7315693637) (lf 7315693637)) (lf 3178773)) (node (node (lf 29140078338053) (lf 8265069181109560524844) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436383245) (lf 8707691942095406694412) (lf 5436383245) (lf 5436383245)) (node (lf 68727060930605) (lf 855785096081768496) (lf 68727060930605) (lf 68727060930605)) (lf 3539287)) (node (node (lf 95119232770189) (lf 9150666037728258162766) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 6789194534027151147028) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 936853188714823740) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 116561319460892))) (node (node (node (lf 1946263563) (lf 1135043453861691459) (lf 1946263563) (lf 1946263563)) (node (lf 134702859460773) (lf 16376291444) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101305045) (lf 882808891795603516) (lf 15101305045) (lf 15101305045)) (lf 2089211)) (node (node (lf 12416458901) (lf 8264916051025648255006) (lf 12416458901) (lf 12416458901)) (node (lf 21475295280) (lf 738678309214519308) (lf 21475295280) (lf 21475295280)) (node (lf 7047274535) (lf 7674638259462424887334) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 126455045701766) (lf 9372080991117006307372) (lf 126455045701766) (lf 126455045701766)) (node (lf 131405666967755) (lf 8781713105571002810380) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399366828) (lf 107763951239216) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3309929)) (node (node (lf 8707655931444491223180) (lf 9372063005305799114848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777863) (lf 107762072190996) (lf 1777863) (lf 1777863)) (node (lf 66528305913909) (lf 129754989428796) (lf 66528305913909) (lf 66528305913909)) (lf 810737553727979550))))) (node (node (node (node (node (lf 155659) (lf 954870333990141982) (lf 155659) (lf 155659)) (node (lf 3288686607) (lf 9372081032898448162936) (lf 3288686607) (lf 3288686607)) (node (lf 1728663) (lf 9003074038853966594068) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 13960200272) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 94567463469188) (lf 1144052856904466556) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 882782497342062600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778319) (lf 12617777212) (lf 778319) (lf 778319)) (lf 14020088513050675347548)) (node (node (lf 118757994446996) (lf 7379508364282998194206) (lf 118757994446996) (lf 118757994446996)) (node (lf 1630403) (lf 828750301762093068) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 12752044070) (lf 16577847527) (lf 16577847527)) (lf 3391789)) (node (node (lf 15637815463) (lf 9150485879449511854132) (lf 15637815463) (lf 15637815463)) (node (lf 8781650092566125297862) (lf 81373390077966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960527) (lf 114361021104176) (lf 7449960527) (lf 7449960527)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 1008900885470511148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686381) (lf 14161182740) (lf 16174686381) (lf 16174686381)) (node (lf 14564368585) (lf 828753601639153702) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618382004) (lf 130855843250256) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11879587981) (lf 1080958476085461020) (lf 11879587981) (lf 11879587981)) (node (lf 16711622837) (lf 103364830920712) (lf 16711622837) (lf 16711622837)) (node (lf 8302034753247350751392) (lf 15839002732) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9335178535360133824700)) (node (node (lf 10478020865789331144716) (lf 8855364983772758523934) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15503843527) (lf 8781388846397831544844) (lf 15503843527) (lf 15503843527)) (node (lf 16712016103) (lf 97867943788586) (lf 16712016103) (lf 16712016103)) (lf 3506497)) (node (node (lf 1417261) (lf 9298167918430513791028) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 107761669537806) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 9002947954557074407474) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 882795696851353733) (lf 927851487487967304) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 33538661834773) (lf 14966669354) (lf 33538661834773) (lf 33538661834773)) (node (lf 1007643) (lf 11409817642) (lf 1007643) (lf 1007643)) (lf 13872496543863466164312)) (node (node (lf 7748434236364146507923) (lf 1117002666804314140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065187498) (lf 936845484885409800) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925315) (lf 8781442902787499622436) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 15100813471) (lf 9372080983420424912926) (lf 15100813471) (lf 15100813471)) (node (lf 1044949476249747652) (lf 7674638245168773726220) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846266603) (lf 127554758180906) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 59926672416781) (lf 9298167929425630068808) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728659) (lf 6567779561946705330196) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 8560172056890246201400) (lf 132507192107241) (lf 132507192107241)) (lf 107212987154460))) (node (node (node (lf 2885787659) (lf 1144030866671910996) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740181) (lf 14966816828) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 1062947379332612146) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 1237015) (lf 1135030259721961500) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1071986461069115400) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 8781532974780047196196) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 11611185285) (lf 8855392013067104190508) (lf 11611185285) (lf 11611185285)) (node (lf 12249124497688330010636) (lf 103363488743436) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 132507057873069) (lf 7674692308155511570480) (lf 132507057873069) (lf 132507057873069)) (lf 3473761)) (node (node (lf 103915728511141) (lf 9371954912317672259668) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 8707664924895688933396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 12752224316) (lf 16577896691) (lf 16577896691)) (lf 131952334995484)))) (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 7449485327) (lf 950349690724188172) (lf 7449485327) (lf 7449485327)) (node (lf 2023623) (lf 765702107344224292) (lf 2023623) (lf 2023623)) (node (lf 134706483601589) (lf 16376119412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671480971) (lf 927828389891653660) (lf 10671480971) (lf 10671480971)) (node (lf 1396146674166186006) (lf 87970459795464) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1827023) (lf 936856485370658884) (lf 1827023) (lf 1827023)) (lf 14020088509751603462204)) (node (node (lf 118759605141652) (lf 9150395795362336374814) (lf 118759605141652) (lf 118759605141652)) (node (lf 97926681115941660810297348) (lf 1044923083876270092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959)) (lf 3326259)) (node (node (lf 15637880997) (lf 8265069185507607035956) (lf 15637880997) (lf 15637880997)) (node (lf 8781650092016033906830) (lf 10738581518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 8781713125362212110384) (lf 132507192090831) (lf 132507192090831)) (lf 3506545))) (node (node (node (lf 2483101701) (lf 927848737702264884) (lf 2483101701) (lf 2483101701)) (node (lf 7717953587) (lf 116011094507580) (lf 7717953587) (lf 7717953587)) (node (lf 16711950553) (lf 1062940782262845478) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 130857453863016) (lf 2023543) (lf 2023543))) (node (node (lf 96767761825932) (lf 900818886352863260) (lf 96767761825932) (lf 96767761825932)) (node (lf 12819341467) (lf 134151156957192) (lf 12819341467) (lf 12819341467)) (node (lf 843877) (lf 6494019616045590200356) (lf 843877) (lf 843877)) (lf 1720444884832075870)) (node (node (lf 10478164998020038557708) (lf 9150539910550412492830) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 40136939708425) (lf 91268860657676) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 7674692304856976687146) (lf 16712016101) (lf 16712016101)) (lf 3260741)) (node (node (lf 59926672416811) (lf 9372026952319524274228) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206735) (lf 130851414065166) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913489) (lf 8781713126461723738162) (lf 62129856913489) (lf 62129856913489)) (lf 3416479))) (node (node (node (lf 10134610055) (lf 1144024269602144328) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 14161412144) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 104465417109552) (lf 2056413) (lf 2056413)) (lf 13872496542763149099064)) (node (node (lf 46732801187861) (lf 1008919572671741980) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372394033306) (lf 11811553288) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8929278100447367282850) (lf 8707664933691781955620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227913)) (node (node (lf 352291) (lf 9371756731943835041836) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 8560090967907697573900) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 6789203556619568693296) (lf 16040943819) (lf 16040943819)) (lf 3424597)) (node (node (lf 59927477723149) (lf 9150539936938691559502) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762089264516544363790356) (lf 9002749779680795328532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 114361557975096) (lf 132507057856721) (lf 132507057856721)) (lf 107213926793244))) (node (node (node (lf 13624254603) (lf 1117015865977405536) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 14161576004) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321693) (lf 104465953980472) (lf 6510321693) (lf 6510321693)) (lf 8523833451)) (node (node (lf 1302679) (lf 1144046255204073500) (lf 1302679) (lf 1302679)) (node (lf 17114325151) (lf 6051171644292049518604) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 114360215797796) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 99517413499013) (lf 9150593961442522431532) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 8707745985290935238668) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 103365904662576) (lf 139104396091565) (lf 139104396091565)) (lf 3162467)) (node (node (lf 130304007577741) (lf 9298276022413756923988) (lf 130304007577741) (lf 130304007577741)) (node (lf 778263) (lf 8707691946493453205524) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 8560226102284798001212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138549404860444)))) (node (node (node (node (lf 1204359) (lf 1116979577059827742) (lf 1204359) (lf 1204359)) (node (lf 7449403407) (lf 122608298328076) (lf 7449403407) (lf 7449403407)) (node (lf 1777753) (lf 936838893184614436) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 8781713136357328388164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892837519) (lf 1116979577059786780) (lf 13892837519) (lf 13892837519)) (node (lf 1396180759026647062) (lf 9529573384) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 12986944728738600517712) (lf 1062963872007028816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664527069)) (node (node (lf 2080595979) (lf 7822320294045380313118) (lf 2080595979) (lf 2080595979)) (node (lf 1026930679425286276) (lf 6272631652368769122316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 6567833617236861780010) (lf 66528037642313) (lf 66528037642313)) (lf 3506487)) (node (node (lf 127555161342116) (lf 9371873829932193398836) (lf 127555161342116) (lf 127555161342116)) (node (lf 7583965263) (lf 8560081961807954444302) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 8707691962986127622194) (lf 140203773485263) (lf 140203773485263)) (lf 3309941))) (node (node (node (lf 4630683653) (lf 1080962877555081268) (lf 4630683653) (lf 4630683653)) (node (lf 16308920467) (lf 950373881590972452) (lf 16308920467) (lf 16308920467)) (node (lf 2040025) (lf 801734202898137130) (lf 2040025) (lf 2040025)) (node (lf 16712130803) (lf 134156391448686) (lf 16712130803) (lf 16712130803))) (node (node (lf 114361021759630) (lf 1080962874132037660) (lf 114361021759630) (lf 114361021759630)) (node (lf 12684976283) (lf 1071946878649925640) (lf 12684976283) (lf 12684976283)) (node (lf 1925349) (lf 7674611236765148987428) (lf 1925349) (lf 1925349)) (lf 1148555360443547838)) (node (node (lf 1288081172555055118) (lf 9150593953745941037086) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 57729259970569) (lf 6936741460621285212172) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 7674728333653995716650) (lf 16175145161) (lf 16175145161)) (lf 3408201)) (node (node (lf 33538124898317) (lf 8265069196502723313736) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948553) (lf 792721505279934484) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695729) (lf 134152364916786) (lf 62129722695729) (lf 62129722695729)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 1080977173353726030) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 14966734898) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826971) (lf 1062946279820984368) (lf 1826971) (lf 1826971)) (lf 136905641107641)) (node (node (lf 12147925139) (lf 1144027563506122780) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 936852081955274760) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 8707691955289546227748) (lf 7047258181) (lf 7047258181)) (lf 3195149)) (node (node (lf 1400995) (lf 9150485875051465343020) (lf 1400995) (lf 1400995)) (node (lf 15772246155) (lf 7231952416195958210572) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 9002812845468741419056) (lf 1941613) (lf 1941613)) (lf 3359063)) (node (node (lf 97318390292621) (lf 9150593980134220103758) (lf 97318390292621) (lf 97318390292621)) (node (lf 134705007206597) (lf 6789167512429386874900) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 129754720993336) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 109964249595932))) (node (node (node (lf 11476885643) (lf 1144037463741677664) (lf 11476885643) (lf 11476885643)) (node (lf 101716973625493) (lf 15839420524) (lf 101716973625493) (lf 101716973625493)) (node (lf 1024093) (lf 1062950677867495480) (lf 1024093) (lf 1024093)) (lf 2072827)) (node (node (lf 10805764245) (lf 6641602572536254922782) (lf 10805764245) (lf 10805764245)) (node (lf 175925887434800) (lf 6051198665889813790732) (lf 175925887434800) (lf 175925887434800)) (node (lf 16443547813) (lf 130852890460196) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 319495) (lf 9298239971626505338924) (lf 319495) (lf 319495)) (node (lf 100949364644900102929465358) (lf 8781587004781436207116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 7674728336952530599984) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3178857)) (node (node (lf 130304812884109) (lf 9298240000213807661152) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038938879508502) (lf 9002857866071852417044) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867093) (lf 8781695117560772362300) (lf 68727597867093) (lf 68727597867093)) (lf 774706000279396382)))) (node (node (node (node (lf 1335435) (lf 1134996726899245086) (lf 1335435) (lf 1335435)) (node (lf 7583703085) (lf 1062965519932293132) (lf 7583703085) (lf 7583703085)) (node (lf 6510288969) (lf 11007164452) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 8781695128555888640080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026924173) (lf 900814488306286620) (lf 14026924173) (lf 14026924173)) (node (lf 991289) (lf 93469226123272) (lf 991289) (lf 991289)) (node (lf 1585320401457315920) (lf 1071984265401319528) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054703836)) (node (node (lf 1269907) (lf 9298059819944828796958) (lf 1269907) (lf 1269907)) (node (lf 5302198343) (lf 6936714439023520940044) (lf 5302198343) (lf 5302198343)) (node (lf 13282196226605860044872) (lf 96768432144426) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375425)) (node (node (lf 10994736873683535806474) (lf 9298113875234985246772) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510223433) (lf 882809990099271694) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796814) (lf 12752142386) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 1144013269854748707) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 14966620196) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007699) (lf 936842191719497770) (lf 1007699) (lf 1007699)) (lf 17114783975)) (node (node (lf 10134659219) (lf 927851479636181020) (lf 10134659219) (lf 10134659219)) (node (lf 16845889707) (lf 936842186350477320) (lf 16845889707) (lf 16845889707)) (node (lf 1925351) (lf 6567833613938326896676) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 8191210140627843104910) (lf 9298239963929923944478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035269) (lf 6567833600744187363340) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 8707800044979138199594) (lf 7315742763) (lf 7315742763)) (lf 3391821)) (node (node (lf 26941055082509) (lf 9150539933640156676168) (lf 26941055082509) (lf 26941055082509)) (node (lf 942163) (lf 1062937482922655764) (lf 942163) (lf 942163)) (node (lf 13577312605488510992432) (lf 936853188446388280) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506559))) (node (node (node (lf 1188989884648439812) (lf 1008922875703066708) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325524299813) (lf 1062965523153518652) (lf 64325524299813) (lf 64325524299813)) (node (lf 2056395) (lf 828760198708920370) (lf 2056395) (lf 2056395)) (lf 9187586568371679461560)) (node (node (lf 14295408773) (lf 1135023662652096540) (lf 14295408773) (lf 14295408773)) (node (lf 68723570810909) (lf 13153894408) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 8707709969688055742500) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 10773132750418740527108) (lf 8855364991469339918380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315529741) (lf 101164465455116) (lf 7315529741) (lf 7315529741)) (node (lf 7584194605) (lf 7674674293757002055728) (lf 7584194605) (lf 7584194605)) (lf 3318163)) (node (node (lf 130303739125925) (lf 9372081009808703979598) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 6936768486617095995412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085497268139327664) (lf 1044939579771912252) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 123151745048604))) (node (node (node (lf 3020136461) (lf 1135043458626453624) (lf 3020136461) (lf 3020136461)) (node (lf 134702859460757) (lf 16376389748) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980386013) (lf 936852087324147772) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 14563942549) (lf 8855211861385427648542) (lf 14563942549) (lf 14563942549)) (node (lf 175925887434800) (lf 747685508469276684) (lf 175925887434800) (lf 175925887434800)) (node (lf 16040927463) (lf 8560090982201348735014) (lf 16040927463) (lf 16040927463)) (lf 3309861)) (node (node (lf 11879637157) (lf 7600959377255090946100) (lf 11879637157) (lf 11879637157)) (node (lf 114912858300559) (lf 129751768203276) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 8560226095687728234544) (lf 1957999) (lf 1957999)) (lf 3342697)) (node (node (lf 8707709976289488486540) (lf 9372081019704308629600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2023641) (lf 8781587009179482718228) (lf 2023641) (lf 2023641)) (node (lf 68727329169461) (lf 130854501072956) (lf 68727329169461) (lf 68727329169461)) (lf 878300893987373086))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008893184392323102) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485355) (lf 1728520) (lf 7449485355) (lf 7449485355)) (node (lf 1827015) (lf 129752305074196) (lf 1827015) (lf 1827015)) (node (lf 136905641320629) (lf 1071986466437841004) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 774706000279355420) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 936825693675814920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1040479) (lf 127556100817000) (lf 1040479) (lf 1040479)) (lf 14020088513050675347516)) (node (node (lf 972878685320429716) (lf 7822230222052832739358) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1663171) (lf 846764700271607820) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8560172046994641551398) (lf 16040911047) (lf 16040911047)) (lf 3522863)) (node (node (lf 15637880999) (lf 9298059832039456702516) (lf 15637880999) (lf 15637880999)) (node (lf 8191291231262545068174) (lf 747685508603494414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 8707908134668730171440) (lf 8523735143) (lf 8523735143)) (lf 3441009))) (node (node (node (lf 1089541) (lf 1008913530458210348) (lf 1089541) (lf 1089541)) (node (lf 16174686381) (lf 14966489108) (lf 16174686381) (lf 16174686381)) (node (lf 16711885013) (lf 846768000148668454) (lf 16711885013) (lf 16711885013)) (node (lf 9150688575524852891828) (lf 134154378182736) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14027071629) (lf 1116987273641295900) (lf 14027071629) (lf 14027071629)) (node (lf 2039993) (lf 114359947362312) (lf 2039993) (lf 2039993)) (node (lf 1013431976714764448) (lf 15973220462) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139544861982818492)) (node (node (lf 10478164980977407000588) (lf 9150512888952648220702) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 9002749775282748817420) (lf 13893165191) (lf 13893165191)) (node (lf 15638257865) (lf 8560118005998136262698) (lf 15638257865) (lf 15638257865)) (lf 3522881)) (node (node (lf 26941055131685) (lf 9371954894725486215220) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595529) (lf 114358739402766) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 114361155321906) (lf 62129856946281) (lf 62129856946281)) (lf 3219847))) (node (node (node (lf 1105927) (lf 1008916280780783688) (lf 1105927) (lf 1105927)) (node (lf 64325524299827) (lf 950362887279837232) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827037) (lf 801737501433020464) (lf 1827037) (lf 1827037)) (lf 13872496543863466164280)) (node (node (lf 1220629) (lf 1135017065582231580) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187482) (lf 1044931877552914440) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1925283) (lf 9002803831672416895012) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 15100813471) (lf 8264952087519248678956) (lf 15100813471) (lf 15100813471)) (node (lf 1044953874296258756) (lf 8707655913298387664908) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726091) (lf 129753781469226) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 33538124849165) (lf 9298239987019668127816) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 6789140490831622602772) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 107764488110136) (lf 132507192107217) (lf 132507192107217)) (lf 94560953065500))) (node (node (node (lf 9597722763) (lf 1080987066810892384) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 1827006) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321749) (lf 1098976176351641650) (lf 6510321749) (lf 6510321749)) (lf 8389615731)) (node (node (lf 253975) (lf 1144037459110920220) (lf 253975) (lf 253975)) (node (lf 16980091053) (lf 15838576648) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 107763145932836) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 15369347237) (lf 9150539918246993887276) (lf 15369347237) (lf 15369347237)) (node (lf 12249124504285802479628) (lf 936853185493598220) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104127639725) (lf 8560136023695180660784) (lf 139104127639725) (lf 139104127639725)) (lf 3490145)) (node (node (lf 130304007577765) (lf 9150666041026793046100) (lf 130304007577765) (lf 130304007577765)) (node (lf 729159) (lf 9002812830075578630164) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 7674728343549600366652) (lf 16846332147) (lf 16846332147)) (lf 131954482479132)))) (node (node (node (node (lf 1335429) (lf 1080950779503992862) (lf 1335429) (lf 1335429)) (node (lf 2886000655) (lf 950356287794053132) (lf 2886000655) (lf 2886000655)) (node (lf 1630359) (lf 792723705108496420) (lf 1630359) (lf 1630359)) (node (lf 139104933028069) (lf 8707800059272789360708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 954849988058529820) (lf 13892706443) (lf 13892706443)) (node (lf 1396180759429398566) (lf 738668406630367240) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 2089183) (lf 1062957274937262148) (lf 2089183) (lf 2089183)) (lf 139105067245805)) (node (node (lf 1269787) (lf 9297969747952281223198) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 1062937482385784844) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 8781713119864653971494) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522869)) (node (node (lf 15637881009) (lf 8855364995867386429492) (lf 15637881009) (lf 15637881009)) (node (lf 1712209) (lf 8781388847497343172622) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 129754184122416) (lf 140203907735783) (lf 140203907735783)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 954870335466537012) (lf 4630585349) (lf 4630585349)) (node (lf 11289920812058490978322) (lf 1826976) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1843417) (lf 1098969579281874982) (lf 1843417) (lf 1843417)) (node (lf 8523817079) (lf 134155988795496) (lf 8523817079) (lf 8523817079))) (node (node (lf 114359947870348) (lf 927840484519739420) (lf 114359947870348) (lf 114359947870348)) (node (lf 16845889725) (lf 1310728) (lf 16845889725) (lf 16845889725)) (node (lf 942183) (lf 6567806592340562624548) (lf 942183) (lf 942183)) (lf 1720444884563640414)) (node (node (lf 1302559) (lf 9298113863140357341214) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 6494019602851450667020) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 8707709972986590625834) (lf 15638241481) (lf 15638241481)) (lf 3293509)) (node (node (lf 33538124898341) (lf 9298276004821570879540) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948559) (lf 134149948997646) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913457) (lf 9003074055346641010738) (lf 62129856913457) (lf 62129856913457)) (lf 3441021))) (node (node (node (lf 11208351879) (lf 954876381639639118) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286629) (lf 14966718512) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810587) (lf 882802294725836848) (lf 1810587) (lf 1810587)) (lf 136905775554793)) (node (node (lf 10182836931262867980292) (lf 1080977167783411740) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548349) (lf 936849882931986440) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 9002812838871671652388) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 417827) (lf 7600959372857044434988) (lf 417827) (lf 417827)) (node (lf 647243) (lf 8707664920497642422284) (lf 647243) (lf 647243)) (node (lf 16040943787) (lf 6936777509209513541680) (lf 16040943787) (lf 16040943787)) (lf 3473749)) (node (node (lf 90673421238059478307651620) (lf 9298113889528636407886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632852) (lf 90169885884436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 8781695115361749106744) (lf 132507057856689) (lf 132507057856689)) (lf 98966985670684))) (node (node (node (lf 10403045515) (lf 1135030262339436640) (lf 10403045515) (lf 10403045515)) (node (lf 134702322573461) (lf 14966882372) (lf 134702322573461) (lf 134702322573461)) (node (lf 761941) (lf 882806692772347960) (lf 761941) (lf 761941)) (lf 17114833147)) (node (node (lf 1237127) (lf 1135043453861691420) (lf 1237127) (lf 1237127)) (node (lf 17047216286) (lf 6124958620587021942796) (lf 17047216286) (lf 17047216286)) (node (lf 15906676933) (lf 127554355527716) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 125906229502117) (lf 9298167914032467279916) (lf 125906229502117) (lf 125906229502117)) (node (lf 61028331806735) (lf 107761535320076) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 882809992380973104) (lf 139104127590573) (lf 139104127590573)) (lf 3195235)) (node (node (lf 103915460010125) (lf 9372062998708729348180) (lf 103915460010125) (lf 103915460010125)) (node (lf 974919) (lf 9002839851673342902292) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 8707800054874742849596) (lf 2007157) (lf 2007157)) (lf 138551552344092)))) (node (node (node (node (lf 1335431) (lf 1116982328389730334) (lf 1335431) (lf 1335431)) (node (lf 1360147563826954254) (lf 950367282910494732) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 6510288981) (lf 1044925284241702948) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205941) (lf 129755526299716) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 927828394254614662) (lf 1134993975837704220) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515577) (lf 9932275720) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600517712) (lf 1071971071261786192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664527037)) (node (node (lf 10671579283) (lf 8265042151815214858270) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 6493992581253686394892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044900) (lf 6789194546121779052586) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195197)) (node (node (lf 127555698294950) (lf 8265096207105371308084) (lf 127555698294950) (lf 127555698294950)) (node (lf 53331750412361) (lf 97866064740366) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 101167015591986) (lf 140203773452495) (lf 140203773452495)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1116991674574110772) (lf 4630814725) (lf 4630814725)) (node (lf 1089970077883973778) (lf 1004417077119418404) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761931) (lf 828755800662409258) (lf 761931) (lf 761931)) (lf 17114800375)) (node (node (lf 114361021759628) (lf 1116991671687872540) (lf 114361021759628) (lf 114361021759628)) (node (lf 16845873323) (lf 11006148616) (lf 16845873323) (lf 16845873323)) (node (lf 1990885) (lf 8707628904894762926116) (lf 1990885) (lf 1990885)) (lf 1148555359906676926)) (node (node (lf 1288081172555022350) (lf 9298167906335885885470) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 48933703852041) (lf 7674611223571009454092) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016073) (lf 8560172049193664806954) (lf 16712016073) (lf 16712016073)) (lf 3424585)) (node (node (lf 59927477723179) (lf 8855365006862502707272) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079633) (lf 801728704534691860) (lf 16175079633) (lf 16175079633)) (node (lf 62129722499121) (lf 9002857885863061717048) (lf 62129722499121) (lf 62129722499121)) (lf 3408255))) (node (node (node (lf 891803995751956615) (lf 1117005970372755534) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 64325255864357) (lf 950373882933149752) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728715) (lf 1071953479075741744) (lf 1728715) (lf 1728715)) (lf 1121531563521933528)) (node (node (lf 14295408787) (lf 1008922871206674460) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 1044938474622779400) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 9002839860469435924516) (lf 7047258149) (lf 7047258149)) (lf 3244301)) (node (node (lf 1466531) (lf 9298059827641410191404) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 7674674273965792755724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930661) (lf 97868346441776) (lf 68727060930661) (lf 68727060930661)) (lf 3424599)) (node (node (lf 130304007577771) (lf 9298167932724164952142) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330671253) (lf 93468420816916) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 134152767569976) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 113262784528412))) (node (node (node (lf 13624500363) (lf 1117024662070427760) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025301) (lf 15839518828) (lf 134702591025301) (lf 134702591025301)) (node (lf 761885) (lf 1098979474886524984) (lf 761885) (lf 761885)) (lf 17114816755)) (node (node (lf 12416376981) (lf 7379472335485979164702) (lf 12416376981) (lf 12416376981)) (node (lf 21475328056) (lf 6567707499954620760076) (lf 21475328056) (lf 21475328056)) (node (lf 15369543845) (lf 134151425392676) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 843815) (lf 9298276000423524368428) (lf 843815) (lf 843815)) (node (lf 100949364644900102929432590) (lf 114358605185036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399415980) (lf 8560172052492199690288) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3211625)) (node (node (lf 6936768500368374268044) (lf 9372026976508780085344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777875) (lf 103364025614356) (lf 1777875) (lf 1777875)) (node (lf 68727597867061) (lf 127555966140476) (lf 68727597867061) (lf 68727597867061)) (lf 774706001822973982)))) (node (node (node (node (lf 1597579) (lf 1135014319085289502) (lf 1597579) (lf 1597579)) (node (lf 925745) (lf 14161117196) (lf 925745) (lf 925745)) (node (lf 8120967257) (lf 765703206855852070) (lf 8120967257) (lf 8120967257)) (node (lf 139104664330421) (lf 127557308317776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11879587983) (lf 927836086473162780) (lf 11879587983) (lf 11879587983)) (node (lf 8120639541) (lf 96767761055752) (lf 8120639541) (lf 8120639541)) (node (lf 123709890896033) (lf 15570567272) (lf 123709890896033) (lf 123709890896033)) (lf 1139548161054703804)) (node (node (lf 1269899) (lf 9371846796239801221150) (lf 1269899) (lf 1269899)) (node (lf 13893181639) (lf 7231862344203410636812) (lf 13893181639) (lf 13893181639)) (node (lf 13282196226605860028488) (lf 6789203553321033809962) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408193)) (node (node (lf 11611234443) (lf 9371900851529957670964) (lf 11611234443) (lf 11611234443)) (node (lf 7583965257) (lf 1071961174449176590) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374734) (lf 8560172053591711318066) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1144013272338382900) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 950356289538883622) (lf 31339638579221) (lf 31339638579221)) (node (lf 679963) (lf 1044928582776586282) (lf 679963) (lf 679963)) (lf 1144050661371822310)) (node (node (lf 10403094675) (lf 954873077803057180) (lf 10403094675) (lf 10403094675)) (node (lf 12013887643) (lf 1044928579017981960) (lf 12013887643) (lf 12013887643)) (node (lf 1990887) (lf 6789194542823244169252) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 8191210140627843072142) (lf 9372026940224896368670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668906181) (lf 6789194529629104635916) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 114360618450986) (lf 7449960491) (lf 7449960491)) (lf 3359055)) (node (node (lf 59926672416805) (lf 9298113886230101524552) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 1098966279941685268) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510795824) (lf 1062953978012991544) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539327))) (node (node (node (lf 145140366778374) (lf 1008922877850550356) (lf 145140366778374) (lf 145140366778374)) (node (lf 64325524299797) (lf 1071972722408276028) (lf 64325524299797) (lf 64325524299797)) (node (lf 1663131) (lf 846774597218435122) (lf 1663131) (lf 1663131)) (lf 1121531562716496056)) (node (node (lf 14295670933) (lf 1144030862041055260) (lf 14295670933) (lf 14295670933)) (node (lf 68723570745373) (lf 1071971067906097160) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 9002857874867945439268) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 10773348927599370608674) (lf 9150512896649229615148) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7315431437) (lf 7231970430594467725324) (lf 7315431437) (lf 7315431437)) (node (lf 8389500973) (lf 8560118009296671146032) (lf 8389500973) (lf 8389500973)) (lf 3375457)) (node (node (lf 103915460059277) (lf 8855446078252865290324) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117540287063797563540) (lf 96766955749396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 1062953978281427004) (lf 1990771) (lf 1990771)) (lf 123156241842204))) (node (node (node (lf 9887652997285959254020) (lf 1144050655733727352) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322458773) (lf 87970325561352) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 1044938478381236284) (lf 16980353237) (lf 16980353237)) (lf 2056427)) (node (node (lf 14564139157) (lf 9150359766565317345310) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 765699906978791436) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 97867675353126) (lf 16577798375) (lf 16577798375)) (lf 3326245)) (node (node (lf 12416508069) (lf 7822320306140008218676) (lf 12416508069) (lf 12416508069)) (node (lf 131405666967695) (lf 130851279847436) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 8707800048277673082928) (lf 69826572574799) (lf 69826572574799)) (lf 3391851)) (node (node (lf 8707709974640019669132) (lf 9298276037806919712880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777815) (lf 9002947938064399990804) (lf 1777815) (lf 1777815)) (node (lf 112434676557187077582389300) (lf 134153036005436) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 900827138461597726))))))
set_option maxRecDepth 524288 in
private def p28621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e261dd85f5079d3e1e0998ec505f53e162458f83885e129a7c0cec305f13cde0438f369ec7122c7b14f7f8a3e1e6a7bec5fb0c913dee3178eea9db7120c20f846b1db53de61dd830b07951c463da87109eef3c343cc47558f6a1d541fa4f758c7618f42664f739e2a0bea7b8c4451e050f8621483e09edf17bc32443b189160ec421584a28e4f1ca43934f6d8f761d0e3c587429ed7187c23f86a09ea312247a84f698bee19227b3c41f08da12627b2c6ab1e1e12627b1c3b709511dce0768e428e1b134c05dc4b10ee61c6c386820b051e0a4c05d822e9c8712441768e429ec3037c1f04f5f884214543254495883a0e8c24a4f5d86160d827adc3af07153d6629484cd1eaf158c339869c9d7704a475d87b29ea319947a88e3c9e5311fc1f047678e3a1c943da87690dd21d9c79481329d5f0efc75746f38e521bca7aac4610d411c4e3cf87129ea718e431a84cc9ea30b147814ec79d8e04ca7a7c7ad0f561a2a7a6c66505b63bfa7a5c47d0cea1a827a4c71d0e4a1ed43b486e90ece04cc21d84989dff3bfc7814ec39d861eca78ccf190dd13d1e1bf859c8cef19e433b84cc9e8b0f0c33b85ec9e871bc478982f89e83123c33d82ed0d753cfe04a83869e7b0efc1f04f3b88d6120c38e875f0f520be424d85b70d153ce663682f118993cde03c80ac87bb0efc1ee4f358ed21d9a799c5430b8a3aca798c4731d793bce24781431de53cbe12d8bde9e5b0c8c2094f2b88fa1a8276cc5291db13ca61f584989e4f181c30b84cc9e4b087c17d4f218c6e123c301860f0cde3c82372c3bb0dc93c8e16d8c849e431acc78fc58b0b1e133278ec4831c7e1d7c3da86e91c793c6e21a81069dc7121c7714f198f6a1d7a771c4990ebe1ed437487b31dc53be62438ef89dcb11e477241198232023409c4f179c7e0bdc78ac7671e271da43924f11818e0a02773cee70e953c3e3af8f0d8f6a1eca785c6651c7e1d7c3da87b31e053c263328f029e0f046c2488e43058e03c411b4f058ebe38fa781c4870c661aaa780c6ab1dff1ecc3da871d05ed3bf62c086ac9df7122477cc46b1d7e3bac3d583e90f5a1d8424c4ef78c663baa76fc48b1dbd3bd610f82f89de70bb475c4ef1863e0d2272ece5d0d113bbe3d687aa9ddb1ebc3a683ce8e6b1d2c3d687348e9b1e7c3a64e638776105c1e78e631c7d3bae24386651d7e1aac774c7ab1dcf1eb43db4ee5890e199475f87ab0f5a1bac3db8ee382660fcc3554ee18dd21ed43af84989dbf10b476846e5879e1d343cf86e502513b7627e86b29db71a2424c8e5d9cba1eaa76cc637091e148426686790b161aca76bc54d09993b56301860f09993b4e3b486f08dc71eb43714ed188fa129a767c4110cb53b363248ecb8ece1da43d04ec99c8e3b1e17b8ec58dd23b0e3da871c9d83123c31b86b49d7f19943444ebd8222391c09486e91d771ed43704eb981da390a1aac35508c515ee245857a82c300dc0b0450d80d63a12285c50d0a16104a75bc54f0b353ad601c80849d6713942ba478183ea1e023cac5030f293ac6208810889430fec1fe84a08e331e0c38c4eaf88f60f82756c4310a6e1972755c07103451e0601c80850f020baa754ce3b01093a9e0ab82670bd208da397c75d0e5d3a9619083489d471a5c1754ea189f6146a29dc5a70a753a7e19180249d3b0c041e4830c82bf052c270825d02bd3a6e031807e9d3316942b84e97884a104a734c04107b6038a330c0411cd1196632c83fd0cc11de63cb87789d2b047c08e80248f2b013c0bd46d58f4e1b5235ec6bd000d15ce27885728a2f13e42d785168f031a6c3498e3a8e131e4c3d387768d87054401f827902e11a9e3d287088ac31b0c3ca453b8a7613e42b084b10f021e943b6469f8d3e1134353431986060c62396c05508251afe05c872d0d7e1b740684e93802a038a362c4b10d8a1dca1c1c30500a20e0c28383289d2315c4747c5450a8e118a746c15109ea17a40b8800d046d3a2e2f486228e0315240d146d38e021b4a744c303008613dc18a46df8606010c27b83168d871b0c36f47018f4a1c02743c5490ae91b663ae86d88df31e5c37c4e858a9e068a2bdc47b084612922bbc577096a15ea741c7b50dd13a067178e330b4e38d273fc07708c539f62f484e70c4139ee03984629cf30bec73bc79d0f3e1c82250c48b09421acc22e83848e731e2c39c4e75891610ac1d984a49ce7122c21684a69ca712347294e718a9e1672737c2cb1cdb19fc33e84cc9cd70464012434b86420c8c0bd434586960fec1a24e6986060f6c27983188a9b15342a584629ccf10cc0844e658866042a731c7610a3f1eb43a5451d85a62632256c51f095a1472730c74d0f3e1b9272fc6e31cbb1eb43b04e5b86a60e3272ccc130312313a3a2cafb03122c02363c6c70e89395e215848b074a394422584a29cab0a8406f810887db0fcc1f686aa9ca70c7c1c54e51863e122c1d283869c9f19ec35b45a18cea1a922cfc5a1097a167a726c6ab058b1bc43b487bc821b15442314103821a0ffc08142c3858a11841614e4b81e2045c0a04e4989ce14e2723c489022238f2722c5670ade1332721c11b0275390620683fd068d38fe241841708ce126271ec0e7026538ee034806d08c538e626384b5007e05c271bc0c1046d2c7e0a5816095672acc018802d15092ace58f80291565) (ReplayFast.packedGroup 6 0x1aaa82ace831e1a3dc67b88fb2a0a713341a8858d0709414628885d6a09f199431786b085830b04231504d897e1882825c0711d09412631786aaa08f162435743818a9a0e041ab5045863e0e1a821cfa51fb61a82820c62f1ec940fe18e83728eb71d6c3bb503d80ce021281dc7bd20733b4c09b5037885a128a81ac11b02811a4e3498462a06711b47f681110ebe3a0c0985031886214dc7fc502f9eda0dc21bdc37b08c540b61e6851f0ec2125a39ac46f06161cd41e646c78d8e1e32815c0f1004940a631790278cca1aaa812c11b0271408e7d386889db310c429b8ed9068d4086288865ca03f13cc18a501d88fa12a2315c58306ed189631584b70c49406e21684aaa03303c406250178a1205ea3b7c66f0d6d001e003876ea02b13a418a501380d60212805d00b0c89404623d84230945403e1a78372a01b010c27b8170a0170fbc19d4fc79d1206527b3c5931eb719bc3594f499dda1aca772c34f06e13b66206865c81c30f7479e80e10629398e02083149cab160435747b58afe0dc23d6c53706891e9e27483108f4b05ac0b483188f3f11ec253479d89de0c523cbc3a119311e4e06383e28f1f0e542ac836106e21e0e39f873a8eff10d476c477d88e63f1a241c4831e911d9e24187668d7f090435f477188ce398a3b4c2db1dc91d4612f87508e5312347ad416189c6058224ec4831ecd12162148e54826b122409a422f890612720a7c14f045d06760a6819c861b0c041864373890a0dca1e7c3bb079d0f2e1dd83ca8937120c24d46ab890e1aaa098c489026104de24481368d5b121c35646b1890e1ac21bcc48506f10dde242837686e312141b84375890a0dd20aec14b02b91c3e394870e8eb31da43ac46cd8f2e1b323adc7a70eb51db63d387928e571e9c39547178f4e1c5a37bc7a70ded1d5e3cf87568ebb1e7c3ce45418f5a150239ec7ad0e791c163d687048bc71ed42f1471b8e361df2398c71b0e611b3e3ae86ce8dbb1e0c36e44b18f4a12c235ec7a50d79178e3c785e28a831dfc2a044b18eda12c23b7c77109611d6e3b784b087eb1d6c1fa47578eae0fd23acc75907e9125624184948267122409944978906125a804c267200f17a4802c0c3046d1abe24386ae9dbb123c76e500388663f62768c48f1da11e560a987949d570554755450d82aa1432746c26d1d190d2e0a9834aa00314247384e4f891e393a72dc48d1cb505c60a8817086230c0c188431786060c5a2f6c3c30bd903161e280c482f7054c0bd44a9891612a2253c48b094d129624584a48947122c25143e5877e0f921efc3bf07bd0f8e1df83e286af0c1c1ab431386060c4a18ac30306290e1e24683868957122c2554329860a0ca20d1c15503450e262468388870b12341c2438b891a0e2a1c6c48d07191aee24786ba8d67123c35946b7891e1ada11bc157046d38de0ab8e36827f124409f4139892204e209dc491027504f6248813c8d6b123c35a46b9891e1ae27ffc66f1d813d1631d8f449c9712447254ffd81d604127acc65b0cb23e9431a8f58828312440a04ffb874215647114ff9863e0ea41a44ff78aee15646524ff588623fce29886569fe33ddc3244edd8c7a3b72776c61b0c123c7a669c5631ee91d4612c826119a50466248811885bb17f41dd847905ba3bb23a5c7510f61126620c848309321d843d6874b1ef13bb634480cd1dd93b6631b82a50cb6197c3038ed88e6b1cd419d4fef811a02440124fed890612627f5c6310c913fa60888f509d73122c0a28eb89fcf39dc17a4fe58c26196a7f1c0c7020d3f8676182f49fbf1c7417c4fdb8ce619c426647378f3e1cda789c5691fb51bc63788f1305e51b9e39486e69fbb0b3c3504fdb8ac613327ecc0ed028604121d8c47d07613f5e32587990f671ed424387b30d553f562458ed08e171e5c3854efd890e3bf2771cee307d60fa47264fd38c260a9432c4f3f89220c7c1d48f3e9fa315543514f6188523d82399c73f0e650f361dd83cc9f0f12247c346e989120bec38e87210f6a1e7c374879d02660fcc3254fcf8dc61c7a7e6c57d1ca53f2e2e1879d0f3e1e1a7e4c1491ce93ca62138f288dcb11cc3724fc7819a1b927e1cfc30cad3f1631b865a9dc30c2c19d4e3d89123b8471e4fc38b8a0aa434f4fc1819a04a2360c6ed0e260a4a003c0070eba1b027dfc75f1f7b1ed43748e469ec3187c7b04e8582aa3a127ddc4e509990f861df847f07c13ee61da80b49f6f0eec06383ce9f6b1d7c3da86e91f67122471e4fb197be03ec6b147518ed21d4239fc7b50e7d3ebe33a82e50c261a827d6c4870c5e3eb2380c1550e013e0e24581451f053eb62c085c10d5e3c343c24fab8c6e3c847d4c6571e8a3b627d3c445087204a2794c3bf1e513e4e1f583e905253c561dd841b019a17ec23983ce8f17120c7b38f151f251e263c587889d9f0ffc7674fa58c72148432b4f7389063dca794c6111e513d861df847f1ec13e8e076814302151c1e39487069f430e9c7294f739ee63d9a763c4891d8d3e7e1df8f609f3b18bc3328f009f1b19243d5cf8d0f553e6e777871e9c9b121c7264f999efe1922780c4871e01036607080d900493e5e06b80249f2b18242664ecd883e38fc2fd8ecc9f270a7c7c8c2d305ed3d96241846b0cca3d927c7c0cd08e617ec3724f8d8f5a1e6a726ce4d02653e2e226844f058d)) (q (ReplayFast.packedGroup 6 0x1eec3de87431e6a0dc41f384968f6b15fc3da863320e1477e21480dd020947765a08cc1039635a28edc52d0cb947662a484f103ba15d264ecca118ae16d464e41db83b600ec04251d78fce14543ea51d58f121d928e9c47f06314746007801d0109473e1958538a39b13bc279869ea397472c6b68cc9038e2d2a8e5d1cb19c206f45b251cb8376070459451c1a38232ec59d81c71a6147068e081b5035e2ca28e0d1c119c1336e8e58cdb03622d828e5c1b5035e2c828e4cd2d166e071c65a51c79622071c60e5115a38e445459a81b3163944560dc9114a38f2d8c66e81b11a5d47168e281b5038e32da8e2cb39035e2c8a6f7c1b91bdd470e0718108a3832d940d88d3084c717ec1315115839632ca387d1150dd5098e78a80cd0ea61c3c13151278496302a691ccc9165207146794caf847a30725a7cd331ae6069c0d681ab19c638248968b689663449c3254b1996622c640d981b1169d2c6666681b916312cc66918caf03962cc28dfc01b01c52cf68df8b19034e2cf27c7c41b1f1d46fe0d881ab197934565988d15037a32ba8dec03901c5426600780111ee904b62849098824b049421d812ca377107c7f651b988fe15a430d869ca36f0dd421b8496a36b14d488d51b388d20e8424b475b8eb614628d8c4691fd946be0a98151032946b6318890ca35700fc02183dea3531304262859ca34f12d42ce46bb82f618f428486baa34b022c09b512181ce18c420f9121234743f47f64e6b8d4639ac35051a18eba3dba8cfcd85014e2d2a8cec4252235466e2358496a333055c0aa82c2a32f17a48cac4ed0c45464e226844f059143d687a8e46a3230ed48c7c53506914636285817aa3170d4c01251898a8e0d5a8c3c425069146160d1854f0a9217628c1c039007a0f7a817c589063a0d3c81786b09e931454716413da2e604f2735c66f215e3d2209fc3af131904f67f79173027e04f40798e6aa25b00ec8965181a01a06528bfc03d063213bc2ee517d8e361bfa8bdc1111e3945e61ff840f068d45de2fd8ca8a2eb130c3135173822e03c409d51718bfa1dc28b7c1730525406608b90188f5719243d5868ca2db14648b5c05b22d31b3c3bd5167872645961a78374a0b7106c82d51638ada1a8a8b0c7bf0d5d457e2bf86aea2bb047411b502b81e640aa3dac39f069e0c743da49d18b062742867d0cf0c95456e21583b3069145662fa8f98a2af10ac1d984aaa2ab17d465451538eba192a8a8c56d0d3d3e667cc83caa29f130c2ba514d8c4a32a28a5ce271b4e092c67646f98df21b5a8a4c55f0d15451e29a83b5068945162b68200a27f44fc8a391451a32071c5975147834e06f40dd8b34a28b06bc0d88b40a27f44fc6608b17036a32b289fd13f162a07046595143834e06fc0dd8d2ea28306bc0d98d68a27f06ac0d48b1ca27b00fc89dc4f502e13eb628a8faca27315b40fc513780820c627bbc6af1eee192a89ac4391fd93c3e78784968a03140427f8412a267119c1e7510589ce4412898c1af03763472897c6332227444c24b512d89e207cc0b8474b8e963afa895c5f71fe319947f886aaa2531924893cecb092d44961d584a8a247078c3805121887610e4726511f8342133288ec3351921446e18f83a706914466073848305ed445e30e869ea22b1b8c09551138f661d7a888c5f50c910d0621885310681443e281817aa21b391c885ced30f7a44263198e54a20f3bbc344510589ca1a7a881c4f909610b7633282dc8ae715242b9510180d6068a87fce3f21fb41543af50fb860e118a87cc467092d43de2c98384a1eb0b1435750f38c663d92878c4fd0ced43be27e84e7099943b62a88077034543ae38a87131da63dc63dc8f70a1d313c4873c03b02e1439631786488a5f149c29784cca1c713b4870c5430999437e33d82c6a1bb14dc32f50db8e621bfa86cc5970b2a133286bcf3d07ba1a7406e879ca1a71454210862f090e0d3c18e857f06e21d043a190d30f7610f435850d5822204ca7bfc329082519167bf8644a1a71d743ab864b01ca0a5c08550d18542042a867c7590f4143360738f090c661d5c3dc50cb89ce3924864c4bf0c45431e2798310a18b1bcc3d14e5fa16a397c7f650c38f42430679a8fec8bcf179c3114f5988fe18447ac50bf818e042285ec40d069142ee18f8384a17303bc0824feb85363faa811c6e31dde408a85bc75d0e6e402a85ac111025142ce79a849aa16303bc84150af8ad2334a856c3fd08220412855c03d0625041e20881069fa714cc7e94f59886a0a9c7ac50a9807a13cc18b50a7863a3b92852c4350a66428e153865ea143119c20b839d061640b284fc0930049427629982a70cb1426e1508102a133013c0bd4c758c8631d284bc6370cbd425678c8496a1270a9c08150918cde423e31b86b2a11b031c14b8102a1170a9c085508986160f32843c3fb081e0422842c52d0999420e21a82a7021118ae18e862aa10313dc18c507f8542399a73ec2811cfa0a2283ec411021541ee3a18764a0f303b4085507787263b9283ac5430ae91e7e211879ea0e714cc32c50718e861eec357506f807a0c52836c36708821a12835c5370a5a0c52834c6750d39419e17690658cf61ad2831c7430ddd3cb60268f2ca0c319d42314fb78bde3eda82fc3f30c91417623e84a2a0b73c542fd8f98a0b311043585057888a) (ReplayFast.packedGroup 6 0x4c8e1d48e52a2c719bc8b15321872a022c95f531f872a022c0989063257d4c7635186a10c12391296fc7430e9d43262c992de9b6f12cc8644cd79b6e096c66b44bd896612f298dc4c1099218fc95553198972130429c53178a0214e298ac1910f2a0662933c4c1060a13141839266a62728f4513824914a94c4678686aea61f0cf40cc908180864202986c3111d1213a40cc530ba39a0c42984c4ed22814c1e01f92e2a60b031c981c16305113f2e1cf8fcaa60312ec2638574a5ff3c348844e9786463a5a8a7c4b7229d4bf60dd8cf286d705440aa81f686cb0d9421b836aa5f735641228d4ca02b0cf480a42658182099411b4f8988363e2297cc5490ae112f625e8570a5ef1a0c71552f5875a0d5a979c4b50986188a978d2e9232949c63329270a5bb4ba496e52ef847a2f92976cca718b616bc64f5271a4e240a2975c3f908c54ba625b84c30ae14b9e20d8421137147861a783930b12478435752e5872608ba971c4f102e1427e047909ea5c3067c164512b8c5e44aa96fc3af07114b7627686209ee31bb47b852db9a6234740dd8cbaa5b319bc35152d784b633b296ac56509994b4e0d48c44a5a3164c33786b3215e1a8a967c66522254b362779136a5970c7c9255175896a45d2964c0c724a94b1e3c48722a58b0b5417b8ec70e3e1114961ceef0d130b542fb86889f370bd47cd8686a583160c95f86c70b7d48de10f862f0b0248da95fc58322c94af67cd82f8a577418c1b94fcb9f96192a95cc0c70bde0a2295bcec7088a3c023d9c62f05f63e1c38e84450f654ad62fb92b38ab21a1a958c29b1f314abe291852b0ced4ab666190b51a354aae18283c108254aa62ae85bea54f4a841c988bca54b123c1df847f0cde38ea951c081010600927fec42901ae3ff23d2c7a503314a861c8839d11994a7e6c585cd1b1d4a766e38dd506be2d72118c23125314a6e1fb840502094a6607580c4820f0ff40834de381de015a4bec9830afe25f26ecc62f1f312fce5f98dd90792378a94bc34906863df627483188c9b106c7be40618fb21f6c012405fa2ca1b1c2e0400180be000403046478c8e0fa432652958c5e11d42fb82d51dd54a4e31792918afe1abc7b69164938f271c3188f98903b207440f80249f331084237830b0bf63e62822c3a920894a3e2ac855f11f9456623a830b22b11d562438f0d0eaa4a3621e9048a5170eb425283fb07fe0e1c22f8138a4ab11bc844473588321cd28a0c54924a926de1d089b6851f096414750b5834e45022f1c46d21690ef61de85e28ed304443b45277891e49da1edc4f307b5405e029901683b701ac0ed5289885a3f120b0c14b02c142162119084a27b09fc89e503788fa40da943c2e51ed54a161198f44a5070a747644e5f819a397a940cf430269462e1c58389064e462a24ac49507461d943c485c2a4ff18f431d86771e3e1ada74bc3bf1d2d49f61cb831d06e10e06231807307013e363178f8d1d7d1e3e1a784750f1d1e0e3c18360a4f70a2414085e90c41397e23384171cbd49e61a791f8a4ef0f0418284350c6e104a93ac38d077149ce1818305084a0d0a41dc6130d3d20be939882f0bea20ea939c5fb0bee218a938c7b71dde1a12937c42308f60f72934c307098a0c1426083ad24d149b6181830508560ecc1a1526b8606132425c842907be0f7406f86229c3b1994235841f0c5e444a70dce1b1afa16ac70e52698b360e12933c59b0719118623086a2a4cb0ed492d51c986060c14219834699b7336c8e446ab8d56498e1f98132a4c3056488a81c923890aee15d8462a4bf19d4351525d87260e74422525b86060c142198342a4b30ebc183830521ed495e2b682e90d3d0d06181830506813cc61698f30a4ab075c2ba4f31819a3cc2929c613086a0a947e25251909a0c2c432524f85c649360b18282a497023c1a98386a49347cc2b885450d65421623d83de87b70f6c18b468d8a4a42122a5c4fd0a961332343c68708721a32923c42f1da1491623691a2a48711ac87ed0fd0935490601e923f89de0c6291ec48d09220024005809692bf257c2c48978a47725ec2c48960a473055c0aa82caa24701ac89142958c660a5291bc2fb246b3b0c357523389060bea918c4172345053e2f0814ea45f072c53b522d949e28840d58a44a45715f42eb522980b6489e36786fca44b12f42ba51e5869e19948f25223846617b2910c6fd0d9e016290fc32b077148762f085fe8df31be403f521b88da10748d142c788aa114c2478491058d486636c807ea42f199477142c785de0b1a90ac5af09f21462909c3db226d4846533848f09220bba907c5a523e54836088846d024d43e620b90f8a41716942cf520980620572903c48d09224816038804f012d0a5607390eb0529480e21a865e851f094412a8cde851b0a3c1f9828ca40300b458f51ff8a92075c7554f478a8614242e38f46a3fb00c458f51fb8b121ab28fcc31d072e0dca8fbc58307360dd280bc411202e1aca8fac5e9046d392625f86051c9133368fa8255047e33328faccd5049236524dbc393073a26da8f9c5430ae147c6213847f0c220f728f7c4e509da195a8f6c41d072e125a67dc20d042a33ea8f5c41d045d14ee268853aa3d3013c35d51e787ce0fc424b8f19026542de2108515216d47961cd857f23c21ac41f483ef092e478e83d8370a3c3))) (q (q (ReplayFast.packedGroup 6 0x491c150829d271d3cb638b842f0dca11f425283ad071e39d47b192471192230c45e808b25251e9e9ad89a68e2f1c5c09793788463035411847178e2e4b9c372812f1e5a3e1c14e87a72506391c1698e8313421c747924f87822210cc7b082a122fe39940728fb926660a747c34fb985424e2a796c717025e1b94973829d0c62039c3ef87e326ea22cc3d388e11e4a1c743908e830e221d7409b82930c9a021c045817311ae233423f8ffd008a0ea418f80af2496378c95180848f4f3cb48bf4717a5ce1c5c7dc87a69e730b941508f388f4f1e9c98ed12122ee22ea919c41f27851e9e3728f61083e039c89084830f4e4ec238bd2e70e2e3ee67dc849d0ebe3a0c088829726fe39927dcc49d0ebe3a0c3b086e302223ee4063920d00f23dcc98e81349f730444219937f02091c5e14e86e525ce48cc38b841f22fe3ee2952c0e7026d45fe1da91470a6a08a48bf80b68e2f0a741728239083e1a041508e65154631ac07280010d961c5c1708483258548ce14e92e70dca04bc7968f612465011621980dd008948ce20f8fb9a2ee48cc45a4f2d876a0efc24784331f72463c8da93951e5a4a9404b52e78dca453446080e70c620a749418e4705a60b5c376898112a21d743898f6105224b9c11586490bde4e0a9e1c71d0e4a4e367868f3527194f0638f86e31f4d4efe392843b21813d8e23e8f62a77b187c75753bb825a06529dcc21f0f214ede45982d111454ed647082211145414631786af0c9615f48284f399e7231aa7dcc2291f714ece20f91b0a763127471f88de85fb0b5c17e53af8ed61c9c79253ad85a20bf29d5c2d727094ea62bf93a78b3e329a9d2c22704014e2e0b1938a9f133e2473253a39cca103c8ad53a181264a8a9cfcffd00494e7635992851e3d4e6e27784ed07b94e662fb8fea8d8f0e6418e808b0d8d0cb61968756a31f10341fe918ea72f4e5c3d04f89881e4a5a773d0291dce3e229cbcf3526d94e5611480b68f4b14d48a382290f491cd61cf8734a223106c88853938bea1ce27e5c4211f9545662109158a7230be47e7812aa71f04bc1778c6ca71b44d48244231823a08c29c5c22302164e260cc819101de443a9c3c0db02051e460738f86896312c43c8538588ee01f409553838542493a9c0cfbf09394dfe0728132a6fb022435e537b810e022c05a83af119948ce0739232a6f30bbc64553778e4e0be2372c6e526eb0a749b9c2a118f14cf623a855926591b1e2c186c685fb088417e4685917e0e44465430f86c24cf43424045861e460c8d580449e873d0c09944a18942164c1d5844b089a0e1420686b2a6e30e44853536f8116087c940536d883e4d827c4c4711f114dae10f82f4a6d31d9c77a5233843e48ca9b3c067016d4d9699b87990f423a0c79a8fb308763fb29b0c46b1fd9478e220831d072e478a9aec46b2253107c89446c78b821b1c1bb52b1843e3e1a8aac43b1d8d454e1f991528dcb4ac49ae86e5116645544e3c475083e271a3d3c75f0e223a0c3d346e58f3e1b929aed35722a949e60459278a64f11d4345844106c14b161da85dca563455482fc2d50bee0a7c96282f70e420fac82f5155a2aa107c2348fed0ebe3a0c9588e4711714ac68aa917788d2107c7f6875f0e221d8c3ae829f083e18c495851558dca45543cf89a4a2ab1b943cf935b11c91b96372914d883e11a44e3cfed0ebe1dac74187110e4e1e9e14e93268dcb1b9432086250f4e4d5c9b088b08f4f4d74372c6410c4a45543724739873e1ce2372d14d0c8218948bb86e5134a261c185936313560e7c28a8739138e1e9a9b1c42f26bd01ee03d8006a6bf0edc25546e5883617ec3725177a2ee22e28a6d35f229a4d8c9ab88b0a6c74d7c320862526c317dc654535fa29a4d764ce88dd26b70b4c94153598ab223829abc2db250545369ab85f50c8245329abc41b077610cc3208625091232a42fd88b9022218c414e80e71c8e3e1c37682190eba1c4c3ab864b05260c6c2888173032a42041a346e58222033416986e4a64f18c40739326a01f0e4c80752b181ce0a449589355883e0a7488c52b1848e1922867c6312561271e2fa85fb08360eec24489c70c620a7407383b3075a261c4c98515063a433a4e3c9ab053a0ecc4e3473988de0c2c28a8738a6a70a8498152b585aa4ad29a8c16304014d3e0b181989cf303bc74b47b38c5e1ecc1f58e78a69b039c3d9534b89de0c4239cc4210e714c76043931c8f5718c43d55349863e0ea494b534788ea0b648a44d9d9b3a2fe41248ce2a68b187430584cc86771084237830b0796190c19d534387564042954c22125513b861cf8ee0874b10ac1d284a2a6830b14824500b859e039c95b474f84360bd239cc3cb0e9e147c39c879b201539e673c8648a67f0b241abc55106ad417e3ae905ea63b08640564eaf88463aba74fc3051d3d0da6342844106d14b0e10d82faa1131554343506d8e7a3bbc836473588de145484487350a3e0fbc3cd8f5ea24b3f6c98e4c938daa1b2a646d2c30f351e9e64687a7192512862c983ab224a1284251533d861217bc937533b875a15ea99cc1a719c14cde318829d0c914cd62728538a667087c10d896aa6630a24276927aa65f11d416c855f265b0bdc7638f4f8e3e11147a7532b85de0b22994c39506cd4c9e09b829304120bea962c47525894c9630d85690d49) (ReplayFast.packedGroup 6 0x4fc61a8838ca7df16bc2da8e309ee30e547b853ed8c622cc2913d22702c12cc620f8b30a7d70e4c46953e98bee4d72819c41f206547a60a38e74a3bb0bb408d90651c9e10448258140a3730f141df80e28d271a6c3494f9588fe46e47ca869c963b0124014805a8ea7134427d83390b661462373cf15019a1d4c37381248d77477458e40f38d7647a407981409f3f10a47cf536b8c7218d42668ed526d54f9e2c99090a7cb15242a282c8a7c710d432d51dda7c647740dd81bd16c547769f18b47038e47729f1c1c9039606fc5a04b1da7c62c7458b81cd23b92c760e18b1ca7c7330c59181c119b93dfe2858f7ea7c319bc795483b8c660a4a3c6c2e910750dc63c2878d0e7e3cd424d822f086e0f9c1b853df9816375c12a8cf6a7bb0efc1e18628a517051407690249edb025494581470896113c1c3843f881e04e2098c43f02610de63578f6d06f10fce09b813507e20fcc221844506f23db435853738cf61aca5f7c1dd25c50146026805101fe104a5f5d37322112f1e5f58bef04ba2f1a9edcf811e114f6607381111e854f5e1db901aa7ab0a947d153d38c6e42929e8c3e91dd54f3e2a48eaaa79b11b47f651b785320bca1f6cf0d1d060fb28bbc137026a0fac8db43778dde45dc3a183e706ed4b26235849aa57f0e5495f528b828e4a2a899c4172265495620b92c8a31f0ed48c752178832495285cc4332171434e1ca90d2a1af11fc86b50cd88d6485a817c391205d121e24390cc9e0f466478353cb84da4f262f48628a78f15fc93153c5852e0bea726c0e71c990fb609a8137088a0fb29e1c2992231441e76382f7088a441c38f52639d063c3435686af088a498a89acf0d1e75120e38e872509063c3479a913507d94efe33282d505323bfa58ec1c516394ede31c865e9e333c6424d53b58d1a06629d8c03f02e14e3e89e93070d494e362768628a70f199434552d7a5ae37ca946c2d9251912c625885fea07319948fd90390f7a0fac79a9360a07347ec3de808b20714e0e33286aca6ff41ec1b9537b8736022c2c19177026d39363198e4ca6eb14c41a25373a1661ef29b5c5290cb13e1e20f8f86a6cb13c40b18574a6b7141431f52cb87524b2a8bcc43322f2042218bc043062d43ee1e090faa63b06d468e531184360be2906d20d0f794c2e988875ea60732ec67981b916513afe2358ebea593119c1e5527f8ab637ea7b4c29f1ed1483679a822ea3c31cac3bb43758d6615f48bb81350876110c24b907b06e946de21d8496a2ef1bbc74187430ebe46da8b2c3af21ed430e05380a50bb941f6088846d1f6a125a322c645079d41c61509386a0a30a6c7e8c63120b53f3608880e7263d3f2e2c493709f8f0bbc7024f718afe41c47724eeda52e01041a147a788d247823acc39322ca41ec24b47558cde46e477687179e8a3c7a21ec3fd20f90fd6174930287cb0ea47e6413f8cde46e409f415f9e7a0f942128e88827f49fc35a40598e2e057c02c8631053a430a02cd37502be044438b84210dca12247e382d305ae016409f847d085e3d8c2528631135a0eb40738e47131e3934379831d087a0fd209fc13f134244844d6413f82221084244822927021e9c318894701ce0a747238f710ada3934379875d087a1efc1fa9051063a04fa02cc2d3248e01649c089a080b30b5c16982cf084208a43aa829700b2251c723856d0dda1a7c3ae81238bde4cda02ccc5b155e0b3c210832b0eb201640918335162232448e6906e9f8f4a0c0af4f019e024f0417b4f37807e038a3acc111093a1d7c3b08e830dc604d479b920c8eab08a439ac75918f11c56517846282bf1c5c372815f22ee1cd438a8755053e3f1c23e842f094a0eb43188f5f0f323c34884873f264223527e3c8e70c5e3d7c3cc8f0d1ca91d56372871702be45dc38a87350eaa11f421784a5075a4dd445d87b5115d1d568bb937511651c5639a84210656122447088ed08fa10bc31784a5075a039c14e88cf063a1d5438a871d0f321d241498291266e192c0b985ef0a223f2c45a864d048e236417a926f04323f1a7e5cf6121364b2446c47358842491c470930b11660a7c07386311ebe1e643d187110e4e0a4498e82e7043e4dac122873511ae11fc28a866f1fa23f2a98ed3b5276e0bd2985d24708423d8484d88d7018e0a7439a5177853a45da973d2a3015945de8bb871708424b9c9d79160a5cf057c9b988b487b701041ed5293a4660bda946c22105f146863928f3523d543161d190c4a2ff1d9c17c5161874608ba0afc29d02bd3ce61fd83868eb3316c1788c848e2b18bc38a87130eb21ee4946415f84521b9438b842102be3d8c62d821b26f6039c31888a3026e0b9c2b686ed23421a7a0afc6e50e2e04bc0af8f392639454e3248f878f324e343d04f3984520bbc79c415f8cea08a4210832b18b62abc02c8511066a0ce464891eb1d121dac0ca8727202e0bdc167930b239a477c18a405998f2327c7c3818d030e3074618802d0376012c02c86cb0dee057c9b250c58ebe47aa7c3c2f7277e3e1a861ce47218a3d7a80fc3df203e3cf2860c31d23d61d7c39f90769f0f3e1c17b4fd7a1821c927c3cec722a61c82796c62f12fa192c21c90c292fb18bc7eb47178dca1c5c23e842f248e3d8c73a84a5075a3cb47c3917f0c5e4a0c72382d30de625f48b0517fa6b626227c3c6e50e2e)) (q (ReplayFast.packedGroup 6 0x2c240b844cf829a30342678730961309ac61644cf96120534606818b187e05f460f84fb153a13440c48c370aaa133c61c8bbd0eda310c632c26d185b0a2c61a476d84720cd426886430d06478428d8bb30eee09ac3b6921d18692ef62aa814d181a2c240c4818b187e13440be8c1f09f6133c61c8a9d066a30dc0138c4304a6190c32c8984899f2a7419a802f061230dc0d2827b004e310c0818643007e133c28d8aff0eee1afe3958b0e84f709e413d8bb318863a7413d8c43079209a41388c350d7e30da584c1a5029a30342aa945328a200ec61981c31872515462184d9153a2c24361827909d613dc61f8c3b066a16d4587872f0ef61af465184ac961f00bc19a830d078e038c00d8eb4961305346068a9d1766053c398ce891875053e01581a5029a30342aa945328a200ec61981c31872515462184d90792053c39787310ef61b4435e8c370d7e000461a833504d230fc364c4eb21cd1af60bf818d183e30fc27d83350b6a14620a7c02b034a0534606855528a6514401d8c33038630e4a2a8c4309b23a7419a855f187e13ac0b8823904d2034461a40b98172053a0a6c1b31889009e0d2913d09ea44ec873802700862c24a298c75031605f4a2e8c41177a323c6418c2d029a0194180804b00ba1b2435e80b91d1a3192584d451161e2c2453f818b02fa136c5868afd066a13ec025805d0da21c6ca33c55d0a31516ea2d8b0715fe06dc5875465981a30640db8c109d67173c759545d8372517263acaab03722a72267c1a5227a1b0c26784f118e9518e1458c1e98eb062c0148c7502fa51840dc8c9b190630b427d804b22d6146aa30cc4128bb0d7c61d545983121962641cc9b066a323a63ac1a528b231d4a2d930704ea062ca2e945f0c86310c0da8c82a8bf30fc0da8c7ea8bb30dc0da8c6a98eb1b0c27584f1031231d2a2cc1a50372516462186c309d630fc0c48ca38c8630da63acca318ea326aa2dd459188206d46405459839a06e461c54579622316c0d58c44a8ab09ec89d5453a8a607140dc8c32a8a731040d58c54a8a32c0458781ad15fd513e2cf8583194d49f60a4805881ab031c06a8129004a043c2f051ed828645fe08c85f38bc20ef68388024845b18c42f9822d0779436e08882db08da45fa271c4e3061a436c0b0508b886a422a7d5c4351f553ea631b8fa8a227107c1cb844123f21cfc3a1875f0f76125c21c90488883107c3178441086e444a82cc62f20b1468614e9149a3420bea7f8c41b0bea18bc7f842df88f20b7c8a45059a3da16243af873f1e1a416493e544d85ae1d3aa25c47f1e5218448f8869d00821e72211c63720c9038623d84230c3249bca1880e085830afc16054498a6e50b2a23c47f08c5433608890cca88b1624653544382923b7aa20c11b01da050c09d543f886a0a94084543d81da050c812543b8c5a4f8a9eac43527a914f60a4853ca873037c08154378c323e7aa1ac2c3059204748fa543387d64d82a18c4e90cad50be1698e5ea85b10c41a4542b823619ec17682c897532ea45d18335152534d631786ae957b34d419a8abc974f342410a8ba69eef16243178f76956700bc55947418b021d04792542989ca15c27bdc4710bea3deaa13c2a11cc9509607580d520ad3d2e1728f4a907304443c845fb8bf620e2a11c8130dca21daa10c25f05e9507e2fd890c9073507c487482f905e20e22fdc5fb128217f449645fb8bee17ec497541f8bea241a97bc1b9195920e643088390bfa21f285ac62f0c99337630185950d19330691982f8996732cc8a190b51a3132ce6608cdd035a32ca66bd2f71c5d2f1e6ff86431bed1d465e3875119ad4b860128e9525c1445e2b49116a83b0b4ca0dc2991d913f062398fc0a833051429e5417886a0a9c86e541585a6504e2368ebca3c300ac269833507920c348f0851aa823040407c84129dcb13740e591fc87df1cfc7868ee507de1ac2a07c3a109355036314865ca70b0b7c9c2413182620dca77ec6651df93e4614c8f90a5ff4bfc3af540b85da3ffaa04c2cf28091e362b6878ca083107c8205407883a3f5e7eb82f88eaf044416d8f428e83498c38e413189121d043a387570de604c2a02c29d05ed3ae61768eb8a8070a747924fad843e3eb2a00c6331e013b1631b906685e70bcc76292baa7ff18dc9b951c5854e3ab282bc2a51e35120e38e84830ece3c341f490569fbf160493144ff8d42196432d84ff1fb536666fd8ce1036634c266fc47d199f15b4665c67505ce1a8a5f3d2631fbd1bc614c86f11f652f860888fb30dd61b8c9c24bc589ca196235cc6370d7114f621784aa848f06942ba419d80ca14f40ce4245a04a0bba121c2451b322f8412e824317cd0916123824519be09346654245848a097c6674247978a2f241238bcc97c336645f0824b17e93666130825b0492366288ad115238a07340db8b14850f17942f58286a44f00bc913805aa7fb051c8ab52bb81164a927c2c1491f0944ce0639132a52302541d780b4a3cf156410f92c0822f045c09c4f6d875a3db2300c08b026a479c95d45e181de050c04881388ac30e5494840d181720f242f080d10ac218029fdd3fb04aa09246cb53fb97e208f45f453f9978209246344d9b9b364fe45e7824519a14fe612d824317d1366e6708bf70492366a9fbcad9066a37aa9fac26f1c6d4fce273864f0c45) (ReplayFast.packedGroup 6 0x18cc81280950f4e227a4bdc13908be3cfa4bcc7bb0e864dc24bac6330c6225e24b7d2c70b7d25a633a944a92c31844350494b829209a426fc42f1fa912c626f84b0920342040ca43e381be0f8a454c6330f4d1dd69318f04895f0a7441c42699152258477989010eea09a44b493d312de252c4ba846d05a612bc4bbc76b043e4dda3bac9770eea49f44b7496192f62a644bb87750c5e25bc0a488f724fa24047b6943d12c2021c18e834f24760de254cc26912de11b4257876b0e4e1d7c4b4894b05a62a6448082f912af0fb41069262895f10d4134896f1fda126c20e895707420e4c4ba84af12c125a6134896f054a22a42368a9b0ebe38fc7f6849b12d210741c780df12ae421c1d0942d0a6225d254dd3d512023ef44544a99a7aa3bcca1e894b12f6025491d8f910c6648d23bac9770eea050c8a689008eeb12743af8f0d00b224040768ef3204a25ec04a923b1a69136607390eb107509a60a4842d11ee0cac3cf89690616324426c8775020a0a9413448f7a2ae23da4acc0e70ead254e1ca85590cca4e1c2bf83ef0f51253e14f90b491ef2a6c4ac936312a62a644aa862f24fa23dc9458f6d010e15844a74a9b9532255492386e50ee623da54ccedf12ae4f5c54c47ab883617d43d5475b9f021ab22fcc5f90be21d6a54ccff712a52a36319902e94ff1034a16477589b2040a3b6c3ad0a791d4e8d5913a8e8b054c0a881928e1f04443878fb285e70a641794731881a18d4829472b8e5a3dfa364c531086a42f4901410d821a0b321e7c471079d1afe2f493f48a4318e4290865e8d7b104472086611ccd1ae62ee90e30bb51a9e0c582828bff162c2a9451b884e197a1e7c419079d136e31b86b921e21ad226cc0410625133e0a493d6895f14c488d4271a3e2184423f91cd208509b61d390ba84d310bc07c80ed0f3e3f54480896912963cc4454414f88fe19bc735414d8c0a3c7a068c5430b9215d202ec03d1d5100ae274906e804f16cc3218339095900060a68c1d004e324402e80d1000206b40a68c5b0086069427b817104d206e40be802b029e02a45828b0305162bf20a7cc7118c20a2c614402b834a05f40c584f7008605c4134802b18c631cc1458c2a805706940be84f7008605c4134823928aa1b0c0dc85b30056133c26c8bb1185e308c19c84ad0eea1a9c05c402b80562a8c1368aa080570ce402587530eea1dec35386cf00560a2c5dc80b918ed00ae0158bb680bb03440138001035a06dc2aa81a528b631ec6258c6b09ee439c0c5817d154a31fc613804b015231f419c87530ef61b3c1458c5f04d62eec015c02b00b903460138001037206b40db814d0aaa069406894650312312a068cc1d0e8a09c487384f71cb1009e00081b9035a05340d2814f004e034460e827103122c043648c5281a3053460e8027029e00040d681a501a2314c63981030d8609e425b817d185638dc1458c6281a312bc0a78001037206b42aa80d103165142068c1a509d61b0c01784db0076439ca2a818b047209a45da8c59188e157c06844af804e00040d686bd153e062c554427b88520f72136c28b099d041e0839202804f009c1988335000206e40d68a9f14fe02a4553402780020534013802f04da133c0dc81ad041e09ea136c1ad153d009e0a78001037206b40a681a504da12bc27d851b181e2c04610803b02fe51546248c59004e08e412c824121ce2ed42ff8c468a3709b427d84af029e00040dc81a50a3606240be8c2515fa00eca2a8c2f004e08e412c824121ce2ec461185ff896e38da28dc14d000206e457d835901523052136c14f09b600040dc81ad029a06942ff826d0e56303c5808c21007609ec0bf94551892316432191e10a362ed43bb82790d7d1cae2ff826d000206e435e817d15fa026c5c346bd829a30722ffc14f000206e40d6814d041e17fc3bd86cf0d7a133c384c04900b51af600081ad18b517fe26d81a50a3617fc6078b01184200ec0bf94551892190c62c45ff983a13660c4817d184a2bf4321803b28aa30ba267ca9b02fa2a62136c001037206b4107826d04f72a7c53f809b151909b6025916b09b6519a0a7c001036e3212013c64309b6157c2ae85ff0e1212b2000c14d181a009c61b80011872070c0c48c328003009c61b80011876136c0a68c0d0aaa06941388189031a2a74a298c33187e053ca2884d90d79009e0a68c0d0aaa09b461c81c3186605f460f827b18ca009a13dc14d181a09b461c81c31866062c61f817d183e13ec0008c3b153a133c14b855518863b64129876d0d06190c34f89ae84db000461d84db099e0cac0a68c0d0aaa0694136827b004e062c0be8c43187e2a7460f864309f6518428d91e115fe13663bb8bb300761afa13dc14d181a000461d84db099e0cac1368555034a514c61994510076515462190e709d630fc2da8643095a1ddc395827b17662c3c54e427b806a3a72136c27b04f200d45d94001953a136461b814d181a010c0d284f702e20004621945504da30e461a81c3186605f4a3144d9829a303402181a509ee05c40c482711866070c61c4001829a3034267832b09b2307c0be8181186630fc2da8643095a1dec367800089b313640a68c0d0086069427b8171099e0cac0258731176600ac02e86d10e360a2c61a82691872070c619818b187e190c7504731829a30340d2804309ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1fca17fc49305fe12021b1c49d0ebe3c3482342ff8d6e11941f181290fae0bfc094862f17110bfe340841f05fe1f0443287f3069e0e4c972875f0ec21d8c39f873d0eba18c414e93370c9617c42199251109a0d8c1b0937100fa14ea35bc3e30252124432080ed26350f8e33d8b3308ca0bb408d8129083e1f5c83386b7082215f40a080870eb10dc63eb8371101a204c3ff81290c620f8c40f87c5053a11b43c58f7322521ff410d85ef24ae1fe21f1c7d706e2203440987ff0252107c23584970ec61d749cc87fd0c620c0c14e9337222217bc1f147ff872e49943ff4b898f4e1f5a598c2db1db5204e3eb8371101a204c1cd812910262e2431887c508da0a745984b898a2a2e243ff43e387c620125c4c51123910dc61b8881f10a711f47c24371825219043408b8702520a7440281290f8a0b6c2fa841b0d02132432084b90c42007c2608019266e1e8c393809702f62ebc689820905e904a661a812917120dc43eb84c50982133c42985991042133c409857f1026131425c94430ae2310c7184b8385b63bda42fc48b060e0f0423e906090a72e2426284c10c6e16749b9484388e2217a094c7d701162e241b884c5098204a4421863726e6133c2ce48438032130400f8c35012e1f5c26285a305de2e7c3f941298fae022c00f8c350032025c1b88b890606044472386eb0de61b8c3df884308f20b6c7848129018e421442982ef173a2eec9284853971213142608b8290872e2461a84c50982210c4298b838c6e4dcc852859c90a7007c00c80970fae131426085a305de2e7c44248438032130400f8c35012e0dc45c487d706060044262802323e211f47d780e31842168c1778b9f1706214c066884298432e2431b90a518410dc661a837117121f5c4068c2f10ea312434088510fc63cc49298832989321c43f1880d02220b6c9b793d310d1217e16a885e985f0dc43f18371186a20345c487d71c8e1bcc3df8f0910e21a0442881111c8e18cc79886eb0de620cc37187bf2756209c3c68c2e986f000462a4c3582862a8c5c44c2fa2be21a21b8cb8910b60dc240ec08728790dc65c48c350fae0e4c234837109361d7c74192ba86e3204c3eb881d1042160c1b8481d90260e4c617881c86e31f5c4098c2118860e4c181830521820dc43ff85bb086214441a34c3597121f5c1a0925d186a312461b93ff0b12208262cc665268d30de3eb8b890682497461a93ff068230dc20e92e50ebe1cfc93c4c49989243041a093ff186f30dc4264c498682312261ac34124ba1f5c2be8c35189343043ff4c47a3d6498c3af4c35868249743eb857d08d20d3c1a08c3521821f5260fc41d26e21cfc60f4c438ab2207a61fc35f16ed30de045858906ee0fca61ac1110c0130be23491e4903b18cc409881d0afe4c2c87c4b8b9c8e0e6c78c4b898fae30bc436848b085e49b442583911712206c0768ef326352e260a487d7186e131400f84c1003204bc04b8b89076e21dc2ce8b8a985f1fac3eb8c35103604443eb8c35103630dc1a78fb320c630ba61acef3186930de043808b287a206a61ac8a9110130be18191f923ee212c8a38876973f16245cf4c2d90ca17d44424b8b8b062e2a615c29d05f530a60a180ed1cc9309e6798b7d0362351a612cee9270d308e6988d6d035a37ea610d1a92121307e3af92e4977b498488a4bbb8a6e47225dad09521a9207618180110046007c00c880523e220725d9c8590fc611e4239885090b311ac42c4bb185323b1a42fc5fd1ded216e0a18aa290b311b4233884490af03b493b4341876a0d0242ad11d193d214e181886523e22212428c30310e247c442f484586060044011801f003201848f887ee905b19d459948239e1a3c22400c68306c11f5e411885302921f5c4228801105a216c4118853085e391c37987bf1e123f5442c48459046214c0a2842f01da122c4168aa3263520b641188531d72208c42987d7060620044228851210a031c06f882d05a611dc75e48459046214c3eb880101ce3cc4416884510ae494c42c8bb110aa087c3ab4bb19046133c42948458fae2004798882d1c8e1bb43ae841b0c620a749ab88591ede3d2a411c84510ae10d43eb846d1762200424880ed24ee4aac42d862d1766214420b8e3f21e61d7c3b0876b10b23c3437187271e063e44222882d2756208c3c6910910a92ece18191f110b20b6c77593bf0bde0f8c4164bb1908a215c3eb8303022250744168f1d10a22d6e30c83e2908b1f5c24e87630eba107c181884510b24e644168631053a4cdc8888b5a908b1f5c24e875f1d0619d44228bb31667124408d90fa908b1f5c24e87630eba1d8428f875f1d06107c23f88511e2a20b44228e4710020a7499b83c905420c0c0a18c6e908b1f5c24e87610a3e11fc42884931666111c3af8e83242e211421992ab17622ece72388009763190426484c11de618fa5c3c47b24d52d6e42885ef07c710a41f14b3390a611b407688010222214c5998fb50936214a599c38f24b6497258dcb1b166606cc5ad4461889e118259fc47f07b92c3e2b592d4961b10b432b478f863a0c2c3c74b0989ea4f2a582d45f16192c0e59f8b1b034e2cca138c271060647c257ed36107d2409a138c42704e12bee6668bec9553081c6e74aa78322443c0cc4aa381da422a550c21f0eb52a6e26185a29533252c45188ab01da) (ReplayFast.packedGroup 6 0x113c1654b35966a34c40e08b3a998734141018d32996f4b6c65b93391ad932de89881a9199132ce1828307070a048a656ccb31a9e32b40d481c3196d32b666181b71959353e659914303924ab2697c891011623325fac895234a23422f6cbdb09990a1e33a82330c160a1c2f6498b8726262a5eec57d122a307c490446f88de2fd25edc47f0ce218243504bd9860a3ed40914b418726234259ccb4116722f6a5a0d2fb16732ce4128823f1a9d2ce65ee823b17b12cd60d581a916c92c8e5918b35167206ac5a04b39966a34bc0e08b38966b070c0e281ad16692e366228c5b040a2e3200dc01b1f013f961df94469fc734740df8d469f7732ec65c8cc89f6b0ebc1c34faf886a148476a936b27c53dfe00a800901c531062148752962f00046204b15962a2c5a59fc41f092d1d4e23f900d0ea62cfa1eec75307b932e60d381ad19e52d1e0d381bd16752cbe7bf8cc8962f2d1c58b81cb25ed2c5e58b81b3165d2c9e59381ab19713e06006808495f74bbc57d4e6ba7f639ac5e74f7f9a3a06c45a54f799b1e072c5a54f73801646fa7b7cb29199206ac65d4bf1a7be2fc412b8259179d2fc65f8826119b13d2e27a90e69e93086469181bf037a2df279bc4b320992e9e5d38e249ccf03bc7334f218cf63b7276cc4331ff13ad61518ed89b073c847874d1b85d24c125a3cb151986346c0d88b469ac30be438e87251abb3c3479a8afc9aab16a42d88c549a9b08f41208cf6998f068c876811f08c532c658d81b9039632c265fce3b1d6932f665f8cbd1aaa08f46634cbd84ae090465e4cbf9ac232fc1258d4c9aa335446ae82411b053cb63b382f69e1f10c431b8ff29e0b100c2a68f529dd711e48114ee9828a03b482b4e619cc2485a76dc435054a3f9261ac2ed18693a8626b8b1e9d3b12cc9124e8d8c0617b2674cd3d16e606c467446c389e207c43614e6b99b208fc6684e5986425042721c41f0bee4e5c7f54e418ebe4f326e7d2bd0d15372e31b842d2512139c32f4da5802a05ea6b4c04f231934660968d029a03083c1098d0094e30b5444d4a698292040a129c25304a21dc2385c70b14d229c252fc2a323b50a161508284948329041058a5e994705541e183c11945345e0aa83c30782152427884cc994715247dd4c9d87860f048774c9b877e4202535c3bf08020fdc1a4934a8e170d6c53540b98e1602e2641c40507ee042263ac3bf078a10141fb91c298e70efc1e28f3698df135c27d851898d713f41e183c109ca4382632c5c90a861672631c0392371318634b8c6096c70fdc9754b4183522d8a591cb2318c62cbc0db8b4098c707340dc8d1896472d1c68d81b51ad12c5658a81bd038a06ac65b4b15962a2c8c0d38b38962b06b40df8b1482df05bc141475b8b021d6a534c35f14d1318627693dc98bf12cc25a859a94d70d745354c3f9a9608446894bf588323de25e6c0c7242d2f262198ef08ea30b6c08892808c7718f431d8b0e851f0a3c5b78e1306ba385a147c28f1c460d6c5be428f86b230fa127c751049e0a3c5e4825717e9093e3a8828f049e094c5e64c49805a48a40ae4c4386561e7215ec63705dd0aee15e82ba96072c0c6218cbf035632c2621c1bd0362345a61ac11b21bd30be18890c7286130b6235841f1e1e413a186c335061917fe20f8f2c89c719e42ff4037806e138a610c1bd23f9126623484988ae707742b94b0d8c6e2c3205cc24d01712ffe2f293f28dcb1a043724bbba4ce048a5dad26902450d5e03b8356975f49640914b9f8cf64e72322c41b0c892e761ca92c080bf0e5402f4b898852435a599d30f26192cc624992a6938f10748b0488588fe4c92432c5c123aa43e228dc4b3097e18e4292851b0c51217e2368bb4909b03b48ef813c909300f492091870f39211e124824d19ed207e8938bce902736945ff823f1b95137626e92008fff32743ff85ab0b5e326a3ffcc550b4e314a3fecb771c46072c67647db925224dc2fa89348faf390c2088f408f830b5c17c475982c62a9a300c35f1bd517c60a4936285ff058c150819082470bfc07381228253022c09a41238fae04a417f86010be2048a35bc2a10211048e09482ff0246180435b935710e11ade094927d05fd180609482ff024618043f187d70c620a7435b86ed25751ade3f786410eba44445c387da8c03048c17f8129138e1fba2ccc42f20b9048e429812287e70444098c34f07261802091c2ff024604a43eb92650d6e211c31880e7069e022c18e8421072204c2091c12905fe1adc3ac885f021e18c47d9829d0dda1d7409187e71ebe49b43ea412382520bfc1f986b70eb21f0442f810f1f661bb43ae859925062124167842102464f823e0c29d10be043c9dc475990d21f8c08880e7053a4ac21f9c3f30d6e214c4344599a4da21a21f9c7d702520bfc35b84c5098216641f9857f24fa21d21f9c3f310ea49b432093191e9221321f9c62f22be1ef4769808b07e51ade17f914d025117c6045903286e3421413b926e85ff0dc424881290c8203b42f882ff085e4c6a17fc5f106e203b417f8491025219043eb88750c5e4c6c21990470b1225e442345f19de60dc21f1c2971fc50d8e1e48af885ff0dc41f182ff0252124432080ed08524c6a17fc5f105fe20b4094862f0fae1adc1b187ee8d6f410409445f185fe2ccc3318129105a0f8c4428c2d1662)) (q (ReplayFast.packedGroup 6 0x8028edd1bf05b60b3c8c3827d1de611cc435886d126a27e40888e470dd61b8c8e48d1b8542058c11182ff154e05e4722820103f201e40d08127268a346a8e4c60b250946fe8c382e3230e09f47798473078e46fc20b8fed0ebe1dac74187271c8e3bd449d82a102c61e9448d90a1257212628dfc473078e24d40888e471d7a3b248d586eb018e0a5c10c821f0dc627cc095816300f208048a29330a30f09f47799129a2520b5c47f917b12d944a62399035082e3fb43af8e831e42419e10d8fd6a06b24d45f0896c9e43391c47f4edd843609a276dc52b033139760a181028c570e643154cd3a0ce39745e64999844a26625cfd1170d3e334c5cf4ed789de0d1272ec63d1ce1392e72582369b9f027c52c4dcb966a35b266ecf5b0ace3dd25e6c2ed1c9d296683382ed082240d24e2c2ed02360b3213ed3d304f911862309238920346e494d434b86962402303ce5d26c109f6303826f078e0a9c13e486f897e461a13ec27d288618dc33d86b3086a4a2432f86291e42130c3b6859c84fb0a9c6e5426f8c6e10d4152865f2512052429e8f85075a113422786b31dba040c13e826f1ce20b2a33bc677211d1d661538fc48c0f181c3ac886f1de6105c23988719fda1d7c3b58e830e4e391c7c8890a90df494c77982a5082e11cc7f6875f0ec21dac741851f0e4e391c49e82db05f2086410d88fd02c60664553853721622f3448c47598c0e3bcc49987591e6226823accef3126611cc152925313ea0b6c7238ebd1d06031c38e90b105f208643ac93328c0f181c20b84731fda1d943c4876b0e4e10d431b93730afa087c17d82970cbe14446e746c79c8e3fcc77a46078c0e1b1a3c8c44f02711b1e779821f0cf6423c21a8637237e1b1c16988331062242408880e70f224c7c14b851d0cb6337432f46c7884619ec9ec8435121220244068299054e423c31b848f0cb6197c6dc8a590c06183c76e8699055a3b5a303c85b043e18dc9b98435054a197c288865b0c0e185c76d912905b624dc437887121b2275c3639417138944a62be8edb22524f6449b512985f21c8c3c4871f1dde10d4152865b0bde3bac89480c7021203943ab88fb05c6088c6b651c38bfa0a642ac8f9aa37f3ef49ec8ef31f7a242449b80cd0bfa3bac38f8ef4a253156c34391290b7946ae0738f42a3533bac38f5171a02e0bfa7e7c0cd22e13f067e08fcf236d09f613e82732511461e261859ca2db0b6c77a93c113a145ae1719350a2c312041c0513b882e43be4bb8fec9fe70b4c16d890e9f7b0b4c16d89a49da3184c15192889b9f087c1d085c093db0e842df49e78ab21c7c3918eef0f124acc7f985bc93a3087c2ac8dce93973ef437049bb843e25621e4ceef0e7a156495983c9264d138e7ba81a109c526662b5852b0bb9259e3408cdf129517ee25785fb12ce3ae44f389eb0c5e3db44e589d1208e1eec3a1937127fa26ea4b3c9e724fa24aa2fdc4af13ce277c2fd892b0f16266448ac2a1053a050c63c45fb93ce4e044ef44af895e17ec48a8eb913de3db44e6928b010e18cc2b04915925a24544f78be70e820b5c169896713360a5c21781492715245610f842f02923b444ac89ec8bf712bc4f0846d0742126c3af8e831e1a391c4968ef321dd12be257927d085e05242fd89151eda0eb48b0847d0949245693e85fb0b3e274410f8915251650640518d90922b05242179161124224c423e90d3227517ee0a4842f1da245ac7b6892f043e18c414e82db0ab20bd47cd87210bf61d747af891520e24d228b5c42f02923b44779821f125e248414e82db0ab20e542c1896f92de0bd28b0c93108ee24bc29e82db12a60eb4490513b9f922452257d13b043e12bc494829d1de648dc4f251438292491a89dc29d275e127277ecf0d1df92e7610f8b9ca2630d442a951298bde408283ec39d20f92fae4958beb1261449e2199348a23b0e841ce89baa23714cc9a7511581de042a888d3670169443e2ae8268a18324a486089e2a1f70e4c1ca89de93a327442c48581139527464e889eaa1e318dc8f7924897d70e845f550efa21227ba871c0ab014a2dda870c3a125910b7e77786e3270a111416f50df8896117435050d78cb218d431449c193823fa44df50d589fa197a860cfe913c942f62d68d66a16b050c64250b382da4512315c08b0c553b2e7659336a12b3b0c3e050858366363a5e4c9cb0a6e2f22830c71d0e4a1c4479a8f931fd9415e4988907277e24ba829d0b30e49413ea0e8998a09b0b5c9884cc184363302821d0b10eb140ce16982db133940be8e59023a24632da7fcc38d02453fde20883ff054614cc32e4ff59c8e24ba3e0c2210f8110fe0a1843e9fe717bc2888b0c97cf160410f8be69fd714c476c473b853a4d321f7c39f19310aee1ab82ba861f15fc33284750ab20d3c1f7873b0f520c3a4eec5810b0627726ebc42f028a03b40824d29873a47aa66aced50d3d32c60a18dd6963732c46948b1b036233526ebc0ed012a409221fc095075e0e24394845f087d365e00d91bc9a9b10a41df91831d5134562f2863e967b2cf46cb8cd104ae36d265ecca904c22f0259ecd4d19b2092c6eb4b27967a3452581cb03164e32f27dac56923e23d4c0208ff50f392c9e11e8241164d004e0048013010913ee02584fb22d93e0633a82ca9a9f2cd46b6931d16952f661838bd89a0b) (ReplayFast.packedGroup 6 0x4960928fe901ce3f4c0888f4307623b72092cfd3054a049416d86bc824b3f4c15281250d7b24dc71f87610a3e25da092c2a508e6049420b8ef91eca17bca1d43b1844e0a9488d41259fa624dc78482db17061edc9ed85ef0dc63bbc10c8ff7287e4e1c0638555024a01e40e2916b11f5033642d831704fa0a9c4348fd30d0211cc06683b119be252c271807d0e1e24443e0891e819b21a47e98fb7082e033435e82d301ce217c1c7839d0d92262235ec8691fa63edc0668111082e429483986bd0bde1df483e8988819b21a47e98911019a428448f83b50d9121a643482a5099e3edc53f89451f9e2442434c86912b6133c53fcb3314fe3eda599cf31136529fe7e78e5092b7133c434811112b63c744fe4977a14a41cc20885ef226650fa4adc86905b604442398e471d7a1bac06386e31dde04ac03c943f1fee17bc34389590aaa071410c916b1f9921a64a2895b10d224424adcfcf099e24e2434c4cf05b611cc49c84170a663f5c10c821b269e240a433c6390c6a2c3a140c2e305011af629986bc9043105c83348118c66411a407c5ef21111f060668e6102491b1e03e81250dc61c7ca2643f585ae0b6c13443178d8e510c18b847310b6208420b8871054a1b1c309823910b6208413e83170f8238fc3b086e30ebe3c3420b868108e618cc8d18f030d5e204440784450cda19ac2c383cd018e4eac1fa88fc904309f436383171042268472f87c0904311cc9ea8f5105ca24cc72386eb0dc6044443388692756346c4b547c18f8226b48ed89f68f8327dc9ea917b127d0c5e13e831710b61f044bb88208eb7087c3ad4821973a160489d89088f83087c23987c1082e38fc3af8e831fae0b4c72389108f83269c49c82d302223f023add10905323f8218bd3d5062e38fc3af8f0d0d8e09f48848e3f0ed61c9c3e08fcd1c7e1d84371875f1d0611cc17282ef23323d4433a82a51c8e20841118d1b02c64ed408781a126550c5e363827d27aa11cc88b82a50c261d6c06383f50c260b941528473222e1d6c063828905de16041e3914305ae37844ad8bf318be40c418b475b8b02184c3ad82d72286160415283c70c66442487a87b70a3e485c48b8eb5238a14dc1118b3314fd450e47d913b8c6643d288bc93910e6391c741871d0dd61b8c7a882e5022221d43e08d1b12e142568848ec39d863bd2810c537282e0a9c35e4fcd920645ec4b84fb7934e3cc449c4f518cea18d41198e8c92b73d444ad822127b1256e7e6895a9ea3248c47d8633212a457a774c2e924993b4e7d38f02973b03345ce428182c6493c7db8280973b0b4c3ad4771a042170a258c0cd22c50f3671f87610a3e105c3b884b1079925de97f8e3e82a7054c0a8819085bb0b6c23985fd27a20b72099c3eb07d204cc1628e548eb7087c1e493c105f11b1e3ad814904fa25dc5ce842d0c66397c363811120aa43d4370858113564eac152938b04d11b1e363893d27aa26aa72fc0cd13bb0b4c72f46c78c66277488487bd0f7e3b4c39387c10d8e2f8413449dd829210b47b689dd043e1abc3df8727278a41e25ceca03043e216c4a281111e6246ac4d98aa197c2138a4bbc75b08e625dc7f4866505b610b49df8f091dfe1edc14b81491dde4e1c550885b12164e2c9474aa18cca0b6c1e4497784fa25dc09782ef0292322a4bbc97710b624fa4bbc14926f20b6c2398f6d2516021c2ac8977154203342fe91a91f212a865ce899492ef3ba4063916c8eb709f43ad82db05a625dc7a88e3f0ebe3a0c78691171c8e44245505117886a50f40a180ed012a167c0858ca7054a27744d54f51934a27d4319858121ea4f5449b4977936627f471f875f1d06391c9ea89448eb71d6c06689771cbf0a64a0049779cbe3f3c71f89771405397e4fb89fd043e470a3adc85b0eb611cc1778e511cbe3794171923102224ccc8d54e5f82223c7488b89f69ca304447288f1d1ea22692728cf1d134d1d6e42d84730eb6242489d890a8eb711cc55082ef1ca23794171913b126e4ccc332875a9ca344ec49c4aa1926624fc785893c91ff16043328aa08ea30b8c13443c98b022a8213ec3c91cbe3ae479883c711fe09f472f8149248e1894a0f8ca88793397c0a492470be23ae421788ff04fa26bc48689a9079226441d684a50896087c3a880871ca20fbc4c243c99cbe17c447f827d1352052492389af1d7224341ca811105b611cc7d98ebd07921baa72fc27d22863bcc8f091e5019a397c3b891290bde454617391509cbf479416991e104fa3bcc72f8e3f12ee24ea8f2cef311fe09f448681111e3a478613e88ff13463bcc7988934a3b738fc8dfc76b0e4e3e428c3c5352589458e2fe8eeaa2873bcc47f827d228604447988f1d1345450e48689351f9e2502732c5931f4123fe732914311fd445e088821f235523fe47f8e6517c310bc0a48fb891ff39942f88e6504fa11cc75c84e311fe25cc5f0893a91ff138c0a488ff211b3af48468ec891ff23fc4a08ef505be1c7a271c2d705b6252a230d1c905d219bc5d791630ada445c22584611e3e138c9b94f119db649ea732d1bf05b6461c13e8ef308e6476c20b8fed0ebe1d8474186e30a3e391c4a091c90241049e10081f900f20ae478881268243206c40b8417059e11cc15081631a36088c09082ff154e0f34850817901de0154184891b1c8a10cc7328343014e))) (q (q (ReplayFast.packedGroup 6 0xa9c4bb89a508da391c14c8ebd1d06031c3af86c91fda10744c449a588da04447964977a836269a4bac9fd018e11e475e495f82e61b024adc38f2455247ea09862d022221ec23c8ebb204d0d2e208846d0696420a482c123075e32ca30ad41d134d14a621386150a52195a438c85b102a0b7c1d893d310e2216c2368ff3084e08a41538533032e05cc4ad895f120a0a6448749058a663be42f7865d0c5a463c7b2841d123e24124afd06105ed256e2998229054e065c0b9846d12220a648308f9090e3242449b93bf1271217e1c8903e8d9314c484386c88de714c436444e38b264ffa1d8c85b05be205437984e308da109c42f941d1c8e26ac4388e8305b610743af8ec91d7a260c24d82970761217e4af82d305b6256c818885e92bf044423693688763031c29b838f0761256e2368b8b1325217e4c380e7083a0e8c42f491fa77e247a2b0c46d0ac1138e271890b08da21c47c8841d0e4a246479a849b072640c449242c9a37e126a161c2c322ba0b22490c7251e6a503a379c85b102a1bcc490887b283a3fa44d349219f7a24cc49b88ff12711bce40a82df10b61bcc490941d1341248642d82df102a1bcc4dd887ba83a2692379c9331f7a24dc77a871f1dde109c3ac85ef0de5138e7f9846d09c5213e10f86f0902b0b7c35ec619054a3b3c43d42fd85fa23ea16fc85b019a0b7c42786bd102a2484a0e899c924343349e9941d133d2056236890720ae4ffc2c988151241213e066885b05be40cc427895b209d213e819895b12551af6494941d132d0b7e066885b05bd0fce16d8eea85bf257c16f93ff175e164c35e877f08da200c1f9884e8d7b21743bf42df92be430435e82a5086a11b416f8ebd1c8e031c741875f279a126c20e838f138214c41d8d08706910b7e49789311e121edc16f83b111f1257e4ba82db12bd25d649789e313d225b6236896587423c64723495f854a256c49589df13d2272c2f190db0436031c10c904312c9256e10f82f90e3a1c947418f3527b23fd4870892890d321a417c487b81be50fa43cc593211d20461c9881122cd21a638e871f1e1a1b8c769481b8436501a40ac8151f2120661df939b1d2120561c99052902341ec24d47c181ae4a623c9c043068915861d0849b0ec21b8c39e8eef0ac10bf616f871f05f91e461078d028ac34acc2f785590ac21a2a379c2db256518761ca91e68ac34c9c7d383090f25138e1d090531de912c62ac89ec85bb104c02a8190850f0b4c16d89b282830ffc09c40d58f221292066c28701aa05242178fd502820b7406684b11fd226ba258ce5f02810b7606a8149085e3f540a080cd0962243416e8940896303540a080cd1eda397c4d789910cca2a347a68985052e30a2143c28715420352093c581274d02460488126850f0a1c06a814908e6426c1a5c0c71d790a1e06a8149085e0504066847306960a1c1db83cd9f7208a48389395207a02d2143c149085e0a1c7ea8940869703540a4842f062d049e0a480ed02323db40918126862f0a8483c42879276254c3b6892684fb08a48c891470a6a0d2a0a0c0cd04fa035414380cd04fa05044a180d5029211cc846414181aa033413e8141050f0b4c2718be113610506066827d01aa051421781411f221c7c2588fd514090506066827d1362046c066827d10fe220406a8147046203b42f08119024f009406d8dd681ab050418b828701aa049a18bc28702820354066827d136250bc4a14287828203541438e3f0ebe3c34066827d05a626c46588316850f050406a82871c7e1d7c7868cb1019a397c18bc81113210a1e13e80cd028203544d882991e2d050606680d5134609f472f89fa824f105c0668e5f248a2432090c44f1ea9035618b8561024e033406a86f30c3a38fc3b0851f0dc61d7c786841705b60b3c11c84730c66491478186af102a2064336866b0b0e0f340b180c7050e0482093c31701aa15843e082cf0c3a1bcc71f87610dc61d7c78684731e061114150856d01da046c0b18225024e4c540a048178cea046c91c8cb102461c3a3e0c3170ac238fc3af8f0d019a18cc88490471962276a379ce3f0ebe3c3474182d7019a09f479089750d5e32c44af461d9c7e1d7c78682db059e08e40668473078e0fd443c887b0c663c0c357866d0cd644242c389ff079a0a840b18225018e3c42093c163044a049a0b7c61d02dd15860668561062e035416d89f905ae25b416782310c6624d472386f30f7e39544f9822710d621b489d90470afa0a840b189d5228a4c541d780832315158618b80cd01aa0b6c4fc82d712da21ac43682cf0c6650f4658870f010e27542b089f28efb01e48a240d58efa035418b8e3f0ec21b8c3af8f0d082e0334239924521e63c0c40d8817128211147d382e5018e44a40b182871a351df606a83171c7e1d84371875f1e1a3c0c78b8fa7052e031c72e40d5819a09f406a89f905ca32146f2814305dd0356066831710d621b42398f091fd23d343db8935052e1b8c0a180ed020641c408c80d48e1f08c41138143023603b408c85e1254642cc012431784fa03344fd8e3f0462033413e887f11021d7c7418e471286050c08d80ed22fd04962f78498819b0c5c06681248d930ed4a164125854e429420884350a4214cc1e382290332065c084803f1b4a038a066c317099e0c5c7e9885b019a049435ec3b107e9) (ReplayFast.packedGroup 6 0x1baa3abd3570119033699b87a30e4e5012046c0cd02661d5c407808d085e4d7c2fd480f829202323fdc58912f2411a3abc2df01191ade26c8839041644ea357c5f10bf511b62c681a1226104c623b807d04364e42093c5891021023635b81270ff611b409981310d5e10a4046885d234644eca0e841d130a16248da89908d6f04c435486af0852049c099849101da046c0a181191fb24c6c2f091df018e035c01289dd106d04c6357812702661d5c407885110ba1abc04686b708fe333c0938133283a04c416b89488d6f049c42e86b7026304cc088846d0ece0be410c82f7052e02345d786af0852049ca0e883f106e103c07580ef209a04c45538949132205942c983af213e0e2a42ec6af024e04cc486813308da10a40468f910e4a3cd47f6849b083a246c8da8393124d20fe7648ebd052e42fa407c429092203b408d81431de604647ec931b0bc2477c43f8f968eaf049c09989fb1de61fea31dc593075e4dcc31d85d88dd70d3c42f46af819a04cc4f0846d011a1abc4f7880f10ba24b2357c133019a049c4cd829905a63bcc764892c824f21ac09386af02661aa47b0808d107e1d5c375480fa0aa21a2093c6af10d6049c375808d0eaf089c370c0df08520a8437046eb9ec202341fa86eb01be10a4150908723211bae23681330dd6086c17c8fd70e3a10747418e4712351bae0998f2112aa3a0c20e8e40824f21ac09989fb0d5e04cc49a81111ec227e423c81271c8e1bac371812b00f23bbc07380df0eae3b2410c8297206a0b8c0b18289101e0802435c1330d5e023406689e1125a11b47238e8310d31d7c8d8849b082a10741c989bd236a2732357c5610d5d20561028d308d5f1abc40a8133019a217665888a91399205609980cd0ac22782357c133019a3bcc4f785618852037c7ec4127826621ac436808d059e0b6c0a789f8811b033409985fb0d5e02344f98a0108da049c49d90cd090627fc7b08f911351049e0998a01028632c42cf944513b5023604681330d5e03342fd88150ac22172046c6af019a04cc2fd808d1962050c093408d823610a4076849102664c6c43f943d02863f642f0808d23be3e5a42ec13313f6425416982db13463d844fc48518266250ca0e89b0907f27ec49a8fe913f120d618283071ff1200e89a8f088d5f3bcc357813310063bcc35788158ff62054236829912423c9240ac46d026625944864803927650744d446b782661ada3fdc1331346507449a46b785a60b6c4d746af8cf6033409985fb08523d8406f86af1de6158449d89ff12b2086410d86b722e225ca2b0c0cd026617ec06f8f610852158416d83f51282087c41c829704461b822b0c46d1ec2158408893688dc31adc0b193888ac310a4099856112811abe09980cd0bf63d844f989f91de626ec49a45298c6e14a430286ae84df088c97341338266133c13746af9e3e4ffa352c3f30e3d09be09982df04dd18560a4933a85bf11ec7c242c9a62a02c2137c133288604cc42d80cd059209bc16f82db13d23fd488589f085bf4f6416f821f13d10b7e764829708f23af40638a6884df0b7c137903285bf0b241378e471d061c7477a904e859324ac49782db0592425449842c992560b6c31b826f120e19ec14c86b305ee15f416d821f13cd04ce16f81330c2a0b222f1d1f10c220c0c2138fa508fe3d5c2f18f288c2b184484e45e39f6a19d47ca42c985be04cc42d80cd1fa60b242f193d3283a11b44cf924521fa10744c58feb12fd178e236890705320b4c2f189310c663bfc17b84450e3a1c7c3928f0d0dc63cd435793ab093615f447c838f044e15b42ec45e39006201484893e71b062f72164cfd3132e24a416982990222039c72386f10dda1bbc38987430592279441d817304320ec629982a7032d0b2642e868110a242449f38d830afa27249b889b88267216c16f80cd07621b8430a82c90cea178c79480d708da47c40208303018e5054922913b21fa10742be8133106a260c1c9898f213e4c8a099d245022204ca2f1c76908da3ca48f880410606031c308847f084e505475e883f059e0b5c352881512990b2679480c70592178c4ee890a8bc719d479491f100820c0c063861108fe109c4ee87fb0bc60b3c16b86a511ea20569cd85670f3a3d4c8e245e39e52031c4ee87fb0c6619d48f880410606184423f842710d23c04110829711ea0b9c83586a50cba4e6c2f142c988da1da448882c9127d18563b48f29018e205433a87690c2a3ca48f88303018e184423f8427054e21c416782d305ae1a9441889472736159c7318f531d5921c60888ebd109f10e472648159212277449c47698c22109c3ac46e187621b843b4846d12ca413a3b4c46d1256241c164c3a105911b861d8899713be24a41698111109d0ec67b083b08bc7159c7a943b18762494c23685e312da27ac87e838f21f62f2488e45e388da2faa1d8cf6124a6277c494910d13c9053631b93ff1e1e14a40a6434b854a50e216fc871076220549e982df069610448c79083018e247c16982db1f7a486c4c3434b850e10441a5897521050b7e42d82df07624f4c1778871102a25dc088842704520a9c29981990cba17bc302876910f611b477186630bc60b3c1fa82c321fa44ec0ee895a8bc711b424182f705f2255c370875f0bc63fb4063841d0d920a644c3497787624f4c40a828710e2)) (q (ReplayFast.packedGroup 6 0x192c6ad81f90f360ae4438407b931a1e8c4c0404590d201ec05d80911272023414e804505420b946dc4045812202ec046829d1212011410c821f043624cc47d807d1252098c0ac863f05ce1df203ec2290cde123c4068809085211fc0a7813f199e0aa415588fb0ea61d547ad90af1a9a2c52022c08d053a18c417a87210eba1c7c39e809101760234484905b125211fc1df866f091e203440480cb025624cc7af8917008a04c40ba88fb1d5201f45a5417585ce35b2098c47701760244111818f11f63b642ae813100fa248c2219328825711fc214814f045204fc6678c5b1f620aa43a980e99aae092466440cb85ea1c843ae871f0e0a024405d808d1212416c494847f085219bc24780cb12663d7c48b804501d20b9c1118d5881d3024423f83bf11f61d4c75486c702ea01f4063819b0dd63cf203dc07b011a03a410c812b0eae086c318829d01ce391c13486ed02c60a84389916f032104ae10c80bb01220234099893708f2086c31888fb02c60a84370819912521f6c2888645018e0b8c73e40e9a7b201ec05d8091011a24dc14e80e912660a846b1822305f903a6046829d0542032e1148d6280f721a403d40c9875e4e549d080b480f70234048829d0176201c4058909126e11e42fb8631280a1c7438f87210e221b8c77783f30eba03a43448687019603249cc8647088a19a433384d11f2604ac0bb807a81770a1c05d81d08327058c7748193045605cc14640bb811a0a7408d808d093a02ec3b587270ebe3c3435482f720920b3c33192390462046c076814302320f342f940bb811a0a74046849d0ec61d7420f90e50c5e192c269876b0e4e1d7c786871119621e2c17d8d35209213e4336866b0b1220a441580ba8a3b0b9c2b685a084fb19ac29d41d1850e09f4046829d05ae074213ec27d050d0f36091809517b22eea13ec27d0462046c07680910286046465885e102460a848388025104a088c0a9427d811a024414e811b0c5e03b413e8825104e251c82d81430232178441e896284fb0f3433a808d0122046c31782e72472147410f827d05a642d213ec11b01da20cc4d08143023232c42f0898d107a1fec13e89808a3b0f34046829d0a3909f6219827c8a3b0b9c046862f01220bec38e8f0d208e1a94658851c8d4b050c1118c4a879b02447de808d053a18bc17b8f9d0e3a3c34658904713ad0a1e14383cd0d4920f68ef939e8d4b3bcc3524817834a069c0d58c1121d22c1a3a6c29d1ac51a96048887510e603b408d86a5046247b2352c11b012221d42f086a48dd72d4c34b8b1a8dcf400c06b8e9e8bf317d43574585a61a371a143cef3050d0ef611282fe8757058c0ca428782361b9c07683ab04620a1c33a83bc850f0a1c24e876b0e4e023425782db0e990eae143849d0ed61c9c04683ab05a6500c4d64287823603b414386750b0a08c41dec2e52472050c65885e10232048c1de4585850e169424e87630eba1d7c39f808d083e12bc16782d3129a210441e8631053a4cdc2b6864b0bde32c4a1e85a1132a021c23f91670dd6267c27c85850bf10a1e0468915093a1dac393808d050e5012373c091028632c477989d912e21b9ca2789f68dcf32c4091811b0bc23bcc0a180910d4a0b8c40b8f2313f91a960468091053a21cc31880ed028604644d3905b13ca10a48ef8f971fb118fe04682d30dcd16661508dc083a3086c17a871d1e1a4124222813082eb01f40e840e982ea03a20e8c55d03a114166e78772895f12743b5872707550f3624e876b0e4e41321d5d405011903a6074829286f30eac2cc431784663ba2066c0c71bad024642980910d6e05240668091011a17c47c2853d22ae0c5c1c7891d1f5a24f218bc44f029203b409c80871eda10bc04884af05be023418b862f133a264c14e841b0b123ddc1a787fb0a220de44c3831b22b50e0e7618e54819b023404882df02660b6c0668f7b0bf5033616d8479011a12bc16f81331ef60edc0a4842f0cca40a43db87bf1dde1c9c9c38555019a0f3448340cd876e10bc0a484a50892122c7b6928b04fa0a7407686a9019a0bd410c85d70a2225f4210831712fd03361c184130a0a2a6c31f4091811a49f406686a5011a106c25780911d72243c2f8829d127a500c31881490e421d743258f5f0a22247415093a28123251444180911365033616d80cc812350f4118809090e3147c14046af8c620a74357474da806280a066c6a5019a0232357cfe70c9103362fa841b01991a9616f81330d5d12be257927d011912be046829f05be04cc3a686a50b4a3f44257474d811a0a7c16f81330c5e416c2fd8149076e3d8c3a69295125d1d362178149094a113c31780ed1eda04e40439295139e0d3c2c487fb06f226fc18d8eed20051a9642986a505a60b7c04681330d5e11cc78a8f8f0e9a11143d786890be224f2352c42f05be023407681451d72414404689f1020a17dc06386a51f211e8e094808b0f461bba426c143109921b623a895290d732cc8c5431782860c5a30bc229230d0ba630b8a5e82df0ba40b7430d89aa0c32434d2830119217e33d89c490bb00b4750467d8cfa488a428c6351d1920fe26b8c208f171e2c0464837807a405224ec49d011904ce3208132902342442c5858f27ce048c76a480f82a64ed23d5c4710f551cc631c87308f03318c3c046b7811a0a7435b47a38e86) (ReplayFast.packedGroup 6 0x48620e8c35b1be5066e1038d310a920cd426a92150eee1dec37b86cf107e2c746708b9b03ba3aaa09fc06500c611cc6984071865e066c1da813f00e207443ef87e306ba14d48a385db248213bc01e88490a860c8419184cd1cda3a545ed857903c64a8c11a82ca86bb0cbc30b819a866f13bc837419b95b201c40e888c1033600ae19c83331bee00ac6f5432f80e212246f981d111c204fc6b680710b6e16e42d88dfb1bee37f4272907503c60aee6988205051b2e6c04c8c84833712246f9413f845201c40548df3013607445318a6511c20e7c1ca88c1119a4114225845d06a204fc0f68eb300ba0d1209fc1d11bf61a8c131407183362d940e8813f051a0ed405882bb114601c46e542bb9be60d746fd8d6d05760b0e0ee808c857714d49dd85da851b0744470828d027f14ec11481d116ca37cc1ae8dfb06b637ac277819b11c20e54466822301a204fa0cdc1d111822d9456c819b0576228c1148d6d239607147448dfb1bd64fdc1998df70b9a37ca15dc19b16ca2b640e888c1044e35b426885550ada239423a82bb071e0ebc2e685c7119a37dc6fe834f063a0cd4106878306e50aee0e8819b16ca089c268856d11ca2b6446087df0fc629846f980b125420cbc19b80950c76224424388e68337074446088e1073e37cc15d88a3033615746fd82c30aea41d46fe83dd0a92372a1eec0a31736450418742c3a39a13941ee42bb91c2088c146c21f1ad901c6038918484270d6c6f541d18be2084c6b6828d08563f248ab83b320ba11ec6f982c303a202640418b9b1cae4a5c190881503c639c46fd8dfd0b6e0dbc46741d19be635b45b2835d1bf60aec0e881a103ed0aee2b894291dad0a3656c828d16ca084c6b682bb0913029c64242bba02237cc8558deb0666230c2dc85b10b6e37dc6fe8dfb09ca13f499a8543206e15c2146c21300f20a34161868108fa19d435086a3129613b47438dca851b084c6b6808d15b200a414681a500f2084c6b682bb01421e7c26881dd269633846f581610dfa1b6403f8003244e0c2c10f88d885770eb41098a6314ca02b424f82bb1bc9084e2448fc922ae0ecc23e809f014a37cc1618b9b1cae2d941ae8dfb03ae12f46988c65042637f2244c48910a60b0a244c58516ca0294054808303da1e7c6f98313091237ea2c2c28d0a7702ac642408d811a34c2281c03d0911134e369807e89a301e46fd8201095f3a24300449d86ba37ca146d011051a37ca244c3591bd511e63c88b9a88ef451c29a9180851b0d741ad828c88e747fc5cd43f58c664ada1f9c37f1ce10f769fb8df6877711f496c432d8b020b6a18bc395073e26d20c1c18f0312060c6fb8ad919c2340c26b920122fa31ba187c2131a610bf644988950a2a222a16dc8ed0b062352046c203040a081c04642d781ce2ec2169c86d11a1066e2bb819b1bf50b0e2bb827d1bf50a366fd934b1bd50a1e23a938684fb09f4452855f11d509f62ac855d1295066e0cd910f13e9098e9ac88e483a347642788d3123e6081c6fe419b8abe15644b5419382920ecc7c44175800232020b7c42902b340341ee415381f62cf209fc5750a8e42ea099c0c1237904c618d8f70825700240b28aa681770e54187409182ce3b6a046cdfd1a322e6a03ec631053a192a022c045093a3efc03e8045093a1dac393808d209a024405d812b053a0b9415082fb043e23f403d813e8257023414e8045093a1dac39380bb05ee0bec16d821f127901f6046812b008a12743af8f0d017634d4824866b0cda01f4317809104721dac39387630eba1c4420f904d0b0e04c43fb87f5053a4cdc2ff870d05f504c617282a100f60a7409f412b81220a84022849d0ed61c9c3b1875d0ebe1c44046841f017601f41728631053a4cdc32582f705f617bc28882d704321d140c989030ff22e7a03ec0910542011424e87630eba023420f807d07ea058c1128631053a192c28881988197465c7354091808a12743af8e831c8e01f416b82d3008a12743b587270ec61d74046841f017604cc14e8ff3235a23d432485ef22a2500c485407d895e011203dc60b062d011603d86b7008901ee02286a9011a02ec14e82ef0b32011404880bb0d520bbc03d808d053a18bc48482d320b61d6c4948933085201f447d821b045235ca03ec47f0cea24243ad89330d020a7435482ef101a20244058807034a0b9c2b6851d110a377c2f786090586068426685231bba01f43dc875d21ca108448b8321232101f6781827d1a6901ee046829d008a02ec048893708f20b6c77b8dc10bee0a844844045811a0a74048807d02620114065812b00f64724167813f266620e209fc2a10446058c17f815303322a9c28180191c8a07e410081a1099a05bc27482b91b7631b46df8359014e36f2098c04500fa032c048812b00f60a847b0848905ae0234230896304521e94318829d01ce391c1dd841b15a216144a8832d0dd901ee08882d705a6024404688331062251c72382231d061c74a0189a10ada18ec30b807a825702440468fbd07ea0a8411181630c620a740738e4712be0642065c091008a0b4c4d382d712e201f411182ff02e60234318829d01ce1b04723407d808a0b5c16982db059e02ec048808d1012203449c8937121223ec7b091c91252106c2398631053a118449982a10446058c55382ff033205e4288821f1c8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b602288ee8cd701144694669808a23aa333c045112d198e17782cc8c97309478446458c2e4e4c31d463f88f650da31dc045111d185e022888a85370a6c4444615853622ea17ec559008a22242fb92b50f561ebc447875d08f6191c7e482fc8c171564022821f05ea3e6c38e85fd0e7e236c990861511a10bf6022905f05f9180607385ec8bff039c14c932c8bdb156c110928d1e8610ec7a745c3843e161216dc0451eda23fc45d88d505b615641ca82990b0f087c4b7458588ea27442228f428aeb0b3c47f454b8e7a3bbc99342878ab20a1a29dc7870b85141e0a285068a374d1c10d92bc8a3319943178c8d1ed1141e2178dd704e641e2281c8f10b122342270c045119223144638f7b117d137623885f508363e32268c02d067248a442e4317834a41d20f6c1ed062d12be02288c2861b00bc186449f808a1f7a24ec04511d112264db89c30722274a243c5fb11b111e602288e2862f37b456a83351bcd045e1d0831681e303c408b42c389ca0b0a1eac54907a911ce1be835687bb28cc52381bd14210f5633a8cc685873dd4161437fa15e3d6a1b9c4ed17890dbe2b78cdc867f072c5b2432f9efe42c2187c1a50345009e022802685874abc35942bb9a5a37bc5b0428d805a488426e4213a1da167c75b904b042508d602288e08427141c1c341ed83da37a419c8ad283db0cc41998ad683ab12cc31341d18ce244142a5419b891e064455390170e59060e28d8658823b0cac18a407f866a15d2038c54f005707548804027804e01fc01584f103ce03446fe807116ca04746f98cb3033607446f59081084a062c0be83491a060c8410881830a9234c209fd0811ed64032038c4f103ce03440ed8d31013605f46808b9a805701fc013802b00e237da015cad9023a37cc0158b6500fe009c09f8ce106720d6c0468deb09de0f72038c5cf09ca06148a08d031a6208446fe82231e6500ae08e807f004e07b404d8b9b005601c41a2803d09de0214068806b061d01c65cd8df3004e01c42e78f331bfa394c1b783a1119d00ae03f811d1be62b64038802b074208a4461411d8a7601fa046c02d0df2217203fc02700e235b408e808d16ca01fc6f9819b04260d141819081084a3bc41a48321046a060c0ae8549166908d616180268427023403f80271ada02c41098235279e2cd211ac07f1be635b401382131e6637f42d8811d011a2d940cd85351149084e08e808d16ca01fc6b6802709e205440ee81d11a6237ac1819081040e37f42e284fd23e62f6c722419b9d12084a03fcad9011a2d9408e802700fe0cac1da91d91b960aea03fcad91ada02345b28029004e04742788e891bd608d46fb93f709aa0cbc36b807f0b42066c6fe407f834a077403f80651a6108d66b6802700e2124c2e691d9077234c41038dfd06fe060423c418389e205442f6857882bb0e4c44f411d9ada2b640138a6314ca3384239832b02ba2d948e58235090e37ac37e830309de20fc8fe92091bee138411c833f1bfe19845fb8d9b04aa055c2f48db90ca64024313850107aa133411b811d1d1d057656c847306e60cac670815d1bee0d1401e8183034a404c65b4183805a060c42e415d86e635b4013807120460cac670802d0a6a13441468deb0606060c900815d09c208e46ff866117ee366c12a81570bd236e432985271c8a4bc20c1c6fd0d9e060a1b9c32b1ada3384016802709122d948e582351bd60cf46fb84d7107e0cbc37e86d706e512266b68ce1005a02745cd87090d961b4437b871b091237dc26b885d242a06942c28cb68913338441b85191bd606940b0447395b235b467084731be602345b291cb016212246fb8339107e121c37e4489a3962d94670802d00e21224243889d07422cc437e88c3012a05748a285331116231c82f88c489130e74038408d9ada009c891808c88e72b646b68ce1005a009c2398b65239612746fb8489107d1276013847323962d9456c8ce1005a13942e6848923fa05840ae84e11bd608e46ff934b0f3a398c724800d046e366a239cad919c20cdc04e8deb173601242398df727ee161c0d2922688e735b428c81e31029009e6fd802716ca127429d802716ca37ec24e8ad9004e2d946fd8d6d038a127c257832b05770aec2398b9a895f009c5b284af1bf5127e5b280291bf635b40e28ce11dca122637e86d91d362e6c15dc0a11909009e6fd82bb0152026c6f98b9b004e076c698820f02fa340a013cce1004e06940d98d3100d6140c04242bb9ada12240ed82ba89132b646b68dfb19c200b40df84dd0dfa1b3c244849f0656060a2f9d1d5236516862e390748aeb00bc26a870922d24852268c4e51be614d42ba90750a8e37f485d85b109a10a3691380490519161e67084d715b201246b6802d1bd64fdc38492270da232dc38d92150b0b14346fe451989ca17342ba90750a920c3e1878dfc89a30e4c4ae449f9be600ac0c1c7090519009e67083591bd62b6401684dd0dfa1bfc367871b093e13a42798df71bfe0ce42d98027030636e224fcad920de0cac02d804901362e6a243c0290db20dca239c0291d36324c38443dd99c22b640d281b101a234c46fe854923fe45047598b9b0b4a37dc26b84f9163a45a428c43738d9e01fc1aec00300b50cbe3bc86cd242a016c3848dfd00962e6c7a38d02846b2d940198ce12396058491386fd0006) (ReplayFast.packedGroup 6 0x30dc0d48b168f031e040dd81c918a91e0660781c318311df60e68d8e8eef10a43bb477b8bea17f445b4779837234722a9c59f0aa51dde06e81088ecf047c0cf8f808eaf3f7c8624755875249ca31cc63921a91d4e23f91248ea3011445d46a788de1a9c850474f86b249c23a5c4bf0a4a18e4a0647458b66359a399c525276d1c4e86b865e8e1f34fc6c282031a111c361c38389064a3ada37bc58111c11bb67ba90648dd70e4c46a46e7874223a2371caa5155a1a0c5554591a3324b82236cb0f08da1642357c0db0d5d1b861538fae8bc31304262859b1965046608d80ed028604642f0883c8db310748794227844e44e206fc0df054a18645ad8e8905111b5e076814323be10a408c86e723211b4e0768143284d0a0e0ab815105051b4604a897a8d9b32bc63446c98b4e36022c8c167099916362c8858d19a91b1e29892c48d8317bc23f8fdc8d6f2de45ae864317011ace5e38db88d5f05a414446a78bde031c1444477845211da0c1c525030519f61398ea2891309cc3c04117822e1222236c67f08d9181e13993528c033d84620428984e60a22141c27305050bae13982ea8bf319c4428459984e631822b0c27318c5152e0ad93e08a0f09cc38744e184e61a9a093c469024d043633f810c85fb102478242e582864a42171c67d0d1a1972139c2e504e509e610f88a484e7056c13982790b3109ce139827905fa161a139c279059e0b8c13482730cce120c988427385fa4f5413c866d059e09cc2b0943d1962138404391130cd509e6283815b05fa09e42ff450784f2141c167821b27b50c7602287e284f30bf4167846b0c02011413c82e3115623c420f906684f3180402282fd05c622ac152831d059e09e446f80df16b61b2418488c90abe10741ce93610a961d8213cc2fd0bf2180435582cf08d60a9418e84171e3a3f5c22282190c0e17bc13c46ab808a2262300c5f908d60c7416782e30c0201144438efb208217bc4538f0b2346228420e80df0d56227213cc5331fee09e48414601859e1802355cff720fd17e617e86ab008a0b8c45582cf04e64f542b088c911e2237c10d841d0bf11aae17e82cf04e632c442d8561008a199423584e1083a44bc1cb88d11ef6232a352cf491ef2348a343cb2f168e3dba30ac7a91aba1ec2300c21b1ac10e0e59d81cb19750c760ad831d0b320c7417e815b070617fe02288e68aeb01144484507808a17fa1c1c31d02b615d411a431d85fa0c742c38383063a0b3c28344838e3a120c7418f0d087610e43554507808a141a1c1c2fd063a0e0c2c3c04511e50e0e18e8669063a0b3c9ea866d0c5e0e0a28dc04511250c7628d85870cca3c0c3df87270f7a3cd4167804505c6229418e829d0e9d161e33282cf1005146e02282fd11da011417e82e3115608842ad85771ff6363c0558ca4863b127435e8e3f11b10bf628d831d05fa146c2c3804502b61f7c3f1877e8b0f3bcc022851b0bfe056c16782350c02224228dc2fd27a6161c02282cf05c6146c44b82690cd208848d582f90876248228dc045059e185432288a501ce086c7a184450a351916235821f05f21d9c22289d08c2b011416788931dea1c9479a90e08b0f3b1417ec04505fa161c17188a68c0f11ac303460b8736160c43245ff82b6182a2c3c15b0bfe011432085870c170b8c4514273a00609cc61445ff8c82161c20c87508b33011447242fd85fa19b42c3c2fd0436161c20f8045059e0a743578f170bde3f5c46e84651f3d161e17e831d808a056c47242fd85fa1dcc0a182fd863a01140ad82cf11c6225423580e70bda12742c388db01be10a417e8297210e464440d88c48b0f0b3c0ad88e308d6208218ec31d08334db43b5872728110f2e3728890863b0c74176829d0b310c76022815b11220a7417ec0e7265d09e613c819885b70004652429b8356351a0adc04510a610640ad867b059e0bac2f8829b085a18dc84790f10afa0bf418e857d05323e1429e876d05b611ec1c783cb0ab2161a1e5c8d9119e230c2fe937125be11ba18ec8b50ab2087c1118d8e85fb10b47c2876d05b611ec2ff831c853717c475c829b05fa0f2c93e88e90532182a1e5c14907950bf607388b7116a22e414e933c8537225c44a829b05fa224a2ffc511214510661728614863b237447588c711a6106418e93710e663b821e5c05911dd056e022815a85b70ecc29e415b82b6510c16783cb11e611d432288ed0ab2185416d88bb0bfe2262322c4cf02b50f2e16781490be21db43cf91570c2a191416988ff116a0f2c46c464591d6234c3da88c68c2b0b8c0a485f10aee09f4652450791d62f9c44b44dd94da29d41af8a1e87ff210c46c43cb88ea0f2a169c8ad108622fa0adc045059e056c42982d287970c2c20c85fd0e960f2a169c8ef05a623c20adc8530a0e0ffc0ad847509ba49f444c44dd8292455c02c868687ff141c16793fd028e1e7c31883ff1176237c30a8f9911910ffe9fe81470f3e0ffc32281470f3e0a7447f84dd0be223621ffc1471faa0ffc08c847d09521e7c08d867516c64bd48ba85470d39191645c88c711e6237414f8dd88a0f141c47882e505c61912169c5f10eda0b4c24e46458cda199445382cf0a35141e16f86a50a0e14f42f8927d0766191444946a58a0e0b940add27d0ccd001e0ad80068d130a7c3d94687808a222c44484210a31)) (q (ReplayFast.packedGroup 6 0x9b41214303908e207a13dc15502a20dac89f803483f307e4656803484db132c25d86291dbe189a091c4b3234d044638e87251d063cd4a19813681cb011445a401f803e008e02288b2803f11f4a21842f0292491c7b184a51f920eb402288bb116e22b445790d311690066008869f06e611f421684fe8023011400f8011003211fc41687c4803f011407287e7060e00640088123091a04443378fe5021e007c01187d523ae108410f829d0dd1044607280450fce087c02284770022006423f801f06063d8413d87d10bde1a22072c011003211fc00f8123091a0c0c18383c1060a4d0c8b28905063a15f420f846901ca01647f684290ebe0f7c78680f5082618b4136844502221ac43f9426d824600449a1831d003e107c23480e51fda1d7c7418bd9010e04d2072c30502460c1c8b283cd0afd006600c80450fdd00660228019060a048c1839165003e004407287f320822e1c18e4019808a12e401184c50ae21f9c3f785590031008e00887550245006600f80e5098212e429c91d71c5500461c8804506821fbc011804504da004418e8019083e32cc1c78ecb092d09b613681230b260d04072857d0046011418e8019099212e4310830300221fcc70c874f185909b618e8023083e0114136857d06f21f9c10f85f309610de6022837884db01141a087ef106a32cc0728341097213142b880230992188409184c1012a0ea405085392846016474085f51009008e18e80e50682048c18184c50972218443e80230ae221dc7fd85591c2e0c2c1d4884a80470c740728861082e0d0443e84c909721884091830700464d843af8f0d094209b44258499214220bc063860689430394091857d0b264e0c440402381ca0d0443e84c5097200d42bc855f05b2128441782731bf5007e07280450fd500661a0846708d6218a008c34101ca0044011801f00321fbc3f585f500c112860728341099212e43108e3286f31fbc1a0c04506f212841a080e50fe61fac3e291210fc50de61a08379176915fe02287c486f30de409144a19962048a1a0c341008a1f8c01180190022007c0308e3f0ed61c9c07287eb175e500c3f343418246128407283410a9617bc02280110046007c00c87e70fd6018439c87d4868311f41d240e58682048c1818391063a0394340857f008a1f9c42283a1043e35ec6c2830b07521f522bfc0e507220c743408341008a1f9c42283a121f21d943c4857f0c6e3d6c2be92a9044515fe1a085e10682028c5dd40e587220d0407284b9098a15c418e8bb3024601143f387f30fde0e847fd866507521f5420e912e81cb12e41a084c50ae249dc42b80e5008a15fc3f387ef043e15646c7457f84320d0402287e70fde1f142c284cf85b2088e111803487231db40914341899e0d0402287d5008a2ebc3f98045175e0f3418e841d10b20e4223bc0450fe510c63c68034879f072466441758f0605d21c8d1a30f890b8e21a8eb1240507f659181fd006909f63ed8c231a3a06dc6c742798002320461c8817189507fe0ff8bbd006909a620f8ecb26d908e61da937482bb120c17b40bba7f2307201ac045006a228c2f888a5006a228c4a580bb114e1fd42fa8739047102ee0ae889f006a228c4a5868102b609e41d983b7113a22942bb827d017622ac31b8dfb05aa226c9b980e10afa09a205dc94b017615fc1344279806a228c0ae889f1296052426788f70af622942c182698f1e1f7a0aec15d006a228c4a58681075a09a42bb827d1c4509a601a88a309420eb47b68fc702bb00d4451815d114e09a426788a484d300d4451839f0473052447b415d806a228c0ae927d110d05760a38f6d11ee0e4444f4035806a057417188ab006a08e4453827904d20f3c879841d1fd62272171c0350472229c33d82e3113e21e41e7c3a111490b8e33d827904d21f343e483970736227445284310a62423c78790970b1e162c29482971e4e1f7c5388f1684f30e84452827927ce057213cc7cd0f920e844528f590fbe1a040ae8e3f0ebe22ac13c87f9110d09e63ba83ed0afa021c991839d113908e611c88030ff21fda11cd041100622aa067c2a305c500d623b88ab006a226c06782691006229c31b876905321f7c87c875f0ed63a0c3938ef305f6221c3a092a4819f11dc455803511360b54964876b0e4e0bdc17c829f114e4f4c13c40358f9a1f2c3e387c904723bcc4438803114e0a9421a863724a61dfc35e8269114a1f7c964875f0ec21dac3b28e830a3e1c9c3c48fb3254a0454089821f25763bd444f9031113a1dc41e79255006a033c9be86da8ee317bc341877090073bcc3fbd14d110d1d0610f808b114a3d9c44f44778d5211dc3a088870ff24f5470e88a68e8311dc3a0924304d11d067b090ff0fbd11de44d86a90c660a643fb889d08ee221c3fc93e910b6229a23bc89b05321d0426c88a502e611da3fbc6330d5210743fb87f9110e311c26c820b22911fe60a18a988fef11ac96747f585be1f7e02288a08f2308643c8879c8fb7308c0d481c31a8d1f3e022866905aa22d23dfc55d04691ece6cc87b319e606dc65d47b3835e07246a347b1808a1f923d7c0450f9d1eae0aa911e8f4b077c88047a38d9235f46c385a91b111b2636485b30b5a3632364c6c91afd1e7670d85b10b6e38a23c8c5af0b7238820c8c22903211e2e51e922f14411e1e0da8d2a8f07) (ReplayFast.packedGroup 6 0x69466342ff85fe00d23c1c78300691fce0d293ce8fe30694a2a47ef834a3aca33ec1a50cf903460d280d080bb069402e47ed834a40323f5c1a521cd1fa666580348fcf06948ee47e5834a43b23f1c1a5271d1f7e0d292e28fb7069498347d5834a453a3e8c1a526011ac635880348f9b0694825463f834a3a122c2c1a5227914360d2850c8af3161401a45678ace00d22bbc1a51c7107c60f8803483e707cc01a41e783ce00d20b2c165006905b60b6803482e306940b841eb83d600d20f2c1e5006907d60fa803483df07bc01a42e785ce00d20efc1df006907a60f4803483c7078c01a41e183c200d20eec1dd006907660ec803483af075c01a41a1834200d20e9c1d30069058e0b180348acb159401a4225844a00d22b7c1a50aed15ae0d28578810b06940424201840200d20fdc1fb00690ffe2b7803482cf059c01a42eb8ad600d20fbc1f700690a060d282ea8103020401a4083810600d20cfc19f0069064e140803481b7011446c40cd819a08d4a2186690292011447680db01ca1e7c1ff40dba88619a40228149085a18fc15288d92126031c06d81931186485c4118748819b033411a8149046a127402c847d1cea01144768893118618bc7b687fb119d033611a8669093a0334243c04511d903360a48059090e146c0668ee6890f1e7c24347cb85a246da3e4c2350cd203943e7846b0c6e039c14c93c3220e10742f791c511851f1e3198045208e32c446742f594860bd40d481a714650bd652381af1461095612a823f05e91e063c08c81182206fc62547c58a9e1332008c0111fdd1d4e00887528f5700443d5446d802211b2376c0110dd9164600885908dc300443704119802204622c6c0110b19033e00880ce8587004416141d1802207421bfc01106fd19de008867681930044064426f802209ba0a6c011029914a600885288a0f004428347c38022219a1b7c01106dd1ebe0088cd48e2f004438b478f80223eba17ec01105f91e36008884c8f070044587477f80223c4a398c0110e61136e00884da8d73004435c414f8022053a3b8c011213d1d5600893448e9f0044815474180223eaa39cc0111f511ba6008880e8db7004496846b180224a8a346c0110d191a260088e94827b004409e452f802214ba322c01121b118860088fda8beb004479345f380223b5206cc01101b117b60088f748bc30044736458b802239ba2c2c0111c89133600884cc804b00440124383984e4c0c0d983828aff230c47088e911da233c233905882170fdc202810a8a73448c55f41a383fe4e940d145199d0a07fa264c04504c50136008840b080a013474a8e7b0049032e28c80cb084e15fa065c53909920bac0f88273019515fe29c84c905d607c473582730adb401c084455f8816042229cc4c905d607c45f8451989920bac0f8827317e239ac27693c889930bac0f881eb09920662260c4c114b513fe71b8b3c89934ba426444cb9976081c67a44c9802209cc71b84e505d607c40f081eb002e12f473684c9059a2cf48ca938d0c9e1944008845508b6037474a82dd81de0b72264c2731c6e0bac0f882ad04e62cf48ca938d0ca20f6440c84c594b628f411e8a54898328f412b8a7c897333246b182571b2512ce21a865c837b28f451081bd149d0d8e5c0836316dd12865218a4d0356287a0d8cb7919de06c46a24477a2e60aa480c433f867e338459481cd19e50cfe23b833f1bf511de0e481c716f90e461268c76860b0c141c88d95049a374a1c8c30504b208fc6d74341980e08fc6d84305980a2f941208bec85eb2f0c5e581b915e9095617a824904aa33340d98d1e85eb2bec0d98bd5047a2f4a16bca35146e118a136cb03164d090e0ad8f2a844f34ac6ea81b916b9055e0008c9480c306c466c401d8ada00d200bc243008a1ebc00b801d00c2417c3e1406182a601140978060803b055c121801708d6007416787af060a011414c87c30fd2039c9e193bf220e10743f885ef1e1e1f4a0abc15702aa217c00b87af008a4efc3f8406182aa055c03087f082a711ac20f851880c3217c3e14017802e0de2010cc45183a06c4588401d802e1ebc121804502aa055c3f682d5003a1fc442f867b0f8609b416b401d85aa05540a88390802f01141a087c3060a11dc3d7804504860554010800f003a055c00b811b044e3e0414c82e7006a086c17a87251e6a38fc0a9806088ef0d043d7804504861fa43e1804502aa055c23b885f0fe111de14f815502ae046c7c082cf25250d0602282430682054c8a687e88683090c3d78305008a1f6411384172785054e3d7815102ae1844794815306810f3689c80348723185423593871ac2155410c81f8860b1ebc121839106090f0623585ed04420fac7eb439185aa01140aa81570fca19143e1885f11fe1fc2182c30506f301143f6436b808a1f0a1a0c15102ae0c7660e8c69049632a2182c31d060a1ebc02282430fe21f0c0088483008a132c26381510532448417d87e904320a9c407431d860a01140aa81570fca1ebc3f8811b1f020b3c3ad4305860a090c022815502ae217c8a687c2860b0c14183c0450fd10c16022824302a20084007801d02ae005c3d787e50ed2038c0308d9b082e119c16790ee844f05540a882cf05a2089c01a4243893e090c3d7426d82aa055c08782ca848705243cf815b02a20084007815701c6))) (q (q (ReplayFast.packedGroup 6 0x98e131814c88331be458f413ba0120acc154813a87d310640f081f103d605341f480e90a8214a45eb8207040608146048bd1025a2e122a0c14d03d607c420c80e903c232ec1038203040a33d4655812d172114a60a681eb03e2106407481e1049234941038203040a36cc67f812d172d0fa61f482730a521a5c27682a71d1514a60a681f10832144e1548262888b33245ef82611b2510661f480ff01f603dc0f081eb083216645c68c45145e316c6b48203186110661f480fb05ce1064148c1f10521109e6648d930496355a20cd2e904c90fd61fa8c3f049634941088cfe882b33d41facdb3049638d21f4c14d05ce032a1ccc5e523290dee31b848f02b6120433d8423055a0dec9b9432f847a3732074c0e917bd01ce039918886070fe4205810485ef178416642f381f60c72149cd372426350a148c31d029905761818cd102ba36d2131ce0d19c609845fc422d997a30720e7cced1c4e0984600415d84c22fa208ac007111904460ad8007022208d448c8397124904460ad811502220e6448b411587460e6c489411182b6001c491400183d209cc000802b056212d43f580bb81760532003c111008a0b3c0a68299039e05749aa8115000e4f0c17b841d0e4a0b9c4648f3511e640c437592c8841f0cbc0bd41cf8222053414c80e7008a056c16783f511cd05de06b80248227344c655824b19fd04460038045029a056c089811111c6417c17388e48223001c17382cf26aa044c0a68299008a19b423582f727861c94088841d1e6a021c462849b0dce39945a0411384e619ec003814d0532039c022801702b60b3c763843b05ce044c472932d220e17bc2fe88d7084e098c3608ec08227053414c800701ce0b9c16782f70e4a3cd438e87111d8e10ec24d817704e6005c167814d27861054073829907d20a441158419008a056c089417781ce053414c82cf05ee1c7438893c307d20a4411584150e4a3cd4763843b09363c5c00382e7008a09cc00b815b11ba441c2f7873902270e843e44007829a0a6402282cf000e044c0bb863705021da49e18f17083a505c45f4177859e053414c800702ba044c073804504e6005c1408ec705ee3c5c21d872511be3cd42f1849b07420332089c14d0532001c16793550226045602282cf02ba23c2089c113059e001c9aa814d0532039c097804527860bdc20e871d1d064a9404388c51cca2fd2089c2cf000e4d5402288e902260b3c0039355029a0a6402293ad0e4a3cd4373849a82270b3c0a6829901ce4552087c0451189001e2948281008a056c47380071ffe19bc247814d0532039c022815b059e238c10d86310f961bc438e8721021e1c443ae829104560b343f28fe50c9a235a003c14d0532039c097804502b60b3c17782ab0fba1f8410d82f30f961bc4466871d0e3e1c8c2218445022a044c74187110e0a1e2495280890d6a238c318822d052605dc10782151a3a08a411a87bf0b7a15040e78513000d1ad6139868b802e197621a90910b2a165c2f987588a5318cc0a6829920150536139815b029a008a20cc5290e7105360a6812f083209cc02286d3116d053613986b50832011445b8017059e053445d848302ba0be414b82190d16039410d895705ce1d7c3d488b926c24b2475f8533207210541c785ef0cba22bc04887308d1709cc022814d11760b3c35a848305f2088417388b908d6199430a868b1e7616ac931414d808a09cc3a088b90d6a106445b8017059e1d441f58417083a22c4456814d0b8603923a8c273008a1d0445c846b083222dc16790ef27a603923a0c2730832011445b8017059e3ffc15487690e8222c4072841708ce43ba20cc75104e6011420c88b88ea309cc16787670ea2330417347679de60b3c14e86b5083e4462369c85b0d691b0615487388d6b09cc022888883a305543b781d1220a153c2f686b485c30114170457f8fce50aa086c10d0fe9146671f8efd0ebd04e63a7813889f71e8c3c885b50f39135626a833509f5121e5a88af9049a2e0214fcbdf1aae09346c94245a73615aa0a9c62f083e454a066c0cd008a1ec412288e9229a224c0a9811911b1054e02280cd048a23a48a6889302a6124c65886d30afd09162438153019a09140228f6111b2119c3e34245890e054c066804511d61af478588d882a703340728045090e0914474804502a623ac14f841f0c5e3e1c9198ecd0c920bdc46c86750d8109160728045090e09149df88ea848b121c0668519008a1d9c78b82f711b2120c79491f1112601043d880d702861e34076801104891d9e24380cd059e19d402284690f8e1d9c46c47c7808a105c71f91a30ebe224c78687c68ecf11fc4b04519853203920d2c1a50a3100d63b38034825704ac01a47538ea600d23d5c7ab006905660d281588123024401a446d88da00d21dec3bd006916462c880348427069410943d5834a0f5240cc1a51e6504fe0d2813e902f06949d8416f834a05ba300c1a50c0116860d285a08193032401a43ab875600d228ec51d006901ee03d80348c0f181c01a426f84de00d2283c5070069118623080348f871f0c01a4815a2a200d21b7c36f00691c060d28700901f266401a480d9f7200d2405cbe1006920260d28ea8900f069481e4805834a365a00dc1a50035200e0d291d08027069400947fb834a3a723fcc1a5197d1fde0d28f4a8feb) (ReplayFast.packedGroup 6 0xa4646588bf0d0a429a0d1d34b210242ac18884b5034509be338877e84031aec10042638bc20d542664239889a3412108c0451179083e521820f035206dc524420f948e06b452e4207808a231a0f8c057004907ae7f883e31dcd078620790870eee05da0d0c6890595052e5a8823f15f10436140867d04e61fdc0a586910d3204346c782730fee19f40a586910d3204345a581b91a3a09cc3fb814b0cfa1a4434c810d149e29343f28462821b068415881a1055638240f0810d038a284a0f0c1c5142906860cd81c50535066e59d81ad16f9060e5888ca5038a316a0a5c2b504e60ab45a7412789fa1f1205ec0bd0ff1045615a810c820f1fcc05840c98d3a02f623f8804809b3a0c3af86ef0e864b941f3900e802b013400a80eb211502ee1128198809b0a9c13991f5002a09cc00b804d044a03249e98435222a08941398017076209bc05d8087008a001c1038115024e1aaa026c04d002a00dc05e81e509ea059421a9115020e052c3ff93ff0199052e21a8273002e0b9c34492030e260f6417e40bd802a052c0a6404d802a0534329804d031602f40a5404d802a013405ec2730d7e194c8038f1a809b194c00a810304e6005c292852d0bc2194c3288015029a01341ec80bd02971b3463c40bd82ca038c05e908a809b44541398017211603ac137812b00990446247854d211d030e06185b10b6e38c2061ce230b56389200ac223054e04ac00a814d04e604440a580c303b20ac43748e6b154e1814749414b822209cc173815b054e060c1118015086a005c24784230cf618dc84782ad0cbe16743468c9d0c0a066c0f7837b22c202c2088c27305ce056c15381830446005421a8017096a19fc0d093dd018619dc31b85950cbe505c0cd811103020ee438740c3844600dc06682ef1c1234cc6b985b71c0a02841028ba0802b088c21a82a704e614cc9e983b10332076427a80bb002a103c07580f501de1bcc8fa8017044614cc0cc81650d120bbc0bd82cd0e96113480f40bb886a0a9c13980170bc61484107401584e60a9c11185330332059484191b90d7e07641d893d3086a005c00a8e6901c608e4302832f0a1611b4395862d008a001c10388990f4e045200ac273054e088c2998199210613d41d88435002a035c3a5817a806f09cc1f4801d006e02ec8cb814b23ea030c841414b806e1afc05dc14b017600dc0f081f103d6098c1398e37097e066407d819502f6013c5c64207829a056c47293bf11cd07d621a865682970aa401b40bb806e0aa405d818703d607846618d72817707c41f4803704e6005c05d878303d607d40f085cd029a17a425c82a919861e5405840bb8a460fa201bc14b017607d40f883e90aca0bac01b820704220a440f084ca852309cc00b814d0b8a171c28487170b462ca48a5835b19ce4b348ce8e62842300dc05d83e903e207d433082110b8e2ca4673835b19d90846103803703c207c42654207806e07c40f58cc882c317b49b9414b806e07840f881eb195632ec1018cc8806f052c05d80fb006e0a420a5c1f1006e2cf40a6403784e60fa405d8661040e135c0a5801d03c207d40f5816104221bd414991950bbe00dc68e8d7b1b2214fc1809102806f09cc1f4801d03d619841498625078e171c18680371af50c366bd83311b0905860b080bb0cc2081c0f081f51a722dbc0328add011b0114046416184e60fa410384d7029600740f0830102c21bfc38d830d09f2145c90a8641066a46542ef86c50a7e2b02186c1610dfa1cbc13983e9040e00741fa86410c4a0f1c01b830d07310fd60b086ff0e360fa410385a5095a0cd41ccc33115d2171c570429387d209cc1cc90a484970cd41988ace842305848fe8b42840f08441498207029a0fd41258e2e87eb08441498daa840f084414980bb07d207840fa81eb029a19841fa8411047a354c69083fd0b8e081c6d444119abe37145ac8d2706b637242e38aa887fb368c5a6835b1b3d0e6600e80170f860e621fac599042202ec1f4801d03c209cc00b83f507fa015402981790f061794209865507a618921fec1e104220fd42cc85fd07fa10448c645fd84220fa400e827302f642946db43f58922123c197c45308aa198a149c1f1029a0a4c0c38b3c85270fa42e680bb03ea053433081870d6a0cbc6d3421181760fa40f081f5029a08441c782930b8a0fd433085fd0d6b1ad411e8b5106b6368235acdc706b62d722fec3e9017607d407d939487eb0fd40a64293852607ac6c54293842202ec0fa814d052633f4595824b1a1619841ad8d068527084405d83e905d607840a685fd06b6080c690824b052517f60fa8b78842317f41f485cd1a120fa42e285cd03c238941088d3e8bfb0fa40f585550bfa4a7c6be45fd9a1a0fa40f08203041634ec2e38d40817709cc1f480170bfa02ea2dece6b029902ee05d85bd07d20074139862504e60b2600b8118858703b42148104817707c405d827303d607c42de859907d20b0c2e686b5003a189416491950bca05347358429282203e40ca86c180aa463235ac3e904e6005c2fec7c321490b26989814c858707c40fa81eb059216f42cc83e90aca00740f081f103ea07ac13982a70c4a10a41398017029a4e5405880f905860bbc07493131ad2330a161c48f1ad206542e282c28b7b07c40ae814c8a83053434b815c8a5333bc60182611c5d)) (q (ReplayFast.packedGroup 6 0x48a490043e582a205540fc43dda67e118a1ddcced038e2dda1ccc2d90cd90d663c386b6849b36c41268c0685bf34945eb824d1a950b2e65a81b9164109fe035808484d706d4622412785464372070c39907ba07040e38a30801f0b7c3b6842d27a6510c878826b01c2003c31b815b1f0a113c9b9886f024618a4152865f0c72049c0fc8b090b1509ae21693d304d643c476f80ab206d09ae0ad83bb01c24f4c31b842d02b609ac808901b0946027c052844b089a113c847827f208a21bc09186290546197c09381ff16120b2a13fc26b2036029431b9011085a30bc147426ba7a618dc216815b015202ac1d68e73089a423c437812304d6197c093818b03fd09ae1d680ab1ce61134847879f01c24f4c4378123054a18a2070d289161a003c0ad826b031a1494296867701c2153c2a181f881c3003c586852d09b64a240c6826b0a964f4c216815b0d1a3d1415c80e084d74a240c78b0c801f4f4c216815b02a2055400b800f1da243c40ff81f9014a455a007c01702aa05449e9842d02b63b4400780e1a1e207e2007c0171da2056c21693d306f21ec40aa8151001e12ec31b80450fa643c418a80e103fe1f642ac839f061602a4707421d8a9e175202bc21d007606246418c7504d6015a10ec21d03e20efc36f84dc84eb1c2c50b83591439087610e81891905087620181e70fb609ac0be818b0b0a1b0c22d8459080211241658d170a1e17243508572842b011430b88c90eea230202bc03b02a2116c22c83c5080210142b082cb02fa01ac012809b00ad083e13987ed03c907c664d83ed02c60fb41f4826b04fe09d420083f703e213841a341f187ee07c4200834683e30fb413981f1043a290c20083f706860ff41f241f187d200fc1f6827302a210041fb821507d6083c03583f5013a07c40c0834687d710041fb83ea842b10041fb83eb07da09cc0a88215148e104463581811481104620083f7068d085620083f7068e054420083f718d614d40c0834323b2027452181a9149628fc10a8a2286b30d6450c43fd8b9a47621fac40107ee0d0a1f6cc7307d10fae0c5834687d310041fb8347031a320a1f2ca7514c6070c526421d843a28440d48a0e843b06d40d58a46805f0874017439987320f721f1c04511e10ec651d8a3d08c50e6650781bb14190bee28683888513006c11b424f8512093c00f427985f609e2125c3390496370a1bdcc3d18fa06bc60a41f1880a10041e281f086eb2dcc0da8d3c86b72dec6fc81c719e10d5652e8a1d038e28e21a7c56f0a8e437c27682468677056c23e925e865b1524278856a85f705d417d81c1037606a4606912d15fd0bee61981b5035e2c048968c0e84df09bc65b42c98e02002c5f742ad9ada1df45a542878ba61734100426f84fa44b46a741e18d4209bc34f41d1990a32940e48c1c826b01ac18740e586ae46240fc404d8c2a3162011c34f0726022c026813722ee0fc49bf401f808a0744444801f116e01648a68022803f011400f80e50262074431b84e3115e22240458135282e22b209ac01f01ca04c433d804503a222242f888b3072e10741ba401f808a04d40f0801f117107860228135116607444448287008a087c340813511661694098814d085a43c42ac8dfb099e363a09ac04503a222240f08045026204d40e8830d0eca1e242be83a10ebe3a0c4448017029a087c2df84b10aaa22e434f86030c1e4aec32288ae826b01140e881310cf6222409a88b3211e0a1e93e88b6826b01140e88889026a07868a688b6826b4ffc098c04503a2222445d813501ca04c40f087571159078609a80e502620784138c75f061907860e8813501ca011445d888907da4f1c931808707ca22ba098c04503a22224459801f117204c445b81490dc904c602288bb0c660784459813501ca14dc1d99031115e04c4a1641e1808a04d407288bb0b02011445688bb003e22e433288b3026a039435687b70f763bbc3a18789029215641cf828726e216fc45782f1075a0a9c6384135808a04d42f888b2826b011445d81d1111204d404588af03c222e482088b704e21d7c9b0841d1fd622b2138c0451176074482a888883c3011445d81d1111204d404588af075e021c241801704e21d7c3b0876324c6255c28f87370afa0bec7d0872907120a5c456831b064e0d4c1a8878f073a22dc19d81e1116109c600b814d1c7e22c413893b3116d04d60e880451112005c0a683ed0ebe38fc15688b1117209c445b91bb087610e49a08134855b4d8457e83eb2075074619680e5002e053402282c9055a22ec282877305da50ac61a857f14b2393c40a81d10bd202842c786b8855b011415688b70c620d6c4598cb10f4e22ba156c2c9008a0d6c459832d01ca005c21a82ad19620d5445d42c990b6011445b88b906b622cc16488b10ef609a21adc32d0be20392196c045065a22cc00f8f6d117222bc40e861c865b01141968ef311750cb602291090f7a3cd41968355915222ba197d0911f8a18e42ca85f2865b03b402281431eda1b444598d2911590c36234940e86030e5c90691fa822319e4088412b844604aa048c225012100be01784d485fb08a41d840cb81960532011c1490045049e0aa8126806b0b9c01a42d385421aba166cb1503f50a0e1418016855b19bc76088110e72423c31b8fc2853701141694293865a03320fbcd4f03ed) (ReplayFast.packedGroup 6 0x5320dcc20f005607940dc835f1a7107660a68ab7152e098457541d38056352c71981ad1b2503ce0158fbb01e63f8a0d3cc45183a069c62d41ab80561a1c01b81fa81e700ac7dd8cb921090376015819b1b1e1de45a540d785be121c0d5829e805f10540a6402b80560b9c01740518baa0434066402f83b209cc0158015005e18946db80f31a2a035c15a82b10f820efc0cf803703be074c00b80fb1cd20374056805114ee28841af8a6e83b30aac01582b103b236740a640d7805600540ec81d301ae0662079c02b005e09cc155906517fe00542f782b7056a07640e9819501e609a20acc5b718b504361208e2d1c5616ac6c540c98062106203bc14d14fa0ec41308a26805700ac33e802e805700bc15b82b504e61f9401587f109ea002c18784c3002a188c313869916c60562015c7e5056e0ad4064827305021a6400a8b6300ee01ac01591752306021203bc281002a1a643f282b7056a0ac4139878b1fca45d41878f73029a4c4c11e8076819300bc33e802f021a1a9401780c904e600548ba87a481930efc140869904fe460c1fc83f4805f03240ec827305920924158814d005e08fc06481d907220a02017c24f019207641248189005e316a127c0c903b62c44124c27301920764124857704aa0a02124c0c903b209cc164824900f21fb4158814d005e0a7c126c0ab051d092606482b1029a076c24340c985620534064815c8487153c3764241a7de363c2d385b51b2108f60a68a5314760924512421d9aca42f46b541e98976131c2b883e483970cec0e585490be207a4307824683d319d412141cba06e3b7c055815b04dd06de10e81fc830317ec22c863b229a235a0bbc19b0559047e0e08b78822b35ec0e08b6e82230fdc127410b85760dd40e681b7166d032e0c5945881930bcc59e40bf8406344205cc037029a0b7c24380bf018606741af870317f602e46d040c3849a053205fc0371c660d7c70c4015886a0a9c05f80151d9e042200ac0c3017e0a9c0a68273210603b4075801523ea043473540c3817e0a9c21a909321060b8c641840b01da062c00a8281014a1a6434b8691022a05da05fc0c9017e030c14082228193030c153814d04e64f8c32c8635031613fa05fc6990d2e032406186110d2207a413980bf01c600fc22a845b023e088a064c0c30d320a9c308869103d209cc7bf860f0d2e0fb400b85f3029a056c33090210196062c299864f02160ca41dc81170302032416b8ec102220aa4528823d14ad042e246835108c6042c05582748303408406183ed02b60ca41dc811701921ff40e98552819310d4139845708a2154420980c901da0052065d02101861a641538611086a1a440f4860f0d2e0fb413980170be6056c32f84030812118c2a8835104520ee408b82e70193205c0e540c3854e10d425680c30c9e066408684b88187032c256863504e638dc1f682a7002e053432c85370a5a1a343108b890186113c05f869d237a00dc361854904d9030e13982a70cb214dc00b84ad0c6a0fb4065852d0c421a3431b909d087a38dc20684090806056c42d80c9018602841dc93f10a9e198a061c0cd01860e8402282ce81931a6c74740c3829a354413980c30a9e0b9c40b80c904d9032e256863504e638dc31b80c707da0a9c21a8017029a10f4262909d0cb20a0406680cb0a5a1eac59e803f03023e8c12084cb0142030c2cf82ef01260bda265c2a70cb214b431a83ed0f5609cc00b840d1bc60af417b4241829a3ec46ab82411b25131615384ad086a193c0cc8585097112b615384350cb612b414084b99f460052256c273282e10d4153865b07b647c47bf82e7021a2a9a21dc6090c361332211c1c115110f660e181cd15010f4e1e985b70e890f4e6f685b51ac90c165048a29038228b212bc1c1145508fe12b8305177e08fc6334305848209645db42f78d120bda000c14d04e61fdc0c4800106090b3601f82cc872309cc1c842cf829a056c167875b11cd0e462bb825485bb001c30b425798ba0e445dc4255861e18047b94191a1fa10ec427417796360534139856d04aa2c62099c0a505b5047e08a838280ef047c71d846300ee0e0a06bc4ad029a09cc06b8b3d018205dc09980e3008200dc0a68b3d05524a7467182571c1905de0a680d7167a0ac426084ad006e09cc71b85eb096e0efc0608017044607ec358842901de3a5c209931700aa064206bc4ad04e6139c9ee85e70c4a2ffc74583d907a6035c25c40dd81ba05da06bc14d098a12b401b8273002e089421180dd01ae0b7401244b984e6139c745862517fe432c0a684c51cf212c61118aa6895b05345f884e7006e09cc2de8e8b0d321fa2211ce3b084607ea241c6c1082511b61d0857484d3056c0228007112a15d4134866688b3011446d41e984e620140f44449852e204c12c824117c510e6022821f11d5066e7a4802f03362df40e18b6505562da2017c219038a07040d58dfb1a8e05340868e33005e00fc158824c805f07140e08dfb04e61fb470b8219021a38cc0a681ab1a8e05c427582b11c5636c41208dd502fe2b9c0178d10885b0b4400f42cb88c60ec41308a24839733a421681cb059510b65908b7303662cda0eacd150bca0752211c0751cfd10460618d8f1b2216a46c243f797e205321fac675022b0aac158811487db10d4153873287d7000c91343e9805a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc428388e48233127c08c42e78c5e19242f7912b0c9a239446b847f0a390b8e473862f04364d342ba92c30e3a3c3469a90470afa1bdc21f88cc85bf238c317849f07ce106c21088d71182050c07686d70da208d47b888cc84872f34176824302ed08761dc80a1071906fe0ba813d827a06ce0d981bf027506ce0d992fc827b04f40d98d8e8003000410e41ed800207b216ec00106090b6e00083d2836f00040db41e9800207a2167c0010e69038600080e08217000408542cd80020f72165c00106b50a1e000828681cb000407241a38002068a164c00116090b1e000834e8473000411c41a1800206820f0c00103c10aee00087e2856f00041e641a58002069200cc001003109ee000827a856b00043a942b380021b8a158c00128690abe0008590855b00042c642ab80021aca09fc001027d04860008120855300046a7429f80022f6a147c0010f5d0a260008b388503000496c41fd800207f20a7c001029d09fe0008d9a84fb00049f242018002080213cc00125ad09d6000919884e7000436d426f80020b1a136c001239909a60008cda84ab00048c941f7800207da127c0011e0d09360008f8a84930004350424780022d7a120c00115a508fe0008c7a847b00043514227800237c2107c0011be907fe00081fe840b000460841f9800207e20f7c0011bb507960008bf683bf00046f641d9800235920e9c0011be507460008df6839f00046ff41c58382071407941bf837e03ca0e4c001190906e61ec8ac88367070c1e741b19a7e06d45bb41af8c86352a0d6c00118f906ae000837a804f0004013419d800247020bbc001285505d6000902e82e32dbc0da8d3882df35140da8b7882b7052c0a6c14d06662b040d48acc829b35ec0d48d38829736140d48d3e827b00046b6413b8002338209ac5ed1e81045e83191a482270004284809d07e607fa082c045118103fe3f290ba81ef0cac1ed40f3800237ea074c4a3014e129a071c0012395035e000858501ae472a06ec00107860bd40aa85490999035e00085852045030e00e803b242205442b481f10a6a451c1da91d310920174190862080ff00042e385cd1bd635b45cd8df71bfa01fc56c40bf800233b46f981af1a7d02f60008cb6817300043d9850d067d01de000927e80e7000463f4065800200ec0b884b5026a09e201cc00102e900de000827c805f000434f402b80020d540e481cd141900a600081d0802b00043c0401185b20f02003c177000300ac1398001000e00a4063801103de00540a180ed020a400c21486df28820b9c1548625017100460088001044600a406380070286040c0a680e902761112008c015000e000410c81ab010209cc00b80830e9e00a40638143020a04f421480108053005402280390052001c000814d0532046c173803704e6005c08c9441196250f431282a9055e00bc2be8293044a17546b1818d084d00be000806503ca08942cf802e80cb001c248815b149a45846c84029800e0114000814d053201dc248803700ca01cc0148a751baa03dc07f943d1ad202fa039c007029a0a642488a0715a203dc07f943d1ad2080c55c4065800e00040a6829900ee046c1738491005609cc00b815b148634ac07b80ff02325104a1e8d69055e33e410591611a9100a610c8007000205341738491006e09cc00b82050052019407b80ff02325104a1e80730c4a0aa41e28d6904062cb40f7811280cb053414c8b99017a2d72014c0650052134c0ce40bd800207bc98a407780ee001a008c007028600041398017029a0b9ca1e847705521894008816502b901de0a18bc080e700ac13991bd059a038a01ccef3000f005400082e7008a00e40a680070cce17dc13440618446066201cc0071129000601c800100e6018414c814c80e700040158073007203ec000802b04e61f6c01040738706062406e4061805609cc1138b5d1a561f6c0304039818600e406180bd05660004140802b00e6035c05785d100ee151c12384f1004101de06180bd0502000415980730d2e1a6c33a807700ae1c5206bc281000202f415980c300e61a5c34d867504e6035c03b87df00ae48f423140d78502000405e82b3018601cc2a380d709e208a412340d781860004015802080e700ac250922d016e02b4349837d00e5030e05e82a9005609cc5a782290502030c34b80bd01ae0764055814d039e00ac00086750d360acc03b85470fde06c419c809f055209cc12387d509de392c1a282dc81af0a0434d82b30cea13c402b82290312091c2a38e8f16c6157a061c001005609cc1c180dd0fda093205ec001050200ac0a680bd01860e0c06e8189044e052c0dc834081870534139815b0d2e150406b87df09e208a40c4818b013e02ac06882470f26151c1c4811703bd02f60008281029a00e434b854101ae062411f403980560b6a000c273041e00e405e87f701e605bc06180a50001030e0a6829f03a606b4061416f84e602f43f584b7051103ce01c8273017a1fdc3f584b7003600ac0a6823705bd02f6107802b01e500e61078013050219d40158273002e158401c80bd100a1a242238451148a29dc0b781b30761083e140814d04e644b434b820f0912130407d8a2e841f0a0434b8273225a0534289854080ef053403b8463059629ea099c74f204903ce09980f283f702ac16d41df8892373206bc02b01ae) (ReplayFast.packedGroup 6 0x8fe0d6823f066201ca0f6c34503da004212cc3b50021092e2bd9080837b0cd400840e183ee06f407083d48487080497c81f6846b0c7c0084233854e0182117d3d3043b453403042158856004209bc39f03d5049e1258dc88227011444640cd826e0334a20851a819b049c11a8113019a04dc7ff914d093904de093823508d20334089866f0f620bb428d8023229a098c03081372122036c2cb85951c7e105c1478761042a155439e903100220e747ae412790a6044e093851b02260332093c21d0cd2049c24e86e50292453411a4127819a003c31b82a5086a1af411a93e301b617bc24c8127002108763e78026819f18dc2ca85970bea033a10ac443086e38f2106c04511a906de1358b10835f03bc242416f8d6e0aac0da8359035e05ba032c01500ca060a0d1c431002e007429986e1044a06da0a2c2a500c104de23f8611049104ae20b902c82530d1400841178896117411e4105993e32641988c9080c3018408b876d0429022690b846f04b25082030c045026e04a424e821f08f204ac79282f9052e0414336839908d60b5400f830d0ebe3a0c952808902c6088c0308acd19921444624828d09290416094849d08f2041422c8f61003e0a64792812b84c21c92082c49d1c7e1dac3938f2504a6007c24e8e3f0ed61c9c79282970ebe3a0c78e92a50886021c71f87650f121d8439e8467078e127408b821507420414954855d0afa0d84991830b0021041608b821502c604ac0829127002104a60228129026f225408b8cb1042904a623c8117042a123409b857d028a11641df81a3029e19b423583af0252004420e8fed0ebe1dac7418727254a021c106872905f20fec207832707320e74112918d19f5068e0a2845908f201144788469234610740948010828b11e4022841708ce05148d188f0828b11e471f876b0e4e1d8439e875f1d06119c09b8117042a051433692a5010e083473282f9002243241ce830b09320d344004145822e08541838f6704e610342259164826f011423c8117042a04dc47881451cca021c9528e830ebe38fc0948458828b011423c813711e205140228479026e23c422c8e3f0ebe3a0c95284590022045c10a8593010e0ebc864839d06160d4c0d18e10828b11e4008841d029e19b49b0875f1d064a940438117042a0ebc008814f0cda10a41df8593091a0e2c207840d073a089c1cc82d509060ef400f41378eea498c22c875f025234a40084129822e085421491b48117022c1cd858306ee04dc094917707e2110c9bf4117822e11e40118144822f14f408b83b70939045e29e8145076600440738116828b01140a2889506da140c2be8bcc828b011444a821d048611e41b6822f093a0514119422f876a08ba0a2c5a50289090e0228895043a090c23c839305da3812121c21d08f208ce45483e2845f11e40088ef3072e10741f1830123c608ba10ec045112a50641db849d008a22541d980111de61ed44784215808a2342103c2070423438c8cf420798b632640548b1083d742ec00841938eaa07820bbc6750479045e08b862a82db058c0cc414f8cde4a1c00b814e828b334c0bb412382da0802089c2ed04ea393c52c8243012a048a087cf4702250416234841d073a125c3b587270ec2147c022849d1e4a0a5c7b086a711b5004608282ad002212ba082c011008a0b9a008c145008a2324779861703d6043c21a800f020a081c463846b0c6e123c3e985a50022039c10a801f054a037c45f84171c7e4dec3b082110a3e088c406816303260ba417f8aa7262a08cc0298483064e191422b821d070d08560a2804511923bcc30b80e7040e231c12f85c2840f07ac0878045028a2324103940b0c2d081e022814511921da445f800f020a38fc3b587270ebe3a0c3e992bb1e4a084414b8435065d07ae0f5861724fa453408241eb828a011477988c8828b051417184df028a07ac087821512d2081a10ac1eb021e0b8c5514207808a22fc35482ad042a160446141458506081c02288c3028a0a6c08282d1003e0bcc28c88be85e70b8c1a542d18536041412f82d085370a6c171879e85370a0c02288c3040e22fc23882f310160a6a179c55b05b2192a0a2c20705c6043c0f586e502890a0e2f882ac80330a0c00c42e38292011408282ad1186050c171861685cf17c446142d1808a231c3328493055a0f2446141cb8c26072a151c16300c102ee29982a302c602ea156c045055a231c0f5810f05a2007c9e993bf11910b460f5810f27a601140f5810f05a2037c45f42d1820a0ab402288c71e162322156c1eb008a04143e9810f0bc611a445f8fd3082e01143e9801f27a62324454821105a20ebc112801d055a17620f5c105229a07ac779861683d707ac6588105229a185a0f5c105042222a402288c8828b01141738617117e3ae40768145085e01140f588c885cf11ec7c1861685c73f7c13842dfa2121ef4130cf350619079613081e484bb097409d426184c2073a12fc2d5040d097612e825b181504ee67b813b04be2f3a168c2d120cd0b4e077872c804302ac0104263808a233a098d253054a12cc292843505d240c406f82d3242208c494280cf0ee24fc42008327004a1a24240826282330464354829d196208d437b859f043e364417182228233190416f86a9053a18bc65888cd208e1ee43ae849f05c60b9c098811911ae)) (q (ReplayFast.packedGroup 6 0x1c3e887fb0c4200ac013801b01be0d14300923e805700ec90888088043006c01b819d015202fa00dc01b000e19d4891823c803701748ec80070cea017401387e50e0201d45b1800b0a9200dc00d80ab24221fd420290d11201006e38080750cea1f9400382d705ce071c50d83d48027001c24680130cea006c01380210a9e1fd402b802b26120922010c0210146004c33a87e5091a001c1c6840107aa08f2010c013003619d401b80070042027c8ff80ff004e1ff4744818b00b2073464a40218fca123438683870712165420087f480371f9404d80a905f5004e01080a90026026c24680070036200c0578057007600944358809249619cc33783250b3502be01080a9014a00dc0d54021806e02bc0c58020815f067405783a9002202ac74482fe815f00dc0d88026810f009c0438059036a2af2043c1df16e206d469d4037806e0044114807f873e033202ec00702ed00de0038fc9045203340038283006e027c82282c7022d00de1148037019a0a0c822845f08ba115c18f848d071e40c4057806100ba0bcc0a08342806f08a40668283012a0bcc8188060800f112c23e8007071e01fc11480cd050600dc8228f3f063e027c179944900c101fe061847f00fe42040038087002209cc01380cb066606e41ec84228197032c0e281cd1af1021e03f80c308fe4204003838f08fa112c8a387ad019a018414190bb208a3cfc3e6808705e5030e03f800708fa112c06184f101a20aa41c7810681a30e3c11480d1019a04dc14140c380fe13c423f9081000e11f4225803b03b6201c06d80c3002208a40a6802681b70e3c066831707120a0a03fc1bf000e0e3c23e844b00fe08a40668283006e42ec068881904da0d1203fc00708fa112c1c78229019a0a0c01b90bb208a4b2c04d81a4806f0e7c008400781b6001c0558037004e073403f8ca4800f00dc03f8079000d01fe03f80db006e01e423f908104da038c0ce85d1228101fe01b802701b601e403f80e30156471a03fc037004e070406d8079023201fc1fe818b055104660b88d7b0ba2476203fc037004e070406d807900fe0aa45668d8b23b20cd412c407f89e200dc34a80db00f217448a0807e81bf02ac0db407f831201fa06dc03700f2036c0e981c1077606c46c284f102fa47fc0688ba681b700dc01381cd1c45033e052815681972d0c5b681c3048d026619a8a8a80ff032c0b7806080b32dac5438b71068a06f201bc059032208a40df807f03b61a5401b407f845211fc0df802f210200ec0ed80c3100e004403f814b014e022e2e682fe80ff08a403f81d280b30644114827b00b2046434a800680b311f4232847f008a06440d1806105c6016424b875f0e7e022c5858229008a11fc1da83af0022026446f82910b12232a04cd0a10932031c2f78098811711940c880590116033c06380db025501660c8822908fa068c030804501be224402c821b168a02841d78d2f15e104660178b770b8e0dfa06fc47d0346018408c8ef311cd036e184914721420042067c14308fe011431d819108fe11f446b822904362d1401183af1195022e02280df08fe033c045847d08ca235c24d87610e7a04c406d81a30452018401782a90aaa1f9c1b3844111bd037e23f80cf0c76011406f8191819a04c6110820681bf11fc23e88d703460872067c08b01320864103409988fe038c840836281171a5410882190366072c0cd400f808a003a043c09903f9003e06f800f0cce021c3b98586810f021c04585f111c9022e04588a90cd5022e043800f0cce08a4172400f810e003c2c3808b11ca44840c88061019e0e74092cfeb0021033e0078587011623949f58190811717c4043400f81be022c472800f0249022e117808781be19a4043866b01164ea42c3408b8cd2021c335813111ca033c0458666819f216c06f80ce8263037c00780cf80c201647798666810f084c067808711c9033e06f8f6d001e04c2043c669043e084c06f83791de6199c02c8061045600444e383a322921d7c74192a5010e0a6421a801f211641c406782f7081e396a115c3a901be1e5a109c6690b0e084c16f88e48427037c7b683ad095219a42c385810872037c1778c4d04aa322410982228263199c092c05900c1037e06f81430ccd037e0a480df025e0bbc073858711ca43ac82a91210ebe018471f827111ba23ac17e817310760a5414c822b003e0934a1b40df81be052447240df81be10e49e9814300c2453433340df89260de40a18667229a018421a93d30c6e19a4045866b074240c400891490532007c06f88dd019e049409841e595da0824589413b827609740f241a384520c140d18301213a18443638011215214cc86182fe860b0c0484e8613045206fc3fb80068603427430980170ac61b82175c433002105862a4870105d6058217fc855155d0be662d8c990b72327a17bd425086a0a9488a802485eb325464b85ab18a1056664c815919490bce066805908d90bb620081f124e90ba654281cd15b50b9e50c81c705ad0b8e20f841b11ad0b4654a8ba5066a2eaa156cd75066a35f2155c0b10fe60aa2134c3b300210086010826885270114149429b868e0042141c3a1072a09d602288cc84e706fc0e5c1db006d03fe3e680fe8033072c00c4245889a1514310824484d70e940084263865a0772130d0112101097e10084ed0485) (ReplayFast.packedGroup 6 0x48a039c147094a112c04a8387081e0352034c1630542042407784b080b32b942d98ae2807301a40084029821a175406640158392005400382d9001d005600a82230052033404d803880530054014805705f1005664c807f005208a400a880f0a66035c0824029816a01640668c99005201cc407809b01ae32441998aae81af047404180b6805300542e7818b0051005600a8c5a816b01640398039816e316c0668039002a176c0f18c45040630c4043c12d016901ce02c80658452033202cc0591932407414185a500c20bcc0038223012a02d202cc00f00e6016465281590ab6155c1f7818b030a30745578c3100960fa202cc00f00e601942d291f32852151c02c407399320be464f85b3194a1694068822280b3016464c8283070a0fbc11a406583921394273813480b33264255839f042900e617c85dd0199005600a803925a6009a01cd1230fe602ca00ac015030600e4035863f026e04ac01dc09b0199005602c803b034e00542a480d101ae14ac039403b80b204fc0c18065010e00ec0b5811c827f0164003826309e2515c01d811d027e06a4013413f98760ccc54e4059800e06b402c81c3035232541318c3c810f021c0e18026810f323c1998aaa80e713bc039823f0662021a09bc2f51aaa315c2db8ca0826b32943418ca882630ebc066412b89f6175c0664127846a028c05f408b8116033205ec235017a43da021cd352706010a05dc0bb019902261c790f90ec21dac28f8727075e028c066821f0111047e12c8128823309640664115a7a60332085c0111efa02fa083c235070d040e23a906c81ff05540b040f3824e04a203ac155026901ce03a807280b301640d640e985d20902071c01d0bb901ee003807a81c3001c1b740df800e147206ec007056d036e003857881af001c2b5402f803a00ba068c0070add0076003801c819f001c1ff40cb86560c42061c32b062500461a48010817f0d0c00840bd874e0042057c33d0021028e1d48010813714d4008408b8a620042042c527002101be212801080db0c8c008406986420042033c2d9004d006e00d8ae080bb47a400840578a6e0042028c8a90d55010e02b800e806b001c230402b800e0ad2010c2db01e5004e8408e89084a010c27b91d302a2001c7b0801302be182401081890055008602190811d1213dc8e9801302be18247b0842502a2001c010802b8212399c0759005005500860218c9b21023a2427b91d30026008401a8453047900d60a8804309ee326c8408e8923a6004c0af8021006a017414081fd0c123ca4028854f26b6019a028c04309ee326c8408e8923a6004c010818d05020142033ce5908750176003818d02a20ad421280a71d4900d602190811d1213dc8e9801302be054400390b91ffa040c753802b806a0092010c15f0c120544003856703ce07cc34785790a5e0c84010830321723ff48568103015a00940bf806f0702143a010c15f0c1205440038579084a3d84190868f03ba008407c805d028600aa02ec48f0c7a104a015cf610d1e0bbc15840218212399c80281a08027010c27b91d30cc2019a003c013000e017401584e5004209ec04285630b9a14d4291806d002213340f0801f053e17a406b90c7004e01a40c682890382022c11d825115ed022e5ab8b5506662a0a042c02100260aa403491d900b9019e33a82488043017403383370022008405380132246056c013406d8ac6148c0c94069802605d402e40678056149c009805d00561394034806d2422019a034c1f101b9019e009806700d101b602e802b09ca004c3108151037d01a6003880880570174010802b014e01a419b9241007a13bc4248a6b080e0c844018425000e09144044069804200ac0138013014e00dc0d4834500220174034806d010a0ccc8918d3a810b448c69b406d804e06a429c4069804e06a40538345002201a4198833922462aea034c0a722462af201bc345002200dc03482ad158901a61988339158500de1a28069002100ae009802b000e038402e402b8056017400982a9006e0ed48ec403780ba004c155402b8022004c30086df004e00dc08a8335005501a66be8ac7066635da01bcd8b023e0742015cacd03822a2a010c013004200e401080370026076c00a4021806e200c010802a80cf00ec0df402b805600dc00980850076069a015c013017a00dc01587fb00264444034806700da001c89684f124224d942d086211d1e2d8c07482ec8057004c888803700560cdc04580108057001c01b8013224619d40d381f10055021e0dd8c1280eb305c0dd8c5280b330540dd8c50806f004c01b818280af068c03040378026001c01b945705ba0f5201bc013004e095c505402180d61c0200dce1f066a384a00cce2b15ce0cd470b40138452004c00d80370032033c08540198026006c0fd4013804200643ef818b00261e4c0558021000e1f443fd84f10c42009c02b802b003606da009c0210032062400387d10ff613c431082bb0fda062c02b802b0036004c01b8011010e29a41dc4019804205a401084f100ae001c3e887fb0c4200ac02c8019027e008427881890316001c3e887fb0c4209242c291788033062400c80610316006c01b8011062a021c06680ab0a2a0b2202cc02109e2062c00380570fa21fec310802b0036004c01b805900220ee418a808680b30084278818b00ae))) (q (q (ReplayFast.packedGroup 6 0x2a03fc559001501ee74c800a80cb0e7c00540538b72002a027c5b3001501362d6800a808f0e840054045813a002a021c5bb001500f628a800a8077160c005401d8b82002a00ac21f0017007403a8065002a00f4005815100760652005c0150016324201ec0650016324402384e901ad00ee0058065008e021c01d40158612002c00a8c99007a0bfc0538ca6807b002c18482ff00ca002c62d82cf030e082c618401580160e3c00a403b807a035a01ac2eb021500be22f804e803b046400a800b806a01940058061028600bc01d9041001e001c00e867505de010c118807f055e0a840b180d9012205e403d87ab01b9010e0058061006a00ec0a19041001e3e1c00f829d129e054c2f780df08fe453431d403b805e050c01a800b00c24534355402f80ca00bc08c82eb091e00ec05a80e102520044007840100da019c8c68151032900be01a84690016018420f8d29073a1d8c3ae91a1053a4fb499b821b0a2217bc017800f1c86014c00f400b806a0434007864100ca050c08a82ef008a010c1068131023e0e746b881ef05e20b540058dbc808700d4086800f02860454022804302261b6408f4043806a0434007804d006a0434007846b0c82468c9df841d0016010a022c8a900461aaa021c065011603340a88198806b05240a185750176018414e8631006a007c82f800f003a010c2ff80ff022e04b43268f990f3202f4741814b2549010e14e873b09b2082410592a5058a010a01ac0bb00c20a740a1857500ca026c0078007006a3d842ff804520aa13643cc817300fa14441d5409b828615d407380bb00c20a74997863100ca0a840b1809b154e45640d7812c8177050c08a85ff021a003c332857520aa4efc3d4801f268e02ea066c08b021d02d605a80cc8087010c066409b8136033208fc125019902f605e80cc8237169414941118b4a473a087c11f019904360d180cc820b169412f40ff829e033207bc5a5021d03be2d281e881cb16940c040df81be0332017c02f019900d601a80cc81a31694068401d803a033206ec0dd0199038e2d284c881c3038c06640918122033206cc3bd019903562d281468187169425e40bf8b4a4bc2057c5a525b902b62d291d88153169480040a78b96033204ec5a50b39025e5488b93066a2e5203ac00700ce003a02ac2eb017d013e1938093070d00f627784e902550036150801e8017051400f40098012028c12c80af02a2088c0ca800b03f24004014400b809e13cc004815104b2028c0068223015e06540058319235e00f48f985430a1210ea01ec22300120034057825925da0332005c4f3001600f407281f7040202b412f9001240a1524903868f0d2a01d408d829314f2118a027c04f001202bc029c22301a9013e0048151015e088c0cc8195001a096406680a3003e013c116805302b207e2029c01f063a4904132829f25d1013e0fb8201015a0d5c2779207240a013c1218675023605ec7f284bf226e03bc0ae400d82a2029c055800904b2043405080a3015e080413d81f7032a400407082931c5a2ba467a8bad02be2dfa004c151008e029c05582011886010427780cb00120434006829f1ec2007c11b827e8013054402380a701560804621800b03ee13bc06580090b8e03fc05580a7050e06641df8143085203e41778a67050e08948c68194808f014c02a804702a20274004803d04520ebc10080ad09de025c16180ca813b014c0548055008e054406183bf202a0554114819508520c0c8568ffd05a60092029c0a9013a01840238151019a1454029811d202a13cc294801f050a0ae46434053807a0544029815b243e123401e80a9008e054427781d70196055c05683bf0cea11fc23982c108c6048430f810481530544054803d01b102a662181f9015207fa06cc22303ed0276023815101b213cc08e80cb001a18648fa809c81b305440238111054a04ec00f409d84fe007c30c828480ab05440058c4300a9014e1118200808f014c02380411886054402ac081033e07fa029c04107ae030a023c041023a12dc80a80f7188641a40ad838f02a2058411483af040202740cc804704ca09ba023c1510452066414b81950082047425d813303f2080403c80e501860f441df80f720d2003c18482c101b2011c02a8053082618b41538061084204fc8cd935d0ec21cf415983650d060a341024161844603340078199054e0184013851519ad036606c831d003d057e031808c82b705440b480cd02c2057c10081f9075a020c80a80a702b5057e0af815102c211f424584ef023a032c005803d00820efc0fb8eaf277a1a3c00f827f057e0ae41d682cc82c305a4066815f071e0c2410c816b0aaa13bc08e80cb00823ca475780610bde05820b6c4f3023905ae19d815e82d3259c0afc15f076e03320afc22302bd058628a90b70a75057e2d2815102ae13bc27481f9075a04340adc19502b340043ff4157823a00f4121410d814e02ac10084ef048500e604280388003043400085b90b62083a0a8c16300260536007801f05aa009a05ac2590169011602282e281930114064414b808a34ba0a3c0450ded04fe02283ca826f011474d40d3808a034a09ac045119504b602288d68247011446f410d8002077c2d7822680ef003c2168076820b09fc00f40ef8572093a06ac2a102d902d620780108137026c151407f8106) (ReplayFast.packedGroup 6 0x2e001800b00c2494c345400b8002028c210803d00fa39dc05e4007800600041c790910c6e15f42ca85970041001642980038006003a000c001000a0032000c00b000a041c225800100ba004c0598029000d004e0a180018016041c225826b002a000406f80051b09002e0028001012a005400580df1b09002e00180050025001e000857500ea020c040801901e2127c012802f02710006000800580ea088a000c00d0006000410a905d001d00060018001000a08d4007800701060bac02a8035003600e42748f61002e00aa002c065000204bc03a8083193236140e982f11b9a0a8401880fb003e05b4600800504f10006001848d001608040fb8001001e033c01680268063000c00780fb054e0a841f0806101b2433c00f402d80ca32645398e1f1b0a074c1788dcd054e03e4080850101dd009e001800b0162080400780cf03ee1524068827b091a08d405b82eb0036021402a80571946009c01592cd247e01a498a801f2822097484c81d48027003c23e826b001b019400a8d848017000c0058013001d002e05b8149001608d402a400b801600160c680048017002c13d80b1011e024c03a812f02ca058c012801f01d60424841842900c2433c06c400b800609ec097848d007e01d400780b7001a019407d80f501fa2b84058808f012600941e280c102ce00b428080ef0cba17e406d82ef001500b60f6803705e203ca006c2eb024d002e7008e0306be2d9a001c02700161a04006863726e6000c03f868100623754178806700fe088c6c7400d801600b403f868100060bbc0068e091916370422f8373013a0bc47058d7301ee02ac04f8388801b00b403f868105de382413e800c80630dcc04e402d82861a04001806704460b3a014c047193100862f9828f0cae1554288804280370bac008c01100120a6a00cc0950032117c1d68f3900e500661d68095028201ca006c37300f5002e030800b00ce0054111874c80171a04001c00f000600342fb8232800b005401b40038006003c15082d5003d000e0e782970bde0a9c001851109ce003c03086470f361cf47778019031a039c03c80050aaa034405680a9015e078c13b826701de01bc11c83df061211d41b440058032000c0c6813d01ce01e42f782970a22003c15380610c8e1e8479a879b09ce020c00d80ef023a3cdc6db84fd06e20014005838f0205006e0a68019000606340738083010a07e403580dd0bde0a5c28882a700c2191c3d08f3504ee099c00d8005002a363a00dc4e704d208543d5860d0216103c03680250d12031200cc18f00070a9c00782a1015a007c03b822300320024001801b0051000e00780030145006e15392f31b6e011200cc2d500410016007936d01a9000e03f8018800303440f1804d0006021c01984d7000201c45bb8b7f00122dbc1048b2d01220264051400181a200040048511000a0b4406881e30006021c01980010012001400d80a301222a5426b885d005a1bf4367810500b6012c577401b8a222a4c5d18ba915e60fac046400581a2000c043809b03ae144402780a1194d0006001803309ae021c06881e303ae013428880b1009220fc01886fd0d9e0004082805915bd000602685110036000c019808701a2078c0eb80b1009220fc37d86dd09ae03240028031009a14442778c43019601041e3805900022ff412d80d2809303440f1804d0a2201645ba403381a2026c019804900122adc19a8ce6809f3d1c0ca40498006021c06881e30136075c0268511009100ce001808701a2078c04d81d7009a144401980498162016467540338006021c06881e30136144400480a3009200cc048804f151e0824558404f95662e4438486cb0daa04dc0f24033810e339455a8b8f164a00cc3848c93026d0126068809b03ae02840ca80e11835000e068809b03ae332406881e30006075c54080d103ae000c0f1804d168a00245a18335244e012457880a11601000e068809b0a92075c02685110062014c0ec8037158a013c277885d000601ec37d86fd0d021c64367805b023a0b8402080fe80a7034402780d103ae0024031805317260284627405380c6000c28880d103ae00240298335012e028454f405381a2026c0eb80a3244e2a4405081950122481456587d701ed013e26b80c8809b013c06881e30136075c029804d071e1444058805916923314565808d0006134202cc09b01a2075c9dd404f80a6013c02c8d8e80e3018c06440598446013c02680cd00b201c40528ca080b3013c026810d019a0e3c28880b90f9a027c02c87e505963854125833903d6038a05cc0cd009a013c05c82cb02fa06246878dd11c0e0a2c15c8dac817304341c785110fca02e40748339025102e61c780b904c2019408380e2819b014c1c780cd0f9a1434058410d86620e3c2888309025104161ae80c881ff3cbc664400b8822002a000c001001501de03b800a80b3016400540f78236002a010c021001503be088800a81cf041400540e58eae002a071c2830015038607b800a81bf11b400540dd81de002a06cc0e50015035e186800a81a3034400540d581c6002a066c6c90015030e06a800a817f182c00540bda806002a05dcfad001502d6792800a815f030c00540ad817e002a054c0af0015017e02f800a814f4afc005409da41e002a04dc0ad00150246054800a8117482c00540878b5e)) (q (ReplayFast.packedGroup 3 0xc6c008400f828603b48128773012a03dc0458ca6801b028c000400b80160014006800f00063d8400f80d70ed61c9c14c80b4801f01d41118015025e003a006c075002a04bc111800d001f052c13a80a70076017c3a385110e4e1c1c10b8173032e0a5c05a400d80060054234802301ae04d43af876b082e41543938fd7041a02d4129801f24a630ac030400b80ea001400080a3071e0024005800300ea003403091f1002a10d40078469083a03948a48fd70246094c850801f018e01a2007c00300ea088c006806123e2005409785ff025a4154061830b0e921e146b7846f003a0af42f7851103e900368a680bb0bfd) (q (ReplayFast.packedGroup 2 0x307a000c00300ea003c2ba800d1a521d7c39f86ab1f96044c000800923e218ec8508499018e17bc0448607003d0036007857501be0bac006811300a2000c03a8013001a044c84887690afa18ec87c80150ebe02fc39f8010802701d4006811308d2018459f875f0eca1cfc3c4801500760074008d0770a22) (ReplayFast.packedGroup 1 0x2c002800f0aea0034694841d0ec61d740008061007a01f2000c003001e15d40068d290eca1e241b584350002001c84881130afa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28621 : (runProg 6 (evenMask 217) (s28621,get4 s28621 0) p28621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h32 h38 h64 h72 h76 h78 h84 h87 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u32 (R u27 (R u23 Z1577 23) 27) 32)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4228,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1147,Z5870,Z1147,Z1147⟩,⟨(R u107 Z2232 107),(R (R Z7282 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2971,(R Z7797 u31 31),Z2971,Z2971⟩⟩,⟨⟨(R u72 Z276 72),Z4728,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1354,(R Z6719 u68 68),Z1354,Z1354⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7366 u16 16),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3158⟩,⟨⟨(R u76 Z610 76),Z5220,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6920 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),Z7536,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3517⟩,⟨⟨(R u84 Z1019 84),Z5620,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2038,(R (R Z7036 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u23 Z2796 23),Z7675,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4252,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1216 32),(R (R Z6100 u64 64) u128 128),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u43 Z2250 43),(R Z7308 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2993,Z7837,Z2993,Z2993⟩⟩,⟨⟨(R u72 Z388 72),(R Z5096 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z6768 u16 16) u68 68),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2479,(R Z7392 u16 16),Z2479,Z2479⟩,(R Z3207 u128 128)⟩,⟨⟨Z677,Z5292,Z677,Z677⟩,⟨(R u107 Z1818 107),Z6940,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2659,Z7583,Z2659,Z2659⟩,Z3616⟩,⟨⟨(R u93 Z1077 93),Z5643,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z2063 38),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R Z2838 u87 87),(R (R Z7717 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,Z6366,Z1311,Z1311⟩,⟨(R u45 Z2309 45),(R Z7328 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3052⟩,⟨⟨(R u65 Z440 65),(R Z5160 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1510 93),(R (R (R Z6817 u64 64) u68 68) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2513 113),Z7425,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3325⟩,⟨⟨Z776,Z5310,Z776,Z776⟩,⟨Z1884,Z6973,Z1884,Z1884⟩,⟨Z2705,Z7624,Z2705,Z2705⟩,Z3683⟩,⟨⟨Z1109,Z5806,Z1109,Z1109⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2865 u64 64),(R (R (R Z7747 u31 31) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3970⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4684,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1327,(R (R Z6597 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u109 Z2327 109),(R Z7347 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z505,(R Z5183 u78 78),Z505,Z505⟩,⟨(R Z1544 u29 29),(R (R (R Z6873 u64 64) u68 68) u128 128),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u49 Z2531 49),(R (R Z7460 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩,⟨⟨(R Z906 u20 20),Z5492,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u38 Z1964 38),Z7003,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2756,Z7650,Z2756,Z2756⟩,Z3759⟩,⟨⟨Z1130,Z5854,Z1130,Z1130⟩,⟨Z2204,Z7239,Z2204,Z2204⟩,⟨(R u49 Z2902 49),(R Z7773 u31 31),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4171 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4234,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1154 23),(R Z6038 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2236 107),(R (R Z7291 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2978,(R (R (R Z7814 u31 31) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u23 Z317 23),(R Z5060 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1359,(R Z6727 u68 68),Z1359,Z1359⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7374 u16 16) u31 31),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z5242,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1731,(R Z6925 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3553⟩,⟨⟨(R u84 Z1026 84),Z5624,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z2046,(R Z7062 u16 16),Z2046,Z2046⟩,⟨(R u23 Z2807 23),Z7679,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u72 Z1246 72) 84),(R Z6246 u16 16),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7314 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2997,Z7843,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z395 72),(R Z5100 u78 78),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 Z1493 93),(R (R Z6774 u16 16) u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2485 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3211⟩,⟨⟨(R Z694 u16 16),Z5298,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1833,(R (R Z6945 u64 64) u128 128),Z1833,Z1833⟩,⟨Z2665,Z7593,Z2665,Z2665⟩,Z3620⟩,⟨⟨Z1097,Z5647,Z1097,Z1097⟩,⟨(R u72 Z2082 72),Z7164,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2843,Z7724,Z2843,Z2843⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4608,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1315,Z6478,Z1315,Z1315⟩,⟨(R u109 Z2314 109),(R Z7333 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z465,(R Z5164 u78 78),Z465,Z465⟩,⟨(R u93 Z1516 93),(R Z6825 u68 68),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2518 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3351⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z5440,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨(R Z1888 u68 68),Z6979,(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨(R u113 Z2714 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3707⟩,⟨⟨Z1113,Z5838,Z1113,Z1113⟩,⟨Z2175,Z7193,Z2175,Z2175⟩,⟨Z2870,Z7754,Z2870,Z2870⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4696,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1338,Z6630,Z1338,Z1338⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z5187 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1563,(R (R (R Z6882 u64 64) u68 68) u128 128),Z1563,Z1563⟩,⟨(R u113 Z2551 113),Z7475,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨(R u84 Z923 84),Z5497,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u38 Z1968 38),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨Z2771,Z7656,Z2771,Z2771⟩,Z3763⟩,⟨⟨Z1135,Z5858,Z1135,Z1135⟩,⟨(R u43 Z2213 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z7777,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1161 23),Z6066,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2240 107),(R Z7298 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2984,Z7820,Z2984,Z2984⟩⟩,⟨⟨(R u72 Z331 72),(R Z5068 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R u27 Z1383 27) u31 31),(R Z6736 u68 68),(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3191⟩,⟨⟨(R u45 Z622 45),Z5246,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1778 u102 102),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2628,(R (R Z7563 u64 64) u128 128),Z2628,Z2628⟩,Z3572⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z5635,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u38 Z2050 38),(R (R Z7081 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2819,(R (R Z7686 u64 64) u128 128),Z2819,Z2819⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z6302,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2276 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7850 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),(R Z5121 u78 78),(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨(R u93 Z1497 93),(R Z6779 u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z7413,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3237 u31 31)⟩,⟨⟨(R Z746 u16 16),Z5302,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1849,Z6960,Z1849,Z1849⟩,⟨Z2671,(R (R Z7604 u64 64) u128 128),Z2671,Z2671⟩,Z3641⟩,⟨⟨Z1101,Z5651,Z1101,Z1101⟩,⟨Z2092,(R Z7174 u16 16),Z2092,Z2092⟩,⟨Z2850,(R (R Z7729 u64 64) u128 128),Z2850,Z2850⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,Z6510,Z1319,Z1319⟩,⟨(R u109 Z2319 109),(R Z7337 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3092⟩,⟨⟨(R Z483 u12 12),(R Z5175 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u32 Z1530 32),(R (R (R Z6847 u64 64) u68 68) u128 128),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2523 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R (R Z6991 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z7637,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3713⟩,⟨⟨Z1119,Z5842,Z1119,Z1119⟩,⟨Z2196,(R (R Z7214 u64 64) u128 128),Z2196,Z2196⟩,⟨Z2882,Z7763,Z2882,Z2882⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4704,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,Z6658,Z1344,Z1344⟩,⟨(R u45 Z2335 45),(R Z7356 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z551 107),(R Z5191 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u32 Z1636 32),Z6889,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2555 113),Z7483,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩,⟨⟨Z934,Z5502,Z934,Z934⟩,⟨Z2017,Z7022,Z2017,Z2017⟩,⟨(R Z2781 u102 102),(R Z7661 u31 31),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3773⟩,⟨⟨Z1139,Z5862,Z1139,Z1139⟩,⟨(R u43 Z2223 43),(R (R Z7256 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2949,Z7784,Z2949,Z2949⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4243,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1201,Z6078,Z1201,Z1201⟩,⟨(R u43 Z2244 43),(R Z7303 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2988,(R (R Z7832 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u72 Z381 72),(R Z5072 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u32 (R u27 Z1414 27) 32),(R (R Z6764 u16 16) u68 68),(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3203⟩,⟨⟨(R u109 Z659 109),Z5281,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1782 u102 102),Z6935,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2651 u20 20),Z7569,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3602⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),Z5639,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z2055,(R (R Z7136 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2834,Z7703,Z2834,Z2834⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4460,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,Z6334,Z1307,Z1307⟩,⟨(R u45 Z2300 45),(R Z7323 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u1 Z414 1),(R Z5125 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1503 93),(R (R (R Z6805 u64 64) u68 68) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2509 113),Z7421,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z772,Z5306,Z772,Z772⟩,⟨Z1856,Z6967,Z1856,Z1856⟩,⟨Z2675,(R (R Z7617 u64 64) u128 128),Z2675,Z2675⟩,Z3656⟩,⟨⟨Z1105,Z5802,Z1105,Z1105⟩,⟨(R Z2096 u102 102),(R Z7178 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2859,(R (R Z7740 u64 64) u128 128),Z2859,Z2859⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4668,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1323,(R (R Z6566 u64 64) u128 128),Z1323,Z1323⟩,⟨(R u109 Z2323 109),(R Z7341 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z495,(R Z5179 u78 78),Z495,Z495⟩,⟨(R u32 Z1534 32),(R (R (R Z6855 u64 64) u68 68) u128 128),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2527 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3378⟩,⟨⟨Z883,Z5480,Z883,Z883⟩,⟨(R u38 Z1955 38),Z6996,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2748 38),Z7643,(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3722⟩,⟨⟨Z1126,Z5846,Z1126,Z1126⟩,⟨Z2200,Z7227,Z2200,Z2200⟩,⟨(R Z2890 u128 128),(R Z7769 u31 31),(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z247,Z4721,Z247,Z247⟩,⟨Z1350,(R (R Z6706 u64 64) u128 128),Z1350,Z1350⟩,⟨(R u45 Z2339 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z597 76),Z5216,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u31 31) 32) u64 64),(R (R Z6916 u64 64) u128 128),(R (R u32 (R (R Z1649 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3491⟩,⟨⟨(R u84 Z972 84),Z5507,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2022,(R (R Z7030 u64 64) u128 128),Z2022,Z2022⟩,⟨(R Z2785 u102 102),Z7669,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3795⟩,⟨⟨Z1143,Z5866,Z1143,Z1143⟩,⟨(R u107 Z2227 107),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2960,Z7791,Z2960,Z2960⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4230,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u23 Z1149 23),Z5871,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2233 107),(R (R Z7286 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2973,(R Z7804 u31 31),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z285 72),Z4730,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1355,(R Z6721 u68 68),Z1355,Z1355⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7368 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3176⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z5221,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6921 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3521⟩,⟨⟨(R u84 Z1020 84),Z5621,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2041,(R Z7045 u31 31),Z2041,Z2041⟩,⟨(R u23 Z2797 23),Z7676,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4344,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z6122,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u107 Z2269 107),(R Z7309 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2994,(R (R Z7839 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u72 Z389 72),(R Z5097 u78 78),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u84 Z1454 84),(R (R Z6769 u16 16) u68 68),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2482 u128 128),(R Z7393 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨Z688,Z5293,Z688,Z688⟩,⟨(R u107 Z1819 107),Z6942,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2661 84),Z7584,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3617⟩,⟨⟨(R Z1091 u87 87),Z5644,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2066,Z7155,Z2066,Z2066⟩,⟨(R Z2839 u87 87),Z7718,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4468,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1312,(R (R Z6446 u64 64) u128 128),Z1312,Z1312⟩,⟨(R u45 Z2310 45),(R Z7330 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3067⟩,⟨⟨(R u65 Z446 65),(R Z5161 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1513 93),(R Z6822 u68 68),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2515 113),Z7430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z5311,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R Z1885 u68 68),Z6975,(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R u113 Z2708 113),Z7625,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3684⟩,⟨⟨Z1110,Z5807,Z1110,Z1110⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7189,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2866 u64 64),Z7748,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1333,(R (R Z6598 u64 64) u128 128),Z1333,Z1333⟩,⟨(R u109 Z2328 109),(R Z7348 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3105⟩,⟨⟨(R Z510 u78 78),(R Z5184 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1550 93),(R Z6875 u68 68),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7467 u31 31) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨(R u84 Z920 84),Z5494,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u38 Z1965 38),Z7005,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2762,(R (R Z7651 u64 64) u128 128),Z2762,Z2762⟩,Z3760⟩,⟨⟨Z1131,Z5855,Z1131,Z1131⟩,⟨Z2205,Z7242,Z2205,Z2205⟩,⟨Z2916,(R Z7774 u31 31),Z2916,Z2916⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4235,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1155 23),(R Z6040 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2237 107),(R (R Z7292 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2979,(R (R (R Z7816 u31 31) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u23 Z320 23),(R Z5064 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 Z1362 27),(R (R (R Z6730 u64 64) u68 68) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z5243,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨(R u38 Z1742 38),(R Z6926 u16 16),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2616 113),Z7559,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3557⟩,⟨⟨(R u84 Z1028 84),Z5632,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2047,(R Z7065 u16 16),Z2047,Z2047⟩,⟨Z2815,(R (R Z7681 u64 64) u128 128),Z2815,Z2815⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4443,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R Z6248 u16 16),Z1254,Z1254⟩,⟨(R u107 Z2273 107),(R Z7315 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2998,(R (R Z7845 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u72 Z399 72),(R Z5101 u78 78),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u93 Z1494 93),(R (R Z6775 u16 16) u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2486 u128 128),(R (R Z7410 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R Z695 u16 16),Z5299,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1837,Z6954,Z1837,Z1837⟩,⟨(R u84 Z2667 84),(R (R Z7596 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3633⟩,⟨⟨Z1098,Z5648,Z1098,Z1098⟩,⟨Z2083,(R (R Z7166 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2844,(R (R Z7726 u64 64) u128 128),Z2844,Z2844⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4612,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,Z6482,Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R Z7334 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z476,(R Z5172 u78 78),Z476,Z476⟩,⟨(R u93 Z1517 93),(R Z6826 u68 68),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2519 113),Z7435,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5441,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1889 u68 68),(R (R Z6981 u64 64) u128 128),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨(R u113 Z2718 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3708⟩,⟨⟨Z1114,Z5839,Z1114,Z1114⟩,⟨Z2176,Z7198,Z2176,Z2176⟩,⟨Z2872,Z7757,Z2872,Z2872⟩,(R Z4131 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4698,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z6638,Z1341,Z1341⟩,⟨(R u45 Z2332 45),(R Z7353 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5188 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (R Z6883 u64 64) u68 68) u128 128),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2552 113),Z7476,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨(R u84 Z924 84),Z5499,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u38 Z1969 38),Z7016,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2773,Z7657,Z2773,Z2773⟩,Z3764⟩,⟨⟨Z1136,Z5859,Z1136,Z1136⟩,⟨(R u43 Z2214 43),Z7248,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4240,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1164 23),(R Z6070 u31 31),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2241 107),(R Z7300 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2985,(R (R Z7822 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z333 72),(R Z5069 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R u27 Z1385 27) u31 31),(R Z6745 u68 68),(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨Z2435,(R Z7383 u16 16),Z2435,Z2435⟩,Z3193⟩,⟨⟨(R u45 Z631 45),Z5278,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1779 u102 102),Z6932,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2639,(R (R Z7566 u64 64) u128 128),Z2639,Z2639⟩,Z3575⟩,⟨⟨(R u84 Z1037 84),Z5636,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u38 Z2051 38),Z7111,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2821,(R (R Z7687 u64 64) u128 128),Z2821,Z2821⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z6314,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7320 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7851 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u72 Z403 72),(R Z5122 u78 78),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u93 Z1498 93),(R Z6786 u68 68),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z7414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z5303,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1850,Z6961,Z1850,Z1850⟩,⟨(R u84 Z2672 84),(R (R (R Z7611 u31 31) u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3652⟩,⟨⟨Z1102,Z5652,Z1102,Z1102⟩,⟨(R u72 Z2093 72),(R Z7175 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2852,(R (R Z7731 u64 64) u128 128),Z2852,Z2852⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1320,(R (R Z6530 u64 64) u128 128),Z1320,Z1320⟩,⟨(R u109 Z2320 109),(R Z7338 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3093⟩,⟨⟨Z484,(R Z5176 u78 78),Z484,Z484⟩,⟨(R u32 Z1531 32),(R Z6849 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2524 49),Z7444,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5477,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z6992,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,Z7638,Z2731,Z2731⟩,Z3715⟩,⟨⟨Z1123,Z5843,Z1123,Z1123⟩,⟨Z2197,Z7216,Z2197,Z2197⟩,⟨Z2885,Z7764,Z2885,Z2885⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4706,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R (R Z6670 u64 64) u128 128),Z1345,Z1345⟩,⟨(R u45 Z2336 45),(R Z7357 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z556 107),(R Z5192 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 (R (R Z1646 u16 16) u31 31) 32),Z6898,(R u32 (R (R Z1646 u16 16) u31 31) 32),(R u32 (R (R Z1646 u16 16) u31 31) 32)⟩,⟨(R u113 Z2556 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩,⟨⟨Z936,Z5503,Z936,Z936⟩,⟨Z2018,Z7023,Z2018,Z2018⟩,⟨Z2782,(R (R (R Z7666 u31 31) u64 64) u128 128),Z2782,Z2782⟩,Z3774⟩,⟨⟨Z1140,Z5863,Z1140,Z1140⟩,⟨(R u43 Z2224 43),(R Z7257 u31 31),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2950,(R (R Z7786 u64 64) u128 128),Z2950,Z2950⟩,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4244,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 (R u23 Z1203 23) 32),Z6080,(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨(R u43 Z2245 43),(R Z7304 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,Z7833,Z2989,Z2989⟩⟩,⟨⟨(R u72 Z382 72),(R Z5089 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u27 Z1417 27),(R (R Z6765 u16 16) u68 68),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7388 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3204⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5282,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1784,Z6936,Z1784,Z1784⟩,⟨(R Z2652 u20 20),Z7574,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3613⟩,⟨⟨Z1042,Z5640,Z1042,Z1042⟩,⟨Z2057,(R (R Z7144 u64 64) u128 128),Z2057,Z2057⟩,⟨(R Z2835 u87 87),(R (R Z7704 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1308,(R (R Z6346 u64 64) u128 128),Z1308,Z1308⟩,⟨(R u45 Z2301 45),(R Z7325 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z420 1),(R Z5126 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1506 93),(R Z6811 u68 68),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2510 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3263⟩,⟨⟨Z773,Z5307,Z773,Z773⟩,⟨Z1858,(R (R Z6970 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z7618,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3671⟩,⟨⟨Z1106,Z5803,Z1106,Z1106⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7179 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7741 u31 31),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4672,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1324,(R (R Z6568 u64 64) u128 128),Z1324,Z1324⟩,⟨(R u109 Z2324 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u76 Z499 76),(R Z5180 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u32 Z1535 32),(R Z6865 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u49 Z2528 49),Z7455,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3412⟩,⟨⟨Z900,Z5489,Z900,Z900⟩,⟨(R u38 Z1956 38),Z6997,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2749,(R Z7644 u31 31),Z2749,Z2749⟩,Z3724⟩,⟨⟨Z1127,Z5847,Z1127,Z1127⟩,⟨Z2201,Z7228,Z2201,Z2201⟩,⟨(R Z2891 u128 128),(R Z7770 u31 31),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z4723,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1351,(R (R Z6710 u64 64) u128 128),Z1351,Z1351⟩,⟨(R u109 Z2356 109),(R Z7363 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z603 76),Z5217,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u31 31) 32) u64 64),(R Z6917 u16 16),(R (R u32 (R (R Z1650 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2579 49),Z7506,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3493⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5508,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2025,Z7031,Z2025,Z2025⟩,⟨(R Z2786 u102 102),(R (R Z7672 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3799⟩,⟨⟨Z1144,Z5867,Z1144,Z1144⟩,⟨(R u107 Z2228 107),(R (R Z7277 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2962,(R (R Z7793 u64 64) u128 128),Z2962,Z2962⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4232,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z1151 23),Z5872,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2234 107),Z7288,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,(R (R (R Z7807 u31 31) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4732,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1357,(R Z6724 u68 68),Z1357,Z1357⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z5238,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6922 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7545 u31 31) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3528⟩,⟨⟨(R u84 Z1022 84),Z5622,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2043,(R (R Z7052 u64 64) u128 128),Z2043,Z2043⟩,⟨(R u23 Z2803 23),(R (R Z7677 u64 64) u128 128),(R u23 Z2803 23),(R u23 Z2803 23)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1240 84),(R (R Z6230 u64 64) u128 128),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2270 107),(R Z7310 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2995,(R (R Z7841 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u72 Z393 72),(R Z5098 u78 78),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u76 Z1455 76),(R (R Z6770 u16 16) u68 68),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2483,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2483,Z2483⟩,Z3209⟩,⟨⟨(R Z692 u16 16),Z5294,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u107 Z1827 107),Z6943,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2663 84),(R (R Z7587 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3618⟩,⟨⟨Z1095,Z5645,Z1095,Z1095⟩,⟨Z2080,(R (R Z7157 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2840,Z7721,Z2840,Z2840⟩,Z3866⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4596,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1313,(R (R Z6448 u64 64) u128 128),Z1313,Z1313⟩,⟨(R u45 Z2311 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z455,(R Z5162 u78 78),Z455,Z455⟩,⟨(R u93 Z1514 93),(R Z6823 u68 68),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2516 113),Z7431,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3328⟩,⟨⟨(R u76 Z810 76),Z5312,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1886 u68 68),Z6976,(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨(R u113 Z2712 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3686⟩,⟨⟨Z1111,Z5809,Z1111,Z1111⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7191,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,Z7749,Z2867,Z2867⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4692,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1336,(R (R Z6600 u64 64) u128 128),Z1336,Z1336⟩,⟨Z2329,(R Z7349 u16 16),Z2329,Z2329⟩,(R u45 Z3108 45)⟩,⟨⟨Z512,(R Z5185 u78 78),Z512,Z512⟩,⟨(R u93 Z1552 93),(R Z6878 u68 68),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2549 113),Z7471,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨(R u84 Z921 84),Z5495,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u38 Z1966 38),(R (R Z7008 u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2764,Z7654,Z2764,Z2764⟩,Z3761⟩,⟨⟨Z1132,Z5856,Z1132,Z1132⟩,⟨Z2206,Z7244,Z2206,Z2206⟩,⟨(R u113 Z2921 113),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1158 23),Z6042,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2238 107),(R Z7294 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2982,(R (R (R Z7817 u31 31) u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u72 Z328 72),(R Z5066 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R u27 Z1381 27) u31 31),(R (R Z6732 u16 16) u68 68),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7377 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z5244,(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1755,(R Z6927 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3561⟩,⟨⟨(R u84 Z1030 84),Z5633,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2048,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2048,Z2048⟩,⟨Z2816,Z7682,Z2816,Z2816⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4444,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z1258 27),(R Z6258 u16 16),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u107 Z2274 107),(R Z7316 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2999,(R (R Z7847 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u72 (R Z400 u68 68) 72),(R Z5118 u78 78),(R u72 (R Z400 u68 68) 72),(R u72 (R Z400 u68 68) 72)⟩,⟨(R u93 Z1495 93),(R (R Z6777 u16 16) u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z7411,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z697 u16 16),Z5300,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1841,(R (R Z6958 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u84 Z2669 84),Z7599,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3637⟩,⟨⟨Z1099,Z5649,Z1099,Z1099⟩,⟨(R u72 Z2084 72),(R (R Z7171 u64 64) u128 128),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2846,Z7727,Z2846,Z2846⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,(R (R Z6490 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u109 Z2316 109),(R (R Z7335 u16 16) u31 31),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z478,(R Z5173 u78 78),Z478,Z478⟩,⟨(R u93 Z1518 93),(R (R (R Z6828 u64 64) u68 68) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2521 113),Z7440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5442,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,Z6987,Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z7633,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3710⟩,⟨⟨Z1115,Z5840,Z1115,Z1115⟩,⟨Z2177,Z7200,Z2177,Z2177⟩,⟨Z2878,(R (R Z7758 u64 64) u128 128),Z2878,Z2878⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4700,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R (R Z6650 u64 64) u128 128),Z1342,Z1342⟩,⟨(R u45 Z2333 45),(R (R Z7354 u16 16) u31 31),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5189 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1614 93),Z6886,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2553 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩,⟨⟨Z926,Z5500,Z926,Z926⟩,⟨Z1996,Z7018,Z1996,Z1996⟩,⟨Z2775,(R (R Z7659 u64 64) u128 128),Z2775,Z2775⟩,Z3765⟩,⟨⟨Z1137,Z5860,Z1137,Z1137⟩,⟨(R u43 Z2221 43),Z7253,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,Z7782,Z2942,Z2942⟩,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4241,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1167 23),(R Z6072 u31 31),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2242,(R Z7301 u16 16),Z2242,Z2242⟩,⟨Z2986,Z7827,Z2986,Z2986⟩⟩,⟨⟨(R u72 Z335 72),(R Z5070 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R u27 Z1386 27) u31 31),(R (R (R Z6747 u64 64) u68 68) u128 128),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨(R Z2456 u64 64),(R Z7384 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3201⟩,⟨⟨(R u45 Z633 45),Z5279,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1780 u102 102),Z6933,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2645,Z7567,Z2645,Z2645⟩,Z3578⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),Z5637,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u38 Z2052 38),Z7113,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2827,Z7693,Z2827,Z2827⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4454,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),Z6326,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7321 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 Z3028 107),(R (R Z7852 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 (R Z404 u68 68) 72),(R Z5123 u78 78),(R u72 (R Z404 u68 68) 72),(R u72 (R Z404 u68 68) 72)⟩,⟨(R u93 Z1500 93),(R Z6790 u68 68),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2507 113),Z7417,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5304,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1853,Z6962,Z1853,Z1853⟩,⟨(R u84 Z2673 84),Z7612,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3653⟩,⟨⟨Z1103,Z5797,Z1103,Z1103⟩,⟨(R u72 Z2094 72),(R Z7176 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2853,(R (R Z7732 u64 64) u128 128),Z2853,Z2853⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4660,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R (R Z6532 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u109 Z2321 109),(R Z7339 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3094⟩,⟨⟨(R u76 Z488 76),(R Z5177 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u32 Z1532 32),(R Z6850 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 Z2525 49),Z7449,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5478,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1936 109),Z6994,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,Z7641,Z2734,Z2734⟩,Z3716⟩,⟨⟨Z1124,Z5844,Z1124,Z1124⟩,⟨Z2198,Z7217,Z2198,Z2198⟩,⟨(R Z2888 u128 128),(R (R Z7765 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1347,(R (R Z6698 u64 64) u128 128),Z1347,Z1347⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7358 u16 16),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z592 76),Z5209,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u32 (R Z1647 u31 31) 32) u64 64),Z6902,(R (R u32 (R Z1647 u31 31) 32) u64 64),(R (R u32 (R Z1647 u31 31) 32) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5504,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z2020,Z7024,Z2020,Z2020⟩,⟨(R Z2783 u102 102),Z7667,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3793⟩,⟨⟨Z1141,Z5864,Z1141,Z1141⟩,⟨(R u43 Z2225 43),Z7263,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2958,Z7788,Z2958,Z2958⟩,Z4193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4246,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1205 23),Z6086,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2247 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2990,Z7834,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z383 72),(R Z5093 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u32 (R u27 Z1420 27) 32),(R (R Z6766 u16 16) u68 68),(R u32 (R u27 Z1420 27) 32),(R u32 (R u27 Z1420 27) 32)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7389 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5283,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u43 Z1789 43),Z6937,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2653 u20 20),(R (R Z7577 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3614⟩,⟨⟨(R Z1067 u29 29),Z5641,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u38 Z2060 38),(R Z7145 u31 31),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R Z2836 u87 87),(R (R (R Z7711 u31 31) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,(R (R Z6348 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u45 Z2307 45),(R Z7326 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z434 65),(R Z5158 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1507 93),(R Z6812 u68 68),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2511 113),Z7423,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩,⟨⟨Z774,Z5308,Z774,Z774⟩,⟨Z1875,Z6971,Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7619,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3672⟩,⟨⟨Z1107,Z5804,Z1107,Z1107⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2862 u64 64),(R Z7742 u31 31),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4674,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1325,Z6586,Z1325,Z1325⟩,⟨(R u109 Z2325 109),(R Z7343 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3102⟩,⟨⟨(R u76 Z500 76),(R Z5181 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1538,(R (R (R Z6868 u64 64) u68 68) u128 128),Z1538,Z1538⟩,⟨(R u49 Z2529 49),Z7457,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3417⟩,⟨⟨(R Z904 u20 20),Z5490,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u38 Z1959 38),(R (R Z7000 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u38 Z2750 38),Z7646,(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3756⟩,⟨⟨Z1128,Z5852,Z1128,Z1128⟩,⟨Z2202,Z7229,Z2202,Z2202⟩,⟨(R Z2892 u128 128),(R Z7771 u31 31),(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R Z4169 u78 78)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4724,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1352,(R (R Z6712 u64 64) u128 128),Z1352,Z1352⟩,⟨(R u109 Z2358 109),(R Z7364 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z604 76),Z5218,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R u32 (R Z1651 u16 16) 32) u64 64),(R Z6918 u16 16),(R (R u32 (R Z1651 u16 16) 32) u64 64),(R (R u32 (R Z1651 u16 16) 32) u64 64)⟩,⟨(R u113 Z2602 113),Z7517,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩,⟨⟨(R u84 Z1016 84),Z5618,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2026,(R (R Z7033 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2787,Z7673,Z2787,Z2787⟩,Z3800⟩,⟨⟨Z1145,Z5868,Z1145,Z1145⟩,⟨(R u107 Z2229 107),Z7280,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2965,(R (R Z7795 u64 64) u128 128),Z2965,Z2965⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4233,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1152 23),(R (R (R Z6026 u64 64) u68 68) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2235 107),(R (R Z7289 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2976,(R Z7812 u31 31),Z2976,Z2976⟩⟩,⟨⟨Z300,(R Z5058 u78 78),Z300,Z300⟩,⟨Z1358,(R Z6725 u68 68),Z1358,Z1358⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7372 u16 16) u31 31),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z614 76),Z5241,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6923 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z7547,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3543⟩,⟨⟨(R u84 Z1024 84),Z5623,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2044,(R Z7054 u16 16),Z2044,Z2044⟩,⟨(R u23 Z2805 23),Z7678,(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3828⟩⟩,⟨⟨⟨Z35,Z4352,Z35,Z35⟩,⟨(R u72 Z1243 72),(R (R Z6232 u64 64) u128 128),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2271 107),(R Z7311 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2996,(R (R Z7842 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u72 Z394 72),(R Z5099 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z6773 u16 16) u68 68),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R Z2484 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z693 u16 16),Z5295,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1828 107),Z6944,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2664 84),Z7592,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3619⟩,⟨⟨Z1096,Z5646,Z1096,Z1096⟩,⟨Z2081,(R (R Z7162 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2841,(R (R Z7722 u64 64) u128 128),Z2841,Z2841⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4604,Z88,Z88⟩,⟨Z1314,Z6458,Z1314,Z1314⟩,⟨(R u109 Z2313 109),(R Z7332 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z459,(R Z5163 u78 78),Z459,Z459⟩,⟨(R u93 Z1515 93),(R Z6824 u68 68),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2517 113),Z7432,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3337⟩,⟨⟨(R u72 Z812 72),Z5438,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1887 u68 68),Z6978,(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨(R u113 Z2713 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3688⟩,⟨⟨Z1112,Z5812,Z1112,Z1112⟩,⟨Z2155,Z7192,Z2155,Z2155⟩,⟨Z2869,(R (R Z7753 u64 64) u128 128),Z2869,Z2869⟩,(R Z4129 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4694,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1337,(R (R (R Z6628 u31 31) u64 64) u128 128),Z1337,Z1337⟩,⟨(R u45 Z2330 45),(R Z7351 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5186 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1554 93),(R (R (R Z6880 u64 64) u68 68) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2550 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3458⟩,⟨⟨(R u84 Z922 84),Z5496,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u38 Z1967 38),(R Z7010 u31 31),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2769,Z7655,Z2769,Z2769⟩,Z3762⟩,⟨⟨Z1134,Z5857,Z1134,Z1134⟩,⟨(R u43 Z2212 43),Z7246,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),Z7776,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1160 23),Z6054,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2239 107),(R Z7295 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2983,Z7819,Z2983,Z2983⟩⟩,⟨⟨(R u72 Z330 72),(R Z5067 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R u27 Z1382 27) u31 31),(R Z6733 u68 68),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7379 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3189⟩,⟨⟨Z618,Z5245,Z618,Z618⟩,⟨Z1772,(R Z6928 u16 16),Z1772,Z1772⟩,⟨Z2626,Z7561,Z2626,Z2626⟩,Z3570⟩,⟨⟨(R u84 Z1033 84),Z5634,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z2049,Z7079,Z2049,Z2049⟩,⟨Z2818,(R (R Z7684 u64 64) u128 128),Z2818,Z2818⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4448,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1279 u29 29),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7318 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u43 Z3005 43),(R (R Z7848 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 (R Z401 u68 68) 72),(R Z5120 u78 78),(R u72 (R Z401 u68 68) 72),(R u72 (R Z401 u68 68) 72)⟩,⟨(R u93 Z1496 93),(R (R (R (R Z6778 u16 16) u64 64) u68 68) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),Z7412,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z724,Z5301,Z724,Z724⟩,⟨Z1844,Z6959,Z1844,Z1844⟩,⟨(R u84 Z2670 84),Z7601,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3639⟩,⟨⟨Z1100,Z5650,Z1100,Z1100⟩,⟨(R u72 Z2085 72),(R (R Z7172 u64 64) u128 128),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2847,Z7728,Z2847,Z2847⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4650,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,(R (R Z6492 u64 64) u128 128),Z1318,Z1318⟩,⟨(R u109 Z2317 109),(R Z7336 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3080⟩,⟨⟨(R Z480 u12 12),(R Z5174 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1519,(R Z6842 u68 68),Z1519,Z1519⟩,⟨Z2522,Z7442,Z2522,Z2522⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5474,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6988,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2720 113),Z7634,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3712⟩,⟨⟨Z1117,Z5841,Z1117,Z1117⟩,⟨Z2178,(R (R Z7201 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2879,Z7760,Z2879,Z2879⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4702,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1343,(R (R Z6652 u64 64) u128 128),Z1343,Z1343⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7355 u16 16),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5190 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z6887,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2554 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3464⟩,⟨⟨Z927,Z5501,Z927,Z927⟩,⟨Z2006,(R (R Z7021 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2778,(R Z7660 u31 31),Z2778,Z2778⟩,Z3767⟩,⟨⟨Z1138,Z5861,Z1138,Z1138⟩,⟨(R u43 Z2222 43),Z7255,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,Z7783,Z2946,Z2946⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u23 Z1173 23) u31 31),Z6074,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨(R u43 Z2243 43),(R Z7302 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2987,(R (R Z7829 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z352 u87 87),(R Z5071 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1413,(R (R (R Z6763 u64 64) u68 68) u128 128),Z1413,Z1413⟩,⟨(R Z2457 u16 16),(R Z7385 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3202⟩,⟨⟨(R u109 Z657 109),Z5280,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,Z6934,Z1781,Z1781⟩,⟨(R Z2650 u20 20),Z7568,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3599⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),Z5638,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z2054,(R (R Z7127 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2830,(R (R Z7696 u64 64) u128 128),Z2830,Z2830⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4458,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1304 u91 91),Z6328,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2299 45),(R Z7322 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u72 (R Z405 u68 68) 72),(R Z5124 u78 78),(R u72 (R Z405 u68 68) 72),(R u72 (R Z405 u68 68) 72)⟩,⟨(R u93 Z1501 93),(R (R (R Z6792 u64 64) u68 68) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2508 113),Z7419,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z5305,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1855,Z6965,Z1855,Z1855⟩,⟨(R u84 Z2674 84),Z7613,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3654⟩,⟨⟨Z1104,Z5798,Z1104,Z1104⟩,⟨(R u72 Z2095 72),(R Z7177 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2856,Z7739,Z2856,Z2856⟩,Z3882⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4664,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1322,Z6546,Z1322,Z1322⟩,⟨(R u109 Z2322 109),(R Z7340 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u76 Z489 76),(R Z5178 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u32 Z1533 32),(R Z6851 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 Z2526 49),Z7451,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5479,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1939 u102 102),Z6995,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2745,(R (R Z7642 u64 64) u128 128),Z2745,Z2745⟩,Z3719⟩,⟨⟨Z1125,Z5845,Z1125,Z1125⟩,⟨Z2199,(R (R Z7226 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2889,(R (R Z7768 u64 64) u128 128),Z2889,Z2889⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1349,(R (R Z6700 u64 64) u128 128),Z1349,Z1349⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7360 u16 16),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 Z594 76),Z5213,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u31 31) 32) u64 64),Z6906,(R (R u32 (R (R Z1648 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u31 31) 32) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z5506,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z2021,(R (R Z7026 u64 64) u128 128),Z2021,Z2021⟩,⟨(R Z2784 u102 102),Z7668,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3794⟩,⟨⟨Z1142,Z5865,Z1142,Z1142⟩,⟨(R u107 Z2226 107),(R (R Z7264 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2959,(R (R Z7790 u64 64) u128 128),Z2959,Z2959⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 (R u23 Z1210 23) 32),(R (R Z6098 u64 64) u128 128),(R u32 (R u23 Z1210 23) 32),(R u32 (R u23 Z1210 23) 32)⟩,⟨(R u43 Z2248 43),(R Z7307 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2991,(R (R Z7836 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z387 72),(R Z5095 u78 78),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u32 Z1426 32),(R (R Z6767 u16 16) u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2476,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2476,Z2476⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5284,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1815 107),Z6939,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u20 20),Z7578,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3615⟩,⟨⟨(R u93 Z1076 93),Z5642,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z2061 38),(R Z7149 u31 31),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R Z2837 u87 87),Z7713,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4466,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1310,Z6354,Z1310,Z1310⟩,⟨(R u45 Z2308 45),(R Z7327 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u65 Z437 65),(R Z5159 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1509 93),(R Z6813 u68 68),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2512 113),Z7424,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3324⟩,⟨⟨Z775,Z5309,Z775,Z775⟩,⟨Z1877,Z6972,Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3680⟩,⟨⟨Z1108,Z5805,Z1108,Z1108⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7744 u31 31),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4676,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1326,Z6590,Z1326,Z1326⟩,⟨(R u109 Z2326 109),(R Z7344 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u76 Z501 76),(R Z5182 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1539,(R Z6871 u68 68),Z1539,Z1539⟩,⟨(R u49 Z2530 49),Z7459,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3418⟩,⟨⟨(R Z905 u20 20),Z5491,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u38 Z1962 38),Z7002,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u38 Z2754 38),Z7647,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3758⟩,⟨⟨Z1129,Z5853,Z1129,Z1129⟩,⟨Z2203,(R (R Z7237 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2893,(R Z7772 u31 31),Z2893,Z2893⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4726,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1353,(R (R Z6715 u16 16) u68 68),Z1353,Z1353⟩,⟨(R u109 Z2361 109),(R Z7365 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z607 76),Z5219,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1678,(R Z6919 u16 16),Z1678,Z1678⟩,⟨(R u113 Z2603 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩,⟨⟨(R u84 Z1017 84),Z5619,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2032,(R (R Z7035 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2795,Z7674,Z2795,Z2795⟩,Z3803⟩,⟨⟨Z1146,Z5869,Z1146,Z1146⟩,⟨(R u107 Z2230 107),Z7281,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2968,(R (R Z7796 u64 64) u128 128),Z2968,Z2968⟩,Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28621 ok28621)
