import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s29889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 16040583311) (lf 927853678659469352) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465358) (lf 1044951124644003900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510795824) (lf 6936723459416915230756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2885804043) (lf 13087211560) (lf 2885804043) (lf 2885804043)) (node (lf 135802505322675) (lf 7379562420672666271798) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 1153012773199069192) (lf 2023623) (lf 2023623)) (node (lf 66528306077753) (lf 7674692304856976687146) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 109964249989192) (lf 12282159239) (lf 12282159239)) (node (lf 140200551833759) (lf 927851482454802504) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 1098966279539032078) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 1153055657374416952) (lf 3285391) (lf 3285391))) (node (node (lf 10847144912192639614982) (lf 7527136360068471586846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 950352989795991572) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 846773497706807344) (lf 16040943787) (lf 16040943787)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 131954281685164) (lf 1144046255204073512) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436465225) (lf 140753059340392) (lf 5436465225) (lf 5436465225)) (node (lf 141303419314385) (lf 7674674287159932289060) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 139649520787582) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 9298077847537477845046) (lf 8120639543) (lf 8120639543)) (node (lf 1007699) (lf 8707664918298619166728) (lf 1007699) (lf 1007699)) (node (lf 1144052860663513322) (lf 7674674293757002055728) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1269899) (lf 113262784872526) (lf 1269899) (lf 1269899)) (node (lf 141300197744817) (lf 9298086866831360507980) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 1153049057485979662) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 9003074060844199149628) (lf 3293461) (lf 3293461))) (node (node (lf 26940786647049) (lf 918821193455861790) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 17181179987) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057873069) (lf 1098976176351641650) (lf 132507057873069) (lf 132507057873069)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 864780749256523806) (lf 13221666949) (lf 13221666949)) (node (lf 16443138197) (lf 1080969475228827712) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 801728703729385480) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1153051257985663012) (lf 2007157) (lf 2007157))) (node (node (lf 5436219401) (lf 900825483422728227) (lf 5436219401) (lf 5436219401)) (node (lf 11585104751533024952346) (lf 900825486644019264) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 778319) (lf 8781496930589865377800) (lf 778319) (lf 778319)) (node (lf 14093884496544902529118) (lf 8781587024572645507120) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86441664369572064459407374) (lf 1144052856904466556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 1144027563506466894) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1153029266679037972) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 1153049061109858372) (lf 3260709) (lf 3260709))) (node (node (lf 11879686315) (lf 9372080983420424912926) (lf 11879686315) (lf 11879686315)) (node (lf 8560262138234951729288) (lf 950357389318963242) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856929871) (lf 1071960076145508412) (lf 62129856929871) (lf 62129856929871)) (lf 3473755))) (node (node (node (lf 13356032135) (lf 1144003926154002462) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 1144026467081896012) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 7010501413119470108680) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 1153022670817132582) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 1135012670153392192) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523358271) (lf 9298113881832055013440) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 9003056017858387312648) (lf 942187) (lf 942187)) (node (lf 1148555360443678910) (lf 7674692312553558081592) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368227) (lf 927836091842150430) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 828737103797354504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131957033582820) (lf 855775199403425830) (lf 131957033582820) (lf 131957033582820)) (lf 3162419)) (node (node (lf 16040468651) (lf 1144014369366392872) (lf 16040468651) (lf 16040468651)) (node (lf 100344827939109294114947140) (lf 1044951123838697520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452495) (lf 1062963872007028816) (lf 140203773452495) (lf 140203773452495)) (lf 3309933)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 1071961176731336846) (lf 1135019264605519912) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 113813078204559) (lf 950373883335802942) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363565) (lf 8781397866791225835556) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1400971) (lf 139651063988264) (lf 1400971) (lf 1400971)) (node (lf 7010591510958326464662) (lf 8855301946572114755638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8560054936911655288840) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 1153025969620500522) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1261038683465875464) (lf 1144024269602144328) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 35738356260921) (lf 954873080219074632) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258181) (lf 6936768483318561112078) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 8707746011679214305340) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 864777997927317534) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1044951121959649300) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1044931881311469616) (lf 1941613) (lf 1941613)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 11289920813158002606098) (lf 900819992575541302) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7583965261) (lf 140753461993582) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107210014896) (lf 8560136017098110894116) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5301854223) (lf 900819991971561526) (lf 5301854223) (lf 5301854223)) (node (lf 8120639529) (lf 954863184614424630) (lf 8120639529) (lf 8120639529)) (node (lf 1007643) (lf 7010591485112017682440) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675216444) (lf 1153022671488221232) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269909) (lf 116561319755860) (lf 1269909) (lf 1269909)) (node (lf 106115557105825) (lf 9298113888429124780108) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547813) (lf 846764700808478740) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 8560226103384309628990) (lf 3473689) (lf 3473689))) (node (node (lf 57727112224777) (lf 927828392710619166) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 950362886474530852) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091597) (lf 882806692772347960) (lf 139104396091597) (lf 139104396091597)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 900827138461597726) (lf 2617319431) (lf 2617319431)) (node (lf 12416491669) (lf 918844286689706056) (lf 12416491669) (lf 12416491669)) (node (lf 1744981) (lf 882793497022201864) (lf 1744981) (lf 1744981)) (node (lf 68727329300565) (lf 8560054953404329705510) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1225023082331226120) (lf 918839888039215168) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953559213) (lf 7822338327135587500096) (lf 12953559213) (lf 12953559213)) (node (lf 14564335777) (lf 9002866866674037407752) (lf 14564335777) (lf 14564335777)) (node (lf 115457101795695841518534718) (lf 8781695110963702595632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 855771900802187406) (lf 900806791724859422) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 828752502127525924) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 8781695128555888640080) (lf 3211559) (lf 3211559))) (node (node (lf 15906218155) (lf 116559775957032) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 950367284923760682) (lf 5302231115) (lf 5302231115)) (node (lf 13503521126143666995278) (lf 936853186835775550) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3162467))) (node (node (node (lf 73733) (lf 105564055535656) (lf 73733) (lf 73733)) (node (lf 93696104730989123407757334) (lf 1135020367338766414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778263) (lf 1153011673687425032) (lf 778263) (lf 778263)) (node (lf 8121147447) (lf 8560145025396877279270) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 1144019866924638272) (lf 14295408773) (lf 14295408773)) (node (lf 4228309023) (lf 9372026958916594040896) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 738678309348737038) (lf 1990885) (lf 1990885)) (node (lf 17249067249) (lf 7674701319752812838968) (lf 17249067249) (lf 17249067249))) (node (node (lf 1315073083908046852) (lf 1135001674701570078) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5302198343) (lf 936823494854443016) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 792727003643379754) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 12819243151) (lf 954868679756480552) (lf 12819243151) (lf 12819243151)) (node (lf 12249124504285802504260) (lf 140751649767472) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1974385) (lf 1062977066146562152) (lf 1974385) (lf 1974385)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 62126769446953) (lf 113257751363624) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071971074416656526) (lf 950373883738456132) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419363537) (lf 1153014974101405732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13624500363) (lf 116559776604244) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 7600959378354602573878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 6567833598545164107784) (lf 8120901705) (lf 8120901705)) (node (lf 8523849851) (lf 8781587021274110623786) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261056277933637640) (lf 112163273244748) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 11806208975238779568176) (lf 9298239987019668127816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 7674674275065304383502) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 8707800054874742849596) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241189) (lf 7822320294045380313118) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 116010289201200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930637) (lf 140749300826160) (lf 68727060930637) (lf 68727060930637)) (lf 3375433))) (node (node (node (lf 1122437) (lf 107215269134371) (lf 1122437) (lf 1122437)) (node (lf 1089971177395601554) (lf 1080963977670688822) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14027448521) (lf 7674485120582419595272) (lf 14027448521) (lf 14027448521)) (node (lf 9445818463007429755056) (lf 8560145024297365651492) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671480967) (lf 1080963977066709046) (lf 10671480967) (lf 10671480967)) (node (lf 4228358187) (lf 9372026953419035902006) (lf 4228358187) (lf 4228358187)) (node (lf 1728667) (lf 8707691939896383438856) (lf 1728667) (lf 1728667)) (node (lf 139105067245805) (lf 8781496952580097933360) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1548449) (lf 131954482544752) (lf 1548449) (lf 1548449)) (node (lf 141300197695649) (lf 9372026965513663807564) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274535) (lf 6936768486617095995412) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 1153049060707205182) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999369) (lf 954849990474891294) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 950356289538883622) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 1071957877122252856) (lf 139104127393965) (lf 139104127393965)) (lf 3473749))) (node (node (node (lf 9597689991) (lf 954870333990141982) (lf 9597689991) (lf 9597689991)) (node (lf 16443220133) (lf 109962706485320) (lf 16443220133) (lf 16443220133)) (node (lf 102762089264516544363790356) (lf 1071944681372106760) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250566740) (lf 6936768496512700645414) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10134659219) (lf 954868685058244672) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 9371864829330008408128) (lf 16980123837) (lf 16980123837)) (node (lf 14497218720) (lf 1153029265873731592) (lf 14497218720) (lf 14497218720)) (node (lf 141304358953199) (lf 1153051258790969392) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1319071) (lf 1080950779504033822) (lf 1319071) (lf 1319071)) (node (lf 97926681079912863791333380) (lf 1135039055815180400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 1044925284241702948) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457321) (lf 9003074085033454960744) (lf 3457321) (lf 3457321))) (node (node (lf 15906250925) (lf 139649520484392) (lf 15906250925) (lf 15906250925)) (node (lf 13893214411) (lf 1071972721200316458) (lf 13893214411) (lf 13893214411)) (node (lf 16175194347) (lf 1098982773421408318) (lf 16175194347) (lf 16175194347)) (lf 3178857))) (node (node (node (lf 4899282953) (lf 113260637044776) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669491) (lf 1135023665873649748) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038938879508502) (lf 6789149491433807593480) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986798647) (lf 6789194546121779052586) (lf 7986798647) (lf 7986798647))) (node (node (lf 253975) (lf 927851487487967304) (lf 253975) (lf 253975)) (node (lf 12953575607) (lf 7600977402648716738632) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 828750301896310798) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 1153029269094957112) (lf 17249050817) (lf 17249050817))) (node (node (lf 11611185285) (lf 7527091324072197799966) (lf 11611185285) (lf 11611185285)) (node (lf 5302181895) (lf 950340894765252622) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 855777398426681386) (lf 7181262891) (lf 7181262891)) (lf 3244349)) (node (node (lf 11476983951) (lf 1144019866924613672) (lf 11476983951) (lf 11476983951)) (node (lf 14027432133) (lf 1044951123972915250) (lf 14027432133) (lf 14027432133)) (node (lf 62129856913489) (lf 1099008062188847212) (lf 62129856913489) (lf 62129856913489)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 12953460909) (lf 1135023662652096552) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 1098994321514725456) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856689) (lf 8560081973902582349860) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1417349) (lf 11543707683) (lf 1417349) (lf 1417349)) (node (lf 4362543159) (lf 9371846809433940754486) (lf 4362543159) (lf 4362543159)) (node (lf 14564368585) (lf 8560081958509419560968) (lf 14564368585) (lf 14564368585)) (node (lf 16980599027) (lf 8781451916583824146480) (lf 16980599027) (lf 16980599027))) (node (node (lf 221203) (lf 1144026468625399884) (lf 221203) (lf 221203)) (node (lf 1441187618913452080) (lf 9372081006510169096264) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 7674701296663068655630) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 8781695117560772362300) (lf 3457297) (lf 3457297))) (node (node (lf 31338833174537) (lf 9371846796239801221150) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 103364831109180) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429788193594314408012) (lf 936846589766008882) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539273))) (node (node (node (lf 1220741) (lf 107213927727134) (lf 1220741) (lf 1220741)) (node (lf 16443187379) (lf 900825490133680192) (lf 16443187379) (lf 16443187379)) (node (lf 16174948557) (lf 738678308946083848) (lf 16174948557) (lf 16174948557)) (node (lf 16443662515) (lf 8781587017975575740452) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394254614662) (lf 1135007172595253302) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8254890027) (lf 7527172407557188288576) (lf 8254890027) (lf 8254890027)) (node (lf 137453047988378) (lf 7231970428395444469768) (lf 137453047988378) (lf 137453047988378)) (node (lf 1153060609606910140) (lf 7674728336952530599984) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10551960965571011592206) (lf 138551552344184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9445602264933595480224) (lf 954876378753957966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638257863) (lf 6936804515414115024916) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 8560226106682844512324) (lf 3522847) (lf 3522847))) (node (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 950373881725190182) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298226494919463764140) (lf 882808891795603516) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 107212987891742) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675520901268) (lf 954875282731991116) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 972894631594852500) (lf 6272631650169745866760) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980549861) (lf 1153019372282200102) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1080969471201927232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 9298086860234290741312) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877)) (node (lf 1153061709118619886) (lf 8707691962986127622194) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 319523) (lf 819749700785061918) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 950340894362599432) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 792724804620124198) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 1153055660595642472) (lf 3244331) (lf 3244331))) (node (node (lf 8707709976289488486564) (lf 954863182198259752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 950362887279837232) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 1062957274937262148) (lf 17114734831) (lf 17114734831)) (lf 3178861))) (node (node (node (lf 109960357789828) (lf 131948911853603) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 1144046258291196016) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 8560036922513145774088) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 1153019372550635562) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546515) (lf 1080973874818842696) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 9298077857433082495048) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 936836692953399310) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1153049060304551992) (lf 3187075) (lf 3187075))) (node (node (lf 10846928731713944436742) (lf 819742001653530654) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512007) (lf 950367283044712462) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 1071950180540858410) (lf 15906726091) (lf 15906726091)) (lf 3408193)) (node (node (lf 16040419471) (lf 1080973869248479272) (lf 16040419471) (lf 16040419471)) (node (lf 1695823) (lf 1062965522885083192) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 140753864228980) (lf 62129722695729) (lf 62129722695729)) (lf 3178869))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 1071961176731369638) (lf 954875276826345512) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 1062965523153518652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488242360368) (lf 7010510435711887654948) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5033517067) (lf 138549404860456) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 7527136373262611120182) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 6494019600652427411464) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466164312) (lf 8707709972986590625834) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 819742003734659206) (lf 1135017068199903304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325151) (lf 9298086864632337252424) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 140748226936846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 1153025970828460092) (lf 3293443) (lf 3293443))) (node (node (lf 12282290311) (lf 7600923336363444011038) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 950356288330924052) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 855780696961564720) (lf 16846250155) (lf 16846250155)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 138546787581992) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 1071986467847127148) (lf 7583965263) (lf 7583965263)) (node (lf 141303419314353) (lf 8560118002699601379364) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080497675) (lf 139651064365182) (lf 2080497675) (lf 2080497675)) (node (lf 4362543145) (lf 9371864823832450269238) (lf 4362543145) (lf 4362543145)) (node (lf 679963) (lf 8781451894593591590920) (lf 679963) (lf 679963)) (node (lf 2072701) (lf 8560118009296671146032) (lf 2072701) (lf 2072701))) (node (node (lf 10671579283) (lf 1135020368882270286) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744801) (lf 9371873843126332932172) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676933) (lf 1153051256509267982) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 1153051259596275772) (lf 3375385) (lf 3375385))) (node (node (lf 57727649128485) (lf 9298077834343338311710) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 17181179999) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 140749435043890) (lf 139104127639725) (lf 139104127639725)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 864777994370547742) (lf 13221798021) (lf 13221798021)) (node (lf 12685090981) (lf 105564659974208) (lf 12685090981) (lf 12685090981)) (node (lf 1728707) (lf 828750301493657608) (lf 1728707) (lf 1728707)) (node (lf 66528306159701) (lf 1153052357497307172) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 149538950201352) (lf 900825489529700416) (lf 149538950201352) (lf 149538950201352)) (node (lf 1548349) (lf 9298059838636526469184) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 1153024867827154952) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902398014) (lf 9002947953457562779696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014166282383) (lf 94568603516958) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 9372081009808703979598) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 747687708834709540) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1153051260133146692) (lf 3309861) (lf 3309861))) (node (node (lf 11611234469) (lf 100067101294632) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769480) (lf 950360687853895722) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574799) (lf 1098981673909780540) (lf 69826572574799) (lf 69826572574799)) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 1144001175226966046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638441930791) (lf 954876382243618894) (lf 34638441930791) (lf 34638441930791)) (node (lf 680007) (lf 7674584199774221926408) (lf 680007) (lf 680007)) (node (lf 8121147507) (lf 8560136018197622521894) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220755) (lf 1135014321366990912) (lf 1220755) (lf 1220755)) (node (lf 35738356211743) (lf 9371900858127027437632) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 1153049057083326472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002353) (lf 8707709980683172020280) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1400995) (lf 954857689606422558) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 828737104602660872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 936839992696242214) (lf 128108541542600) (lf 128108541542600)) (lf 3309875)) (node (node (lf 12819243175) (lf 900825483422728232) (lf 12819243175) (lf 12819243175)) (node (lf 12249052440094493458500) (lf 1062965522348212272) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 17114718439) (lf 1071971071261786192) (lf 17114718439) (lf 17114718439)) (lf 3342701)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176328683662) (lf 1144026463994478632) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405532717199) (lf 1044951124778221630) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363561) (lf 1153012775078117412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1663115) (lf 109962706837576) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 864791192066850870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 8707628889501600137224) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543862660726840) (lf 7674728333653995716650) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1261056275651919880) (lf 927853686511222860) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356260913) (lf 9298113886230101524552) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 7674638246268285353998) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 9002893916859104002108) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 9298023791147809767454) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 1062965520469164052) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722712141) (lf 1062946279820984368) (lf 62129722712141) (lf 62129722712141)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 918834391085056054) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 720654014831771656) (lf 7583965257) (lf 7583965257)) (node (lf 8892402629997261095088) (lf 8707709969688055742500) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671480971) (lf 900827140072210486) (lf 10671480971) (lf 10671480971)) (node (lf 12953526455) (lf 9371900852629469298742) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 7231952413996934955016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 7674692308155511570480) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1548443) (lf 1135023667417153620) (lf 1548443) (lf 1548443)) (node (lf 141300197728433) (lf 9371900864724097204300) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369543845) (lf 1062937482922655764) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 8707800055974254477374) (lf 3490073) (lf 3490073))) (node (node (lf 31339370061833) (lf 9298086841542593069086) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 936838888017231908) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091565) (lf 936849888300892216) (lf 139104396091565) (lf 139104396091565)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 918823944785068062) (lf 2617368583) (lf 2617368583)) (node (lf 16443187365) (lf 927851485944463432) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045589) (lf 936836692550746120) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 1153014974235623462) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 149538950479880) (lf 918841539252813888) (lf 149538950479880) (lf 149538950479880)) (node (lf 1581245) (lf 8855355995265201438784) (lf 1581245) (lf 1581245)) (node (lf 17248755873) (lf 1153025967338799112) (lf 17248755873) (lf 17248755873)) (node (lf 141304358985975) (lf 1153049059767681072) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 855771900802154638) (lf 918821190502776862) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 46734412161093) (lf 1135023662652391508) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 846766900637040676) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227943) (lf 8781713142954398154832) (lf 3227943) (lf 3227943))) (node (node (lf 11879686309) (lf 131952938975272) (lf 11879686309) (lf 11879686309)) (node (lf 7181279307) (lf 950373881993625642) (lf 7181279307) (lf 7181279307)) (node (lf 13503584176538450182222) (lf 1044939577892864062) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195235))) (node (node (node (lf 4899020805) (lf 107215269134376) (lf 4899020805) (lf 4899020805)) (node (lf 105015777091763) (lf 1144027566593523790) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 6272640657369000624136) (lf 974919) (lf 974919)) (node (lf 8523800691) (lf 8560226090190170095654) (lf 8523800691) (lf 8523800691))) (node (node (lf 1745045) (lf 1144021520621748288) (lf 1745045) (lf 1745045)) (node (lf 8523341879) (lf 1135012667536113728) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 765699907113009166) (lf 1876163) (lf 1876163)) (node (lf 17249067201) (lf 8560145035292481929272) (lf 17249067201) (lf 17249067201))) (node (node (lf 1315106069458231330) (lf 1144008873956327454) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6912811079) (lf 950373879711924232) (lf 6912811079) (lf 6912811079)) (node (lf 7449976939) (lf 801734202898137130) (lf 7449976939) (lf 7449976939)) (lf 3391803)) (node (node (lf 16040583345) (lf 1080969471201902632) (lf 16040583345) (lf 16040583345)) (node (lf 14027432139) (lf 950360688390766642) (lf 14027432139) (lf 14027432139)) (node (lf 62129856946281) (lf 1071984265401319528) (lf 62129856946281) (lf 62129856946281)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 7583703081) (lf 1135020364117164072) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416623758) (lf 1062965523690389572) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419363505) (lf 6789194542823244169252) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1417355) (lf 116561320181844) (lf 1417355) (lf 1417355)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729161) (lf 6789194527430081380360) (lf 729161) (lf 729161)) (node (lf 1024123) (lf 8707908131370195288106) (lf 1024123) (lf 1024123))) (node (node (lf 1261056277933621256) (lf 1135019267223158860) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1441187619047702584) (lf 9372026963314640552008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1153022669206519822) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 8781587031169715273788) (lf 3375377) (lf 3375377))) (node (node (lf 31339370061863) (lf 8855337962174994251806) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 116010423418930) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792429645) (lf 828760198708920370) (lf 68726792429645) (lf 68726792429645)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 89620801191966) (lf 10000343173) (lf 10000343173)) (node (lf 12685090995) (lf 100067101835318) (lf 12685090995) (lf 12685090995)) (node (lf 132505178595529) (lf 1152999579059339272) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 7674728330355460833316) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124955783) (lf 1080971125167358006) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228358171) (lf 1135007169977974838) (lf 4228358171) (lf 4228358171)) (node (lf 2056395) (lf 8781478916191355863048) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1153024870511509552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1548437) (lf 1135039060579942512) (lf 1548437) (lf 1548437)) (node (lf 141300197630113) (lf 1135019264605880396) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927719) (lf 7674638249566820237332) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 1153051259730493502) (lf 3440927) (lf 3440927))) (node (node (lf 89464347826477860678565896) (lf 9298113863140357341214) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668971721) (lf 950357389050527782) (lf 128107668971721) (lf 128107668971721)) (node (lf 9298240007368016167116) (lf 1098979474886524984) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490133))) (node (node (node (lf 10134560903) (lf 1080953531370700830) (lf 10134560903) (lf 10134560903)) (node (lf 16443023509) (lf 1135017068803883080) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 1098966279136378888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 7674638259462424887334) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 954870336271843392) (lf 12013707411) (lf 12013707411)) (node (lf 1548461) (lf 7822347334334842257472) (lf 1548461) (lf 1548461)) (node (lf 17181638816) (lf 8560226073697495678984) (lf 17181638816) (lf 17181638816)) (node (lf 141304358953151) (lf 1153052358302613552) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12953329823) (lf 86869471985694) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 1144046255204139120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 1062939682751217700) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522857) (lf 1153051262549065832) (lf 3522857) (lf 3522857))) (node (node (lf 12684992677) (lf 864791188308672552) (lf 12684992677) (lf 12684992677)) (node (lf 15772278987) (lf 1098994318964588586) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735783) (lf 140750240350270) (lf 140203907735783) (lf 140203907735783)) (lf 3211625))) (node (node (node (lf 4899282953) (lf 113262784528424) (lf 4899282953) (lf 4899282953)) (node (lf 105015777091751) (lf 1144030865128407124) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 6936723444023752441864) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 7674638261661448142890) (lf 17114783987) (lf 17114783987))) (node (node (lf 450583) (lf 954873083104755784) (lf 450583) (lf 450583)) (node (lf 106115691372703) (lf 7822338331533634011208) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 846764700405825550) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 8560226100085774745656) (lf 17248952513) (lf 17248952513))) (node (node (lf 15369347237) (lf 7600878300367170224158) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 950352989393338382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 936842191719497770) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3277117)) (node (node (lf 16040419495) (lf 918844280247222312) (lf 16040419495) (lf 16040419495)) (node (lf 15906513101) (lf 1062965522482430002) (lf 15906513101) (lf 15906513101)) (node (lf 62129856913457) (lf 140753327358060) (lf 62129856913457) (lf 62129856913457)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 16174686381) (lf 1144030862041055272) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 1062977069569114216) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347153) (lf 8707655926492527198244) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1679493) (lf 11544060024) (lf 1679493) (lf 1679493)) (node (lf 66524816023607) (lf 7822338321638029361206) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777865) (lf 1153018270757289992) (lf 1777865) (lf 1777865)) (node (lf 16980599019) (lf 1153019372953288752) (lf 16980599019) (lf 16980599019))) (node (node (lf 221195) (lf 954876383787122766) (lf 221195) (lf 221195)) (node (lf 106115691389105) (lf 7822347340931912024140) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 7674728318260832927758) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 9003056046445689634876) (lf 3490065) (lf 3490065))) (node (node (lf 57728185999399) (lf 7600977379558972555294) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 116011094507580) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590604) (lf 1044932980823097394) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375437))) (node (node (node (lf 1351813) (lf 819744752982736926) (lf 1351813) (lf 1351813)) (node (lf 12685041829) (lf 918839888643194944) (lf 12685041829) (lf 12685041829)) (node (lf 16174948553) (lf 747685508200841224) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 8707908128071660404772) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288457225) (lf 1135014320695902262) (lf 3288457225) (lf 3288457225)) (node (lf 4228276267) (lf 7600959383852160712768) (lf 4228276267) (lf 4228276267)) (node (lf 6241820749) (lf 7674692286165279014920) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703804) (lf 1153029268558086192) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399830) (lf 139648916504696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9445602263833815416992) (lf 1080977168320561230) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638257831) (lf 7674692292762348781588) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 8707800059272789360708) (lf 3178789) (lf 3178789))) (node (node (lf 15772000427) (lf 9372026940224896368670) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 1062965521677123622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9298240007367613317292) (lf 936852087324147772) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 1134996726899245086) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675118133396) (lf 1080976072298594380) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1098997070630109332) (lf 6493992579054663139336) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549845) (lf 6936804525309719674918) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9371873836529263165504) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1153035862943596552) (lf 876645) (lf 876645)) (node (lf 1153061709118619838) (lf 1153024870645727282) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 352291) (lf 864785697058848798) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 950352988990685192) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404873) (lf 801732003874881574) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326251) (lf 1153052362329145452) (lf 3326251) (lf 3326251))) (node (node (lf 11879669927) (lf 1080963973643681832) (lf 11879669927) (lf 11879669927)) (node (lf 59928551710789) (lf 950367285326413872) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194319) (lf 1071964474192019524) (lf 16175194319) (lf 16175194319)) (lf 3195245))) (node (node (node (lf 109960357789828) (lf 131948912074792) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 138550008840312) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 8707610875103090622472) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 7674674290458467172394) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 109959216431139) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 9371864833728054919240) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 1044923084010487822) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 8781713129760258621496) (lf 3219847) (lf 3219847))) (node (node (lf 10847144912192706764834) (lf 9297978755151535980574) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 1098994317085540366) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 140748898172970) (lf 15906726059) (lf 15906726059)) (lf 3440961)) (node (node (lf 12819161231) (lf 109959216431144) (lf 12819161231) (lf 12819161231)) (node (lf 61028331806735) (lf 1098994319904112696) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722499121) (lf 6272640672762163413028) (lf 62129722499121) (lf 62129722499121)) (lf 3228021))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 1071953479747289230) (lf 1080976068271767592) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644899552838074382) (lf 1098994320172548156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 7674593222366639472676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171595) (lf 138551552344104) (lf 1171595) (lf 1171595)) (node (lf 135801968418983) (lf 7600923349557583544374) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 6789167505832317108232) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164280) (lf 1153024870108856362) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825377289) (lf 1135017070347386952) (lf 3825377289) (lf 3825377289)) (node (lf 1144019871287656606) (lf 9371873840927309676616) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315726437) (lf 7674584203072756809742) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 7674728343549600366652) (lf 3318163) (lf 3318163))) (node (node (lf 15503646887) (lf 7822284265248361283614) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 950362885400789012) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 882802294725836848) (lf 15772246187) (lf 15772246187)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691405331) (lf 139646433427496) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 1099008065611399276) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789224625) (lf 1153022670682914852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5301723147) (lf 864791194952532022) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023593) (lf 927841586850152502) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007691) (lf 9002812823478508863496) (lf 1007691) (lf 1007691)) (node (lf 68727329366077) (lf 8707691961886615994416) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10671579275) (lf 1144027568137027662) (lf 10671579275) (lf 10671579275)) (node (lf 106115557171361) (lf 8855392030659290234956) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676901) (lf 1153052356020912142) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 1153052359107919932) (lf 3408153) (lf 3408153))) (node (node (lf 31338833158153) (lf 9371864810638310735902) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 950352990869733412) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 846777895753318456) (lf 139104396091621) (lf 139104396091621)) (lf 3440975))) (node (node (node (lf 1105927) (lf 878307491057238046) (lf 1105927) (lf 1105927)) (node (lf 12685090965) (lf 1135012670757371968) (lf 12685090965) (lf 12685090965)) (node (lf 1990867) (lf 846764700003172360) (lf 1990867) (lf 1990867)) (node (lf 68727597867093) (lf 1153055656032239652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225023082331226120) (lf 900825483422752832) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 8389140541) (lf 9371846814931498893376) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 7674701293364533772296) (lf 778271) (lf 778271)) (node (lf 14093884496544365527102) (lf 1153035865627951152) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 720663361889681550) (lf 819741997224230942) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630403) (lf 1080980466855444564) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 765702107344224292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 1153055658179723332) (lf 3326245) (lf 3326245))) (node (node (lf 130303739125925) (lf 105564659515432) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 950362886877184042) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438324303) (lf 140750106132540) (lf 69826438324303) (lf 69826438324303)) (lf 3318163))) (node (node (node (lf 1122313) (lf 1144021518340046878) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 1080977171810222158) (lf 34638307680295) (lf 34638307680295)) (node (lf 974931) (lf 8560027915313891016712) (lf 974931) (lf 974931)) (node (lf 8523817079) (lf 8707709970787567370278) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408787) (lf 1144019866924613667) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956087) (lf 1080969471739166784) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 1153051256106614792) (lf 1892581) (lf 1892581)) (node (lf 17249067261) (lf 8781496956978144444472) (lf 17249067261) (lf 17249067261))) (node (node (lf 1466531) (lf 1080958479173025822) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 950362884595482632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957033582792) (lf 1044926383753330726) (lf 131957033582792) (lf 131957033582792)) (lf 3359031)) (node (node (lf 11879637135) (lf 918839882200645672) (lf 11879637135) (lf 11879637135)) (node (lf 12249124497688531386436) (lf 1071972721602969648) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 1098992669026058320) (lf 17114718415) (lf 17114718415)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 954876376337989672) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656582) (lf 1062965523287736382) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192074449) (lf 7674611236765148987428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476787339) (lf 109964250415176) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 8781415865796572561416) (lf 8120901717) (lf 8120901717)) (node (lf 13872496542763149099064) (lf 8560226092389193351210) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1261056277933637652) (lf 1080976071694614604) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 35738356228145) (lf 9371900862525073948744) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 1153018271159943182) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 1153029269363392572) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 9371810767442782191646) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1098994317488193556) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 1071953479075741744) (lf 68726792478797) (lf 68726792478797)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 927841590339813430) (lf 16308953267) (lf 16308953267)) (node (lf 14027448525) (lf 6789041405042750504968) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107209818288) (lf 1153024869706203172) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113810124955787) (lf 918841538581725238) (lf 113810124955787) (lf 113810124955787)) (node (lf 12886417590) (lf 1080963974181027894) (lf 12886417590) (lf 12886417590)) (node (lf 1728715) (lf 7674674271766769500168) (lf 1728715) (lf 1728715)) (node (lf 141304224768245) (lf 8560136023695180660784) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1319061) (lf 1144030866671910996) (lf 1319061) (lf 1319061)) (node (lf 106115288670369) (lf 1080976068808933452) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 8781587032269226901566) (lf 3522841) (lf 3522841))) (node (node (lf 57728186064937) (lf 9371873817837565493278) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 950373881590972452) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057627309) (lf 1044936279357980728) (lf 132507057627309) (lf 132507057627309)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 918841536971112478) (lf 2617434119) (lf 2617434119)) (node (lf 16443187349) (lf 954873083708735560) (lf 16443187349) (lf 16443187349)) (node (lf 64327135043605) (lf 1044923083607834632) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 6567833615037838524454) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 927847087293972544) (lf 1204243) (lf 1204243)) (node (lf 16980123837) (lf 918839885153534016) (lf 16980123837) (lf 16980123837)) (node (lf 17248690337) (lf 7674728314962298044424) (lf 17248690337) (lf 17248690337)) (node (lf 141304358985967) (lf 8781713125362212110384) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 855771350710796430) (lf 927828389891735582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 1144030862041350228) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 855774099891798052) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 1153055658985029712) (lf 3309863) (lf 3309863))) (node (node (lf 130304007577765) (lf 11543707688) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 1044951123436044330) (lf 5167996939) (lf 5167996939)) (node (lf 140203907735787) (lf 1062953976402378814) (lf 140203907735787) (lf 140203907735787)) (lf 3309923))) (node (node (node (lf 335881) (lf 109964249595944) (lf 335881) (lf 335881)) (node (lf 101717107957927) (lf 1080980470345105492) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 6494001586253917896712) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 8781695105466144456742) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 918844288233209928) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 1144019866925072448) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 792721504877281294) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 8707718987882426777656) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773348921001831055364) (lf 7084369466302363254814) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528711) (lf 936823495659749384) (lf 4899528711) (lf 4899528711)) (node (lf 7315742763) (lf 828755800662409258) (lf 7315742763) (lf 7315742763)) (lf 3506491)) (node (node (lf 16040468623) (lf 105561169854504) (lf 16040468623) (lf 16040468623)) (node (lf 130305886871749) (lf 950367285460631602) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 140753058922600) (lf 62129856946257) (lf 62129856946257)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 7583834161) (lf 1080980466318344232) (lf 7583834161) (lf 7583834161)) (node (lf 1071970524325265550) (lf 1098994320709419076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419347177) (lf 6936768495413189017636) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1679499) (lf 131952939393136) (lf 1679499) (lf 1679499)) (node (lf 1515577) (lf 8855337975369133785142) (lf 1515577) (lf 1515577)) (node (lf 991321) (lf 6936768480020026228744) (lf 991321) (lf 991321)) (node (lf 1040507) (lf 1153049059365027882) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 1135019269370642508) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 1135017065582624840) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 7674692289463813898254) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 1153035866433257532) (lf 3408145) (lf 3408145))) (node (node (lf 26940786663433) (lf 900806794946347038) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 101165807853624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13429788193594314408036) (lf 846774597218435122) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 107212987236382) (lf 11074084997) (lf 11074084997)) (node (lf 12416606373) (lf 1135007173199233078) (lf 12416606373) (lf 12416606373)) (node (lf 16174948559) (lf 6789068426640514777096) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 8560226089090658467876) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 100066497855542) (lf 13892706439) (lf 13892706439)) (node (lf 4094058539) (lf 1144014369366933558) (lf 4094058539) (lf 4094058539)) (node (lf 1663131) (lf 9002839845076273135624) (lf 1663131) (lf 1663131)) (node (lf 141304224653501) (lf 7674701315354766327856) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103364831690900) (lf 1144046257687216240) (lf 103364831690900) (lf 103364831690900)) (node (lf 7121298999747529801888) (lf 1144026463994839116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040927463) (lf 1153018271562596372) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 1153052359242137662) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 9371900839435329765406) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 950362886608748582) (lf 119311039013001) (lf 119311039013001)) (node (lf 9298240007368016167084) (lf 140749837697080) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 1080971123556745246) (lf 11208302727) (lf 11208302727)) (node (lf 846777896962130068) (lf 1144024268058640456) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 134704470204565) (lf 140748226887688) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 8560081975002093977638) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 1080969471201902627) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 8855365002464456196160) (lf 16980091053) (lf 16980091053)) (node (lf 17181573280) (lf 8707800026287440527368) (lf 17181573280) (lf 17181573280)) (node (lf 141304358887615) (lf 1153055656837546032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1581217) (lf 1134993975837786142) (lf 1581217) (lf 1581217)) (node (lf 97926681115943859833552900) (lf 9372081028500401651824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820840) (lf 140748495519780) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 9003083092232709718120) (lf 3162411) (lf 3162411))) (node (node (lf 15906218149) (lf 900819985864507432) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 140751649718314) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 936856485370658884) (lf 16175194343) (lf 16175194343)) (lf 3342697))) (node (node (node (lf 9195012228) (lf 116559171977256) (lf 9195012228) (lf 9195012228)) (node (lf 105015777091735) (lf 131952939040880) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 7010510420318724866056) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 1153018273038991402) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563219) (lf 954873085252239432) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117047) (lf 8855355999663247949896) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 855771899660582926) (lf 1892515) (lf 1892515)) (node (lf 1157564759124345024) (lf 8707800052675719594040) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1026915284114751620) (lf 7822239229252087496734) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 950357387439915022) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 1044928582776586282) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 12819193999) (lf 927851479636181032) (lf 12819193999) (lf 12819193999)) (node (lf 15906480325) (lf 1098994319501459506) (lf 15906480325) (lf 15906480325)) (node (lf 62129856716849) (lf 1099009161700474990) (lf 62129856716849) (lf 62129856716849)) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 16174817457) (lf 131949449314344) (lf 16174817457) (lf 16174817457)) (node (lf 5436465229) (lf 1071984268823871592) (lf 5436465229) (lf 5436465229)) (node (lf 141303419347121) (lf 1153018272636338212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1679533) (lf 11543707715) (lf 1679533) (lf 1679533)) (node (lf 3825655849) (lf 8855355989767643299894) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 6789203534629336137736) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 6936804530807277813808) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302683) (lf 1080977171206242382) (lf 1302683) (lf 1302683)) (node (lf 106115691389089) (lf 8855365009061525962828) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241477) (lf 8560226076996030562318) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 1153049060572987452) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241161) (lf 7822338308443889827870) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 104464342736958) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314358860) (lf 1062947379332612146) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3391821))) (node (node (node (lf 1613957) (lf 878301993499017246) (lf 1613957) (lf 1613957)) (node (lf 12013838485) (lf 927847087897952320) (lf 12013838485) (lf 12013838485)) (node (lf 1080978823360118984) (lf 765699906710355976) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16846315699) (lf 8781695104366632828964) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435940873) (lf 1144014371850010678) (lf 5435940873) (lf 5435940873)) (node (lf 3422904347) (lf 7822320312737077985344) (lf 3422904347) (lf 3422904347)) (node (lf 8389369941) (lf 8560136001704948105224) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609204256956) (lf 8560226095687728234544) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10551960982613777399822) (lf 139651063988344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1597507) (lf 9298239990318203011150) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 7674701299961603538964) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 1153035866970128452) (lf 3195173) (lf 3195173))) (node (node (lf 1053936882281627786) (lf 1134993975838441502) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 1098994318696153126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 1044938478381236284) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 1135014319085289502) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675520786580) (lf 112161729740876) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1098995421161226388) (lf 6789140484234552836104) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 7674674288259443916838) (lf 16443547861) (lf 16443547861))) (node (node (lf 5704425491) (lf 105564055994432) (lf 5704425491) (lf 5704425491)) (node (lf 4362592311) (lf 8855392024062220468288) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 8707908112678497615880) (lf 876647) (lf 876647)) (node (lf 1153061709118554302) (lf 1153025970157371442) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 417827) (lf 900814494077878302) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 950356287525617672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789388489) (lf 828753601639153702) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178801) (lf 1153055660864077932) (lf 3178801) (lf 3178801))) (node (node (lf 12819243179) (lf 100063611633704) (lf 12819243179) (lf 12819243179)) (node (lf 59928820162629) (lf 936845485086998576) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485263) (lf 140750643003460) (lf 140203773485263) (lf 140203773485263)) (lf 3244397))) (node (node (node (lf 13422895238) (lf 131954482479144) (lf 13422895238) (lf 13422895238)) (node (lf 105015642841255) (lf 139649520484472) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635)) (node (lf 1144050111280365750) (lf 8707691958588081111082) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10671546503) (lf 109962102505544) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 7822347338732888768584) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1062937482520002574) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 1153051259327840312) (lf 3227907) (lf 3227907))) (node (node (lf 10847144904496058220550) (lf 9371765731446508404766) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 140751649488910) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 801737501433020464) (lf 16846282987) (lf 16846282987)) (lf 3473729)) (node (node (lf 16040583335) (lf 1135017065582231592) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465414) (lf 950367286131720252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 6494001601647080685604) (lf 62129454063665) (lf 62129454063665)) (lf 3277173))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 1071961176731369614) (lf 112158239719464) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967755) (lf 140751649865788) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107241) (lf 8560036937906308562980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 139648916504616) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004269683425430) (lf 7674611221371986198536) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13872496543863466033208) (lf 7674701312056231444522) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972860937) (lf 1144024267454660680) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 8855392028460266979400) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1153014972625010702) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 8560172059089269456956) (lf 3326211) (lf 3326211))) (node (node (lf 15503515783) (lf 8855301933377975222302) (lf 15503515783) (lf 15503515783)) (node (lf 57729259986953) (lf 950373880517230612) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 936845490254381104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 7717969971) (lf 1144052852273938472) (lf 7717969971) (lf 7717969971)) (node (lf 5436448841) (lf 140753327775852) (lf 5436448841) (lf 5436448841)) (node (lf 141303419117745) (lf 7674692301558441803812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080497671) (lf 878307492667850806) (lf 2080497671) (lf 2080497671)) (node (lf 8120705081) (lf 8855392018564662329398) (lf 8120705081) (lf 8120705081)) (node (lf 614427) (lf 6936804508817045258248) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 8781478938181588418608) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319067) (lf 1080980471888609364) (lf 1319067) (lf 1319067)) (node (lf 141300197728441) (lf 954875279242330188) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 792721505279934484) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 1153055657642852412) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999397) (lf 7822347315643144585246) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013061) (lf 950356289404665892) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507057823917) (lf 855785095008075832) (lf 132507057823917) (lf 132507057823917)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 900809546275553310) (lf 1006706695) (lf 1006706695)) (node (lf 16443220153) (lf 1144019870012129344) (lf 16443220153) (lf 16443220153)) (node (lf 1728659) (lf 855771899257929736) (lf 1728659) (lf 1728659)) (node (lf 66528306045013) (lf 6494019617145101828134) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 149538950479886) (lf 900827140743299136) (lf 149538950479886) (lf 149538950479886)) (node (lf 173731159212093) (lf 7600977398250670227520) (lf 173731159212093) (lf 173731159212093)) (node (lf 17248755921) (lf 8560145008904202862600) (lf 17248755921) (lf 17248755921)) (node (lf 14093884494345342271550) (lf 8707908134668730171440) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 855771900802187414) (lf 864777994169024542) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 792723705108496420) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 8707908152260916215888) (lf 3162407) (lf 3162407))) (node (node (lf 12684992683) (lf 109962706092072) (lf 12684992683) (lf 12684992683)) (node (lf 1663051) (lf 950363986388828202) (lf 1663051) (lf 1663051)) (node (lf 13503584177088541573222) (lf 882809991307231294) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3514795))) (node (node (node (lf 73735) (lf 107214597963816) (lf 73735) (lf 73735)) (node (lf 93696104730989123407855638) (lf 113261241368654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679959) (lf 8781388844198808289288) (lf 679959) (lf 679959)) (node (lf 8121147495) (lf 7674701309857208188966) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220741) (lf 1144019869408149568) (lf 1220741) (lf 1220741)) (node (lf 69823350956063) (lf 9298239982621621616704) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 1153055654153191432) (lf 1925349) (lf 1925349)) (node (lf 141304359002305) (lf 1153024871048380472) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351717) (lf 94568604172318) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 950367282642059272) (lf 1630279) (lf 1630279)) (node (lf 131957033566408) (lf 140748629737510) (lf 131957033566408) (lf 131957033566408)) (lf 3408183)) (node (node (lf 16040468647) (lf 927847081589604392) (lf 16040468647) (lf 16040468647)) (node (lf 12249124504285802504266) (lf 1098994319367241776) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9372026984762366017742) (lf 140751448309840) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211631)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 4362477609) (lf 1080977167783411752) (lf 4362477609) (lf 4362477609)) (node (lf 936862535504150670) (lf 1071972722542493758) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074417) (lf 8560054952304818077732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624270987) (lf 113262785298510) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 9371810780636921724982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729173) (lf 1153014972222357512) (lf 729173) (lf 729173)) (node (lf 2056315) (lf 8707800044979138199594) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832359645192) (lf 1080976073842098252) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 35738222010417) (lf 1080973869785677896) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 6936804512115580141582) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 8560226102284798001212) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 7600959365160463040542) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 116009886548010) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722662989) (lf 1098975076840013872) (lf 62129722662989) (lf 62129722662989)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 954863188104085558) (lf 16308920467) (lf 16308920467)) (node (lf 132505178595533) (lf 6936615357632695353352) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464106941382832) (lf 7674701308757696561188) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13892706443) (lf 927848737836482614) (lf 13892706443) (lf 13892706443)) (node (lf 4228358195) (lf 9298239977124063477814) (lf 4228358195) (lf 4228358195)) (node (lf 2056403) (lf 8560117987306438590472) (lf 2056403) (lf 2056403)) (node (lf 141304224768237) (lf 8707709976285125509168) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12684894357) (lf 131952335061104) (lf 12684894357) (lf 12684894357)) (node (lf 141300197695665) (lf 9298239989218691383372) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449944167) (lf 7674611227969055965204) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 1153035866567475262) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128457) (lf 8855392005370522796062) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 950352991003951142) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590573) (lf 1062950677867495480) (lf 139104127590573) (lf 139104127590573)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 927848736225869854) (lf 4765048839) (lf 4765048839)) (node (lf 12684927125) (lf 1080973873275338824) (lf 12684927125) (lf 12684927125)) (node (lf 102762974726248130400632900) (lf 1062937482117349384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798484) (lf 6789194543922755797030) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422724115) (lf 927848738507571264) (lf 3422724115) (lf 3422724115)) (node (lf 12953559213) (lf 9298077853035035983936) (lf 12953559213) (lf 12953559213)) (node (lf 17181638864) (lf 8560172030501967134728) (lf 17181638864) (lf 17181638864)) (node (lf 141304358985919) (lf 9003074054247129382960) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12953329823) (lf 954849988058611742) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128261) (lf 9372081013107238862932) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642281) (lf 936838893184614436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 8781713156148537688168) (lf 3326247) (lf 3326247))) (node (node (lf 12685025453) (lf 138550008840232) (lf 12685025453) (lf 12685025453)) (node (lf 7181295691) (lf 1062965521945559082) (lf 7181295691) (lf 7181295691)) (node (lf 132507192090831) (lf 1071961175657136190) (lf 132507192090831) (lf 132507192090831)) (lf 3342691))) (node (node (node (lf 598025) (lf 112163272884264) (lf 598025) (lf 598025)) (node (lf 101717107957911) (lf 116559776251988) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 6567788562548890320904) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 1153049059096592422) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 927851485340483656) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 9372081002112122585152) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 801728704132038670) (lf 1925351) (lf 1925351)) (node (lf 141304224686273) (lf 1153025970560024632) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1315106069256880132) (lf 7379517371482252951582) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6912860231) (lf 1098994316682887176) (lf 6912860231) (lf 6912860231)) (node (lf 7449960491) (lf 846770199171924010) (lf 7449960491) (lf 7449960491)) (lf 3195197)) (node (node (lf 12819194023) (lf 1135012667535654952) (lf 12819194023) (lf 12819194023)) (node (lf 15906480331) (lf 950373882530496562) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946225) (lf 1071986464424575084) (lf 62129856946225) (lf 62129856946225)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1369155863667154984) (lf 116556286296104) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1712209) (lf 1071972723750453328) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 7674638258362913259556) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758734475) (lf 131954482970736) (lf 13758734475) (lf 13758734475)) (node (lf 35737953558569) (lf 900819989085880374) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777877) (lf 7674638242969750470664) (lf 1777877) (lf 1777877)) (node (lf 17114833147) (lf 7674647272159237783600) (lf 17114833147) (lf 17114833147))) (node (node (lf 253979) (lf 1144026466477916236) (lf 253979) (lf 253979)) (node (lf 1441187619047669808) (lf 1144024264971583560) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 8707709957593427836942) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 8707908141265799938108) (lf 3440913) (lf 3440913))) (node (node (lf 57727649128487) (lf 9298059819944828796958) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 116010826072120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429734148749317144652) (lf 855781796473192498) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 94568940027934) (lf 13221568645) (lf 13221568645)) (node (lf 12416606357) (lf 1144014372453990454) (lf 12416606357) (lf 12416606357)) (node (lf 14027432137) (lf 7674512142180183867400) (lf 14027432137) (lf 14027432137)) (node (lf 16846332147) (lf 8707800041680603316260) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892837519) (lf 107214598504502) (lf 13892837519) (lf 13892837519)) (node (lf 4093992987) (lf 9372080996614564446262) (lf 4093992987) (lf 4093992987)) (node (lf 2056347) (lf 1153022668803866632) (lf 2056347) (lf 2056347)) (node (lf 1153060609606975676) (lf 1153025970023153712) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1302559) (lf 1144046259834699888) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 9372081008709192351820) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577798375) (lf 7674647256766074994708) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 1153055657777070142) (lf 3490079) (lf 3490079))) (node (node (lf 1342130965958639626) (lf 1080950780041494558) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107132035209) (lf 950367284655325222) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368015970476) (lf 855787294031331388) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 89620801847326) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675520901284) (lf 927853684967718988) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1098997070630109380) (lf 6125057697579801018376) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443662549) (lf 1153018272770555942) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 1080969474624847936) (lf 12013756563) (lf 12013756563)) (node (lf 2072765) (lf 927847084408291392) (lf 2072765) (lf 2072765)) (node (lf 140751985574048) (lf 8781587002582412951560) (lf 140751985574048) (lf 140751985574048)) (node (lf 140204578889967) (lf 7674674294856513683506) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 303139) (lf 1144001175226744862) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 1144052852273938552) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807456308923179341512744) (lf 765703206855852070) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195179) (lf 1153052362060709992) (lf 3195179) (lf 3195179))) (node (node (lf 15906349229) (lf 918834384642424872) (lf 15906349229) (lf 15906349229)) (node (lf 8634004080183119200394) (lf 950357389721616432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735759) (lf 1044942876427747396) (lf 140203907735759) (lf 140203907735759)) (lf 3457387))) (node (node (node (lf 109960357789828) (lf 116561319460904) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802505339063) (lf 1135039059036438640) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 7674593206973476683784) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 7674647268860702900266) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 1080973872671359048) (lf 3691241495) (lf 3691241495)) (node (lf 12953575583) (lf 918844283200045128) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 882793497424855054) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8781587028970692018232) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 8855256897381701435422) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 950362884998135822) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 1062942981286101034) (lf 16846266603) (lf 16846266603)) (lf 3375425)) (node (node (lf 16040583339) (lf 954873077803057192) (lf 16040583339) (lf 16040583339)) (node (lf 1062963875027697860) (lf 950362887816708152) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722695761) (lf 140753461575790) (lf 62129722695761) (lf 62129722695761)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 132504104607917) (lf 1135039055815114792) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 1099005866588143720) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 6936804524210208047140) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112161729888388) (lf 13087637624) (lf 112161729888388) (lf 112161729888388)) (node (lf 66524279136297) (lf 918834387595395126) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 7674647250169005228040) (lf 680011) (lf 680011)) (node (lf 17114816747) (lf 7010591507102250238000) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269907) (lf 1080977173353726030) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 927853681478058060) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 1153035863346249742) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 8781713131959281877052) (lf 3277077) (lf 3277077))) (node (node (lf 31339370061861) (lf 8855355976573503766558) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 116011631378500) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 1071954578587369522) (lf 139104396091627) (lf 139104396091627)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 864777994168983582) (lf 11074183301) (lf 11074183301)) (node (lf 16443138213) (lf 954868685662224448) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 792721504474628104) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 1153049058962374692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5436219407) (lf 1144021519950659638) (lf 5436219407) (lf 5436219407)) (node (lf 11585104751533025017882) (lf 8855337980866691924032) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 8389369933) (lf 8707709954294892953608) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 8707800048277673082928) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 1144052854756982908) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 1135020364117508174) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7674728321559367811092) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 9003056050843736145988) (lf 3227941) (lf 3227941))) (node (node (lf 97318390292645) (lf 1144001175227400222) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 950356289807319082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574827) (lf 1062952876890751036) (lf 69826572574827) (lf 69826572574827)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 1144001175226703902) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 1135019267827138636) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 6936714436824497684488) (lf 974937) (lf 974937)) (node (lf 1135041812513980628) (lf 8560118003799113007142) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704425477) (lf 107215269593152) (lf 5704425477) (lf 5704425477)) (node (lf 4362592287) (lf 954868682172563520) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 8781695088973470040072) (lf 942183) (lf 942183)) (node (lf 1153061708850118846) (lf 8707908135768241799218) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1351843) (lf 918828892587393054) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 950357387037261832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080992019110461640) (lf 846768000148668454) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211569)) (node (node (lf 11879669903) (lf 1135007169977434152) (lf 11879669903) (lf 11879669903)) (node (lf 59929625468997) (lf 950373882396278832) (lf 59929625468997) (lf 59929625468997)) (node (lf 17114718443) (lf 1044949473497514064) (lf 17114718443) (lf 17114718443)) (lf 3260781))) (node (node (node (lf 13422895236) (lf 10939727912) (lf 13422895236) (lf 13422895236)) (node (lf 105015642841239) (lf 1144052855360962684) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 9002758780282980319240) (lf 1728663) (lf 1728663)) (node (lf 66528440295481) (lf 1153022671085568042) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282224791) (lf 109959216431171) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 8855365006862502707272) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 1071944681774759950) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 1153052358839484472) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120682653817520134) (lf 7379562407478526738462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 950350790772703252) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 828759099197292592) (lf 16040943819) (lf 16040943819)) (lf 3506497)) (node (node (lf 16040386703) (lf 1144024264971190312) (lf 16040386703) (lf 16040386703)) (node (lf 100948774286038799349235726) (lf 950373883201585212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225344864161882050265136) (lf 6789149506826970382372) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p29889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae415882b7198a1f8c02686a319b61384325ccd70ae314cc2b78fe089c30c7c3e886d50de901360418c6302ae00ac0b487410fd21ff428a8b6d16d23f340db84dd09c215c40bd817d0c96193c02686690896099c255876710321efa7e6c08318c614540ab800502fa137c298864f19a6113428c8ccd007a1f223f1c08318c614540ab8cd50d4a15b43f18fee8ee3020c6318157197600ac0b4873f10021f7428a87710b0215ec7e68fee8ee332ec0418c6302ae325c01581690e7e20043b887dd0a2a02240de81c919aa1a947f781f7198a0c2c1634fef99aa335c0458fed8ad616527f5c5e90b653fa61588cba9fcf17a42b04fe58932121a030c06103113e2e0208f8a9fc717e410b4fe182b61d1c3aa817d1fbf00140db47e3836e02043f14fdd856233127ecc7590e963eb27ebc56f19ad3f363528cd48def1bdc00547ff8ff6012c66287ff02f93ef640087709f7705640bd817d04ca012c66281f518611ffe29987fe8ff70564131817b02f214cc0258cd703f230c2095c08902563ebc0de87df8b0612e23e4c449089a33343b0c3430e5b0fd41b240838076020a387c8110ec11bee088823b8e1e1cb2041c6fb19b2020c656823b0c661f2211dc083195a08ec3e4c235193d08ee3ef86fb19b23f3465d8cd50d4a143411d8c9702ba0ad41578c87198a1fec28f852b19a633342fc833f0f921ffe0fb8cd68ff73f3465d82b5190e057c0e181748e0b193c07087050ffd1f7e0418cad1f9a32ec0af852502ea071411a8fbb190d1f262b5852f0b2a138c3ec88110f911dce29d85608e230174243470186860d9237fc7df0e021dcc16346f98f121fa43fe40839f9a32ec01d8fd70386321c0418fbd186d020e7e68cbb00763f5c0ea86fb19b2335435281730a1a070c643856d02b62db45b486ff089211342258ccd06860d941ec859b0fb21be43aa81b7056e0ae4041808109561ef4388871301851bfe11d8c971f9a32ec187803b1fae075437d8cd919aa1a940b9850d0386321c2b68fd9032631dc7ee85950fba1bfc3fd82a90ca13f767e68cbb0476022c1588fdb83fa33127ecc6fb19b23f3465d8cd50d4a14342b6823b192e3f642f485f901163ee46694fd98b2a085c7e987da9faf08ec64b8fcd19760c3c37d8cd902be05d428f852519a633542fc81ad0d4a272c4e289cf0dde18c27e6c6fb19b208ec64b815f048632b401d81d302ea147c66981ad0d02273237dc6fb03863f327e9c8130ebd3f362948fcb82be3f2a37dc2510df632ea7e1ccd70fc7080461847098e121f8a7e0c8110e8d3ee629a85608fa3182466d474b8dfe1d2a3e7c4e30e121f3a3b7c5b30c9b15dc2bc84b88aab1d1c408875c847715547e185550ad20ac415d8c9f047632ea2b4c1db190d15562aa8cd90c9a1dbc662855519b20abc2b4476f8aaa33641288cbb03ba1bee643823f1f7519361288cba8ad308fc64f455598ee072c0af85550ad23f3466945698396193464f8fb9195a098c662823b19760564298819b0ede1a8c3528cd519b6149430e85b50ad215ec64381e9186202047d687490df61d5c0db476f8c9a327c11d8fb9195a1a042838fc1186e066c298876f0ab20e047e986510ff61bfc3b887d09fab0d0c021852b06c11f467dc87d09fa711242268ccd0ff30d0c021852b06c51dbe7dc864d193e1f4c37d876f04761f4665d82c7053232b22aacc771f8230dc0e58fb9195a3edc666833f0a2600b42268fd119a61a04298819b0ff219443518fd30e8e1be43c287d106aa15541ec85e90b2216dc66a4fd3995a066c298872182b205ea382c7050e411fe60cd853102b21fe437c874702f53f460e58fcf82be3f3628f8fcb807605d27e4c4ef0ac13f1e40887548c9b05647e08c3703963ee465680cf0c66098411487610df21e143fc8fb7199a0cfc289802d089a19341a986810702334c66d8fc58c4615927e1c1e319893f060968c4a9f7f126422d4fbd847a3eee15a8c9e8f0f20043c34fb9846a090c64f8cbb056a0abc64381dd19893ede0af80430a5605d27dac7dd1f67200439f4fb18a2200ac0b74faf8b0a02440de45bb892e13420ebc1d70b6f16dc27385ba9f5b056c025817c9f571c4c58ec8250e5d2bd658e8fab15ea107457f4fab8852108c5784b1d8856109c2108b1c9f530124298817c9f4f27342a88a509f4b287c50e864514293e8e169817101ce09727d0c6390a36197a7cfc3171f3b201c404877a9f33132c26486d909661032386cf99129226542a789928e17202c406870b0e1a1e5c395839708da043a7cdc7f30f2d3e667cc89530a9a25427ccc5510aa626da2b3c6210acb159c27285649f2f110424b84869f2b065c0c58c649f2710b41e8840e9f2304740a24e1b9c360f7470b4f8f875a0e742434f8d8afa179a1e2c12500490efe1e28475077d3e2e1a184550a4e0d922bec57f0afa12e27c4c11f024200927c3c8190f593e161e483e288d311bc23486c29f0710c47c0c37508253dfe1ba8431081d3df621b84ce9ef731b4649819b19313de6262849501e20a9c09f8f7782223dd639788250e453dce26281170d2a04f47b8c6c31edf1cdc3e3882c9edb15b42ca4f6b8a5e15bc2e44f698b4616bc2814f67892a0a843434f658be217b478b4f63823a051a7b0c0f70275022e66b8cd50bde325a043c087011612e27afc15702d9) (ReplayFast.packedGroup 6 0xbec7b14ffb8d3e1a742814fbd8e6e3ef418a4ff98882116a7fbc0f70ffd3fd622084569fe70b5c35b4ff19eea04327f7c0f10ffd3fb6181807f8bb21b7a03ec07d001a01fa7f4c3030db53f7e3bb8fde9fc308542ec89ca9fbf0b1418a4fdd8bbe178c2814fdb80de0e4a7ebc5d90db1174e34982c50d5117362e685d30a051d1e26187469f870bcc07f81468e8f1cbc41187468eab123c21f87549f7b1f1c3bf47678ece1eb27ddc825104533662d486b899af130c33782e50d85331606d8134993f130c33782ef0d85325e03a83c0990f1b0c63bc82318c720943bb8312986f0dd41e14b6b9032205a3ffc4c505be045c09d47fb87321f8e3d687af90321e4a3c5c8090f5d1dce26186910a861b0c40b87679032209a3aac453021a1eb440c87248e8f04ec23786c28e7f1a4c354472d8152032235ac7c70e6d193e189864b8e5e15c641287768ad30b8c14d8da68a871a44354416d805e05b20ebc49908b1073e1ab8458838f0a9c24a811082f7150c2a0848682df19e436d406182c2150c03041338dc61b7a095c80d01171f1c39540838e1e1cea026c5190ac1009e28d85608007009c6628003193e0aec6438163055e32ec0e38b6b0255009e013804d190d009e013808318c607740f78c97031631da026c0270106318c0ab804d10021d643278c97031631dc0fe81fb1fd10136026873f0006327c0418c6302ae05bc0158c37056a04cc65d404d804e000c64f808318c6145466c82b51976022c64b819f0099022e013808318c6078c63b818d009b091c65640278106318c0ab804d18ee07bc0fe81fb190e335c6188fe70eb2200439f8026809b0134643808318c6009c3ab873b18622044100864a809b000c64f81f719ae14cc7dd8fed0e8d000e0418c6302ae013465681cf192e067c2b4873b10221d1c0018c77011633140bd8c8703ea1ffc618417b811633140018c770ad21cec408804d195a020c63181cf192e067c2b887571f85022e0018c770ad21cec40887550e8e0134656808318c6073c64b819f02ae098c3fd817b02f2321c26e8fde8007000c66285690e7620443aa808318c6055c0f781fd03f63fa46434003839e325c0268cad061a020c631819f0ad21cec39e87431022204c3e287550ebe1e2c10b808b190e075c61881ff0005075e2b4873b10221d546258767026232ea045c1cf02ca07cc04580098af602240e481bc800717a464b808318c6055c66b808b0ade0ac42f981b71976334c66d8003001214ec28c86b50abe075c1c083d907ea333428b83508ad30134656808318c6073c64b819f004d073e0e781dd190e15a40418c6303c607a47f08c768c9f07ac7eb808318c6055c0f48fda8ad3073c0268cad0106318c0c681e318ed0ca67de873e839f33140e7832919763f742b44329809a32b40418c63031a31dc0d38cd30e5a1dcc66a428582ca18ec142864f0311073e66287e3190e0ac465d81cf009a32b46258329138a0a9c4e64fed90221cec0134fdd98960ccc66d47e3804e1cec40887470fc515a60268cad039e0c240418c63138a0634158856918ed1dce30c85190ee51cb60418c63009a32b40ab818d18ee079461881db190e15b404081b70eb2200439f8fb10e593f6e7d78c308fc701343f18cac839f073c7ed81c1190d3f6e0268cad0106318c7ee8fdb18ed3f7665d81e31fb93fa666b8c311fcf15bc7d740278106318c0ab80269fb706347ed81e91fc330c43abc04b02ae1d5c0be84d909ba05ac3ef8fae8eaf055c3a387491022204c39d875702d6136c7d74fdb998a073c7f4402782d613840b4851119b2009c66a4fd380b2121a7e6c47508ee3e627d7c081036d1f8e0418c6303b6077463b8cc5031a1fea3efcfc70e751f263e2878a87df3f0439d436582ae05ba06bc3ef097101360418c630472336428a8237186e00ac1198cbb009a05940ab816f0e7620443a387e301ae08c412f826b04da331463b82b1190e02245b4858103be335c61885330096060206bc08318c6055c28a802b02de1d043f4871f02ca033406b80e1003a2dac3e48365190d1f260e08b691f5e1f7a1b2c44d199a020c63181570a2a00ac0b7873f10021f741b2851d0a46334c66a86a50ffa0ac466b81eb19890d962268ccd0892008c008808318c614541b287c907b23354352859b8ada166a5b6c5370a052da60e081bc8ffb17ac7f647e3809a08b466d832f05591f461bc8024809b05940418c6302ae2dac64b804d0316068c63b8cd304da14ec0c4801700be08c411b823909d218ec61b8cd9005614540b787430ac61f141c08f8f0f1633343b8c33f089a0d4a327c0170461013664b804d04da05943fe87e3002e016c1188c31046613a465d864f0e7620443aa8767190e07bc3e88cc51fce1dc23fecc97009a020c63181570a7e14ec66b8cd30fa208cc2f9850b190e05ac65d87710e76331440881fb0eaa30c43b3c0810ecd1f8e026826d02ca06223e8ccd3192e01340f981ef19ae33142f9823319761dc6327830b0e7a3f4c10b47678106318c0ab81b70ade0ac47ed8cd6809b0134408873b0c9d1cb60998c368c9f020c63184e104723362013c5210106318c013802f0056333461b834308aa1cb2270c1570a2a05aa026cc77052a088c0b2808318c6055c3a38755046e08cc11c8c371976336401581690e7e20043ee8771190e)) (q (ReplayFast.packedGroup 6 0xe562a98394a08b110407590448b3f167c63150a78b4a196435e50a586ea121a1d2c3a5090d428e2268be6a14310dc268509f8b8628f484ec43109a1426640f87a18f8e1e823d7c7b3103d115e1b48f8507261ebc3ce4395888201cc24a82a9213211bc23581110e521cac3f987c70f2e20341ca868d0692190422b509b8fe611ac3cb8396928703c44a15099888212541548553212e1a2c236880b101a1fcc3e387970e560e54084834901b6116284bc495055201cc2a99095822204ac3455093885a0fda829c4c520a5424680181108ae315c418b508f81b63fe2397c4610e5d42363bb83148d371a6c34c8502a11712dc35d479590121e52393c72710121dec18950758bb641d2820c4c320813f5e37186971fad410634a9040a1131bb426950878d16200c842c8250986208c3615083904a208c804c6952011420622384869f33175c7cc429f853e41fe334868aa0fb151c344507b8aa601c41a5839882df0c040b750798606051a83bc1130f2141d605b8f8088a310fc2285031898a40c2397c4c5062e1ddc3bd882510121cbc403813b08de1a2a839c54f0aa6293a838c369072d41be0898712a0db181440388090fdd1e8e20b84c5206e10d421c906d147228f451d879101520da41e488250f4541b681b843514723dec51e470380161f14381506b81e20432834c06d02213d8626282ef1ec1419e0d88c68a0cb10fc06d8452a0c73e6c39449cf8d16170c4e7880a8f671f1c3d9471d8f061c72830c13300fa417e0368c9a98fb0424801871698cf337c633819118f91e8e3d183fe822720943d1410982261184084505d8dda40da7f0d0030ef5073e22081ce9ef7154c248807106d210841cb49d18f020c624e7c6030fe31fcc3f849cd8a9e1a2a4e5c777062d271e72a81b11ef527162198f8092871a4c33290108e6f0a9c82d464f898a193a1c3c68705170a2c40b4133938e05541c3873713a219e44e389cd138a05444a182df01e20a9c3ff872f104a1ddc1898317058a3f8410a89cf13960bfc099505b85be03c4189864b0ffd41662f28f82a0a32dac3bc4737938e055439b501185da3dc62618f708e6f273433284c3138e271434a82e10d8620b43e3873702a240427ffc9c90d0d321e2618c8681db03b47ff504b8a9a0e5a4e3c9c70596271c1c3904b20a2274482bc6eb20ab0aac19b5051a0a2273c34989c7070e40744a18117098a273433282ed0d8620b43e3873720a703c409d5051938e0e1c80e89430de203c4828904d13a20bb46e95051938e0e1c80e8943022e13144e682db05ea04ec4e887370cca1a543e3882d0d853efe25e8fbea09f04ac343428b90322012144c289090a0a2a7dfc6910cca10fc24686451f7d404e80986829ee33dc409d504d8cf24122825c9c705e20e1a824c6e7205d411e21f864508a5411632d845a938f27344e2904512860a9c07882df0ffe1cbc4128777138e273c803c2c50625271e4e68495208a250c07889c5054e1ffc39788250e460444803849b00de271a803d045128603c44e287ff0e6e1f1c41682df098a27348119006a08b405c1c350418cca0b8464350318276192c18b50298ae20c52803c9d10cca40a27dfc4530f5a1ecc40c87c7100a209c40f86830d8217ac35349c99f0e20122b4c6650ee50e1e2b482cb0ad205541c349c388823efa1c3c9c3070e250c07b84c50ad2272409a8115200e40c482089d09393270c4e682a1092a19a406d89c9021a04ac7b343878ad2053c1c389d11ffb3ff4375904388f2134a3b5c8190ed540f621f834b089d1d964128764870f0e1c4e78691023a27344e18669026a27247b38803104a208c80449c9870e273c4e6864501d627221c3c56902aa0e1a2efc5df18c50e1e2b489cd138619a481386f1207a122424d8ba31742250c4e380f705420ba408b8f610e5e1ccc412880910061c8c3dc868b070e0442820c56913860ba417c8dd2a00f270c17781151ec21cdc34a9006a07f0214012503d8ad240ee813900188f20bdc7b14ff79f76200a3dbc8250f6e11c2631c6730cee140a2b4c9c3139a271414d856902a2250c80089cf05c6318c7fb5001938627142b48151128640044e189c50ad205444a182e3055a273414d86691dde3fdc39788250eee200c1898f670586190435b8697060940e62548c9ea06f10ec802c49b099d15a64e189cd138a0a6c8028943055a15a46da90370dd20c12631c72f058a318a800c6e5200140164e189cd138a0a6c08e82ad01e612546da90370dd21bb44e889cf05ca1a448028cc4a06f27144e58221042a35fa3c0c7830f0133163bb8723062604341618cc4a06b0b5c09a503390561e9e3f987a6a0631bac37889d11ede273a817c6970db540b60378110a05701bc65b4f6f898a0bbc7b74387870e11c2814c6950d85409e37884d2a04b15342c88f16a0471b94269502189221534345501f82a2405a80ec11d1f85406e0378002a03301bc625501781fe0bf47b1501585e20cda809c46b072d40467f78942a01f1a4464f500d8872133a805c06f02154026261866f05d61b0a7b7c6911ede3d82803c7c7105a327a802c8251046335a39cc7830e711da64048768a0072024393474786261a543a3500193a21a547fb8f6f9ede327a7ffc0e50049193e327813a8e8f1ddc41281170e8d31de1728c7719ad15c62b888229ffb) (ReplayFast.packedGroup 6 0x45660c18024a1d303c433790e8a2af199434346e78dce1a5c16886b6a2ab14842ba8502a2a70be436d515180da4534154880d229f022c088514d8552153c346514b815229aa8a4c0a90271451e3c38350a28b0d943c6c78d0e89450e75d844d1a6917762f085dd0a0545062918360824b049405681449e870d2c7a1513f8152418289ec4bb1f0a4074227513b8f4220b24e4c9c90d0544e634987b8a26f19bc3838828a26b0df405a8f92a267149c1ae51318e72203a897c7c30d0d44b624083c2a2570dd420650f38f861e541c845a58b2243cc1f0459f8b4a167a894c3c90f71449e01e835ea24b02a409e5123829a02ae05580b10049422e81a82d7211544867c4813480e301c42a99012a23f154c099511d880602ec301511b8cde3ea288cc52b0e01445e6ef8d630322353a88ac2551f420972889c2e9022e28f2888c5c3221f100c200846d094e04e2886c3490c823fd2855c6e52155442e18081468ff70d2c25d87fb08a13ffe7ff8452a21300f41b051078f5e1a9a882c3fd20661b02881d0030fc944062428146a1ff10ec87ec49b09a143ee07f82fd028d43e61b480a90fca43de3ca8396a1eb0f9c879c4a50d4d43c61268247026943be1a480db08b143b62368110a1d719e418086e09fd31a5c7f450e9822e2da2873c05100ed439634890db8cca436a871c6db0db20b6c2de813f080243863d38734a0cb190483250df8b120fa286ec46f0d0d436e2e186c0a1b3151c1e050d789660fdc01e8362a1ab19d4116863ea1a7129436050d189521b0a81cc087013d3d8658e8fbb20723d82822c4972089433e37286970cf20bfc36d47d78cca1f5a866c497099d173e28183d30b9e10323e2c7c50fa5432e34890c98cca1b02863cc9f1fee28ea862d075025641fa3f1c23b105d08ae1cc87e3089d03ee07d822a8fcb1ccc3d287e4a18741d40958a3aa1832c7485fc2ed217b045c82950b98062027c00a8076a16b1a54858c6650d85423e320908e881715f420583d6a0ff0a8483f50a18932411284fc2d70d7541ee04a8024a0eb03cc1508110a0c30da41ff504f806e0d7a826c54d20251fa608087e8a0971c0429185270d7540763cf87b0a02303ac32f4fe786d2412a7d8c0f900493ebe3328fa98d221b0a7ccc5910c013e5623c8f909efb0194085422b845603627bdc52706c13dce385868a9ee327242274f6787a210325b4c69505d23dc2523c4a707fd29162858f5e928711747ea825c904b1a5c36e44e38e06138a041c08302b9206628e836087230e4434148138a9a0e621c8c46b0721204634b86d890130f241fe480780820d82400c51d06b91ff6019803708b11fce02b84868fd70ddc28147e981f600923f2c4c121691c2e249870a8fb7045c4a1479789161e5a3ebc2ed1ee505b628b816c8fab14143fe47cd82c62da23e5c1591f5d1f1e0ca8f948f0706747d4422982ae3ec209ec4c5027905e60ac817882bb0574114417d82b205f20c0c159030106de0ad81b686a30cfc1a84353867e0d4a1aac33f06a905ae0ab816a87ff13041ff4453887e114a227c43f089d1b0e26186c2828313140a04139898a04e209fc4c5027d1b1626186c48d83130c36046c989861b22202c4c10809100e260840287fb13041fe4401898210020b4c15702d11d4e3c187528e371f1c38d46fd90021bf23dec8130f791cf6409873c8f8b204c3ed45738fe615ca3cfc7f30f3d1c663f987188ea31fcc3a8470790121c1a3e1c809100d1e3e40c878e8f3b20643ce47b9904a1ee23bac7750fd51f063ba87d48f1b1dd43c643738f8a0dca38fc7e90e3d1bde40886f68f7f20443f245738fae15ca271c7cd09c51ef63e584e289571f0c25547bb8f8212aa3dcc7bd09551e3e3df84aa88e31eec23847078f7211c21b9c78f06e5002e383800a8dfb1bf40054a438cca290634a8117202128fe298817f82b205fa51ec0f70277131409d46c789861b1a51dc6691ecd1506219907483af11040eb42858a820a1251cc15b1fcd0d761a1835c86c70d0c1b1463f888a18fa06cc44701b105d60af8174831305840c4445d8882117222cc44108b10f5e1a383d686bf0d0c1af436186860d820dec163037908c60b2823092b7126c8504823829e40723d6c2f5209900260b180088f47126c7be4797884e41ea395c13314860aa451d806d148201f43958c550e560aa40368a41147205444ad80f10f46425c2678cdb0cc2199423a8421148e3e6451e472b855201b45208a390aa6125437686e9148a291c26186650d221a2c40188051016203441288190fe61f1c41187970e561b047bd90b90b7a28f421a84d10b7611d451f840d087e12f432284b50f59290624a849b20ba40dc21d8a450dd213448588a47217219948274a3b948604cc520854f14760884036821320c2326c765849b076e133a51dca43026629042a782a9044201b41098a3b00fa159464c4a3b892a126c85f8807101a20243e387ef0e5642e485084d11476105c30286030b22427c85e50b982a242e408850bf8d1a1a2c8588665217b29143728a46a177003c05c50b981e2256a85bc34b072542d609c84a707fd42ce7fb8686a163191451f845b8882116a857c03100e942b628d865f102f13c42b047ad8f5a205c22980db026a0b0c39f445b8c8203ac22d50ab8d2e05ba854d0a70b3e1ae22e6c6550b99))) (q (q (ReplayFast.packedGroup 6 0x11dc7f4528b85c20b149455043a086052a948c0eb02694a3e2ed8f80a51b199434a85c322094a2e33284bb0c8a1dca84ec49b21394a262c88964a50f1904941528588ea1342941c497250303ac7fc527f89863eec3db84a12161464625d919081a303f40688024a4fb0b74170897ca393068c8e451dd8cca47728d7c4bf235d33663768cd8a0d31254834519b8916466a861c4952185453624a914ca18b125486247fb89161fea344c4950d11484e28d8fb8a3f3069c909507f8a1647e283ac49520fd0dce24a907486830d041b951f78a6a47da885c0ff221505b60ab816ca4f72c748294fbf89863efa93cc49708b13ff60a98ffca4d31a5417090b08edb170c1fe86c4857f0afc3b6876b0d6a209c93451d9882610441be91d89fcb1fc4302440b88823f92047c4b9011e102a1c3c665070e150a93bc25d04aa18e432f46898cd20a843445275868649ce0758458a4e30b148d7526f85f241227a8c54f1ea149b62c886451eb949ae413913b96d61a9a883c41b2275424e1a1834721253d1e24b8ff49c13223c45185c3112d31b6164833a98cf31b4633819d03523822736c6a1097139562458491125138f632291069c0f3d1c75e85ef1e91337e25b86b898db337c736818f1c791f1e6368e550f8e381c0d08c78a4d3045c17686c324cf11bc09d512585da44928bec343068e45f2932c69724c70d1c221811d097149862d582d50d7939566368c991c32063c72a525f91960d2c46947cd81121f3292ec2a723c1441e25e910708a53e662148f98a4b743a43ed8a32a4b31ce441786c4a30712548c1907ea3fb47f412b4761807a175629187608ba317542e88502a4af27b44f4864513dd49562c38502a4a700bc7af478382b21e0a1f7c3ef1ebd47ce01d91f2a4a3068c099524f8a3e48c601a8174830f06ec0dc818724620622925c53b2495493629f8188a49718540265249876e01e2923c3b100f9061e27981870049491602a8074a48701540288204a2b306e48ac52418376076291fc2e913191f7e51c87df06c948f629d923b80aa062291cc56d036d42560789094a46f15ac2cb43fb87f63daa91ac05100e948ce1f79220a463006c281522f928e0bb44f8522d85be0b844ab522b8092487a914c081036d489e024817ea44b0e3c2ab51c98a1617cc29791c902d5488e2f9852f0aad4886025921f8a6605f290ec5e92419486e04280b8a43303c409c52178f821d3a90ac7df036d484e0d181a91925484612b845504a9483e1d58fd4a41b15d42d9520b8762147401b8362a1e712442a690f2a41300dc28e83b106c1481e6f78d8d0bf237aa8edc66523b5480e118825aa093412423b9202a40b48147118e0703323192902d205031a069463c5205995e063c72f520382aa409a900c3810abd37f629185270d7931b663681a3032e06bc62b4c6d9bfa06a40c88c6c9bfb37f462d5073989a35940c78d509f4f04cc8398fa714e947fe12e91fd81a608c28fdc44d142d47e60c8816aa3ef181c02651f58d2e1ae264bc5470036004c1a18c96a3e714940ba4c9790fa22042a68c9710d93a2615a8e88a3e310b42674dfd833a37f28f7c49709a547b629b867ca3d70bdc0a782d1067147a623b8fec815b02cc0568024a3cf02ec68151e5814203bc0a245e398c6140c2f186d8a11f1f0c801908ea3c71cd43d38733098a478a1ccc4950a9a01bc08890630731478e05483690e0e127c1ff51e1892a04328c5c49522b5423e24a908f1475443625f910c87fb12941fe508fa11e0432886c6910b22125c2dd841707924394413879d16d60f8488686a6a2770f242e183e722761b02192c3252315477e7b486b8a3bb1a448edc6871fee1b028ecc3d50049475e2098411090612d40a641cf8932073a8eac57907ad474e24c83c2a3a3036401251cf807200f422c43c5a37e052c0a480fd0789473663186dea2eb3d8c8df811d08f203f40a48459010a00f401246dd885245d22efc6db0bbe1b728e5cf5f2393155c3e08744a38f35f46c082b51ad147162858f5f23870fbc0be51bd829e46f28e0c78d06a146fe07c8f62a37b0b448ddc11d026946e62d886b8a36f0f2420051b58b561ae2897d12f0e653ec607e8fb0a36701bc08451b18062439a8d7c5910d261aaa26bc49b0876135a8d6c34b1bb946ae3758df8a353047c1eb84b8a34f45bc0a04ff185f20ce251ec0f71fe228f28d2c6691ffd468e3348665156d46860788ff120a5467e25d845287430ecc1d08486a33b14e429b8486a3334664207519b884a1fea8ccc2010819465e25d83e7203a114a194c16b058f0ca4163519581e604328c9c6651ffd46461a584508f5f1ebc2a150b38d2242cc361518f869644f28c6c43509a9462e19384d29fff123432284bd1ffd462621c84d48f9f1f3c3a251878936134a8c2ca3b23073fdc8045181871a37721adc35b01d2075a86bd1650775336682e84390b52435c66c517f8b7a18a28bec5a907ed45ee3228686a2f33dd4889517796d61cc2046c00f00ed019e046802480171f3c033800aa2eb16441f3517382aa1caa8b8c61f099d18be21a85db0c5d45be8708402a2db1a44863516b94e629bc8b4c0f1148541a61549068885f10bc208516780aa42ba2e6c5cd0db1459601b8700a2c714a432f51618152100a8afca4f0bae292a8aec6452185456e037854d2189) (ReplayFast.packedGroup 6 0xb2c09a812107b2097401d86db0dd63b6419d46db82aa0b2c2c8825d00760f64351821d0db6096409a84b125d2072c19a8daf1a560aa403e807500ae4c6c24d827ea5d309742c88fcb1b5e1a04695924f1bd149ae348926aa51f1bac6f94fcb8b2237c273ec155064a39f414a82cb026a045425b82ab1f961bac269847722a53f2e10e8e3b0f9939f61908155064a08741658135022a39f47e590c78dd64baa7e5c4c50d2609740e58a791dbf0bb476f4e7d9cfa05541658135022a087419d83350dd60b6c349825904460a041548db30c8a1a9415f8b489dbf29e49478a6c9cfb0554165813502420f6412e803b1cfa3b660e5809e9cfb0f64351821d02aa0b2c12e86db06761bac6f88e3b8c8a1f6c5a446db83aa16da190c155064a087425f86a307b2190498882cb026a045425b8321052a0aac85686db0b2237cc197831f02aa0ce43758cdd0a9e37a266ed309172b19a433289e08db70a540aa87cd0dd6134c23b8ff106361b6a3e6c495098a1a4c3dc8687100a4b6455390c716911ee633492e88643055419286a305960f6410e93110f7242b47499277172a139c2c887cd064237ca3e6c15505961f342c8813502420f6473e8219013e00c4099854f1c76069466e4e7d9dda3b8c1588e7c9d2714a40e58fca972b055435182cb026a047c93b825509d208c4178815505961ee410e83370dd608645ca4d2b9a5604146274b958fb629e23dcc1550d460b2c09a811f07b20874988833b066a1bac3dc8591215a2e5411f8529007605d40e18ed905e24c6c2a78edf1e2e0ad4749531b85421f6c4f04b958d464c6a3dcc1550d460b2c19d86eb026a04541ec9317043a4c4414082a906761bac1408693097e36bc26280f120d236a45ca872307b61ee298dd27704aa13a41788230a63307342db53178a4e4c5601e8700a623452c98052d78a9e3d4a192c3d902aa125c8f785bb1ff249e437584170c820d2429392d7064a0cbc09a91cf221204841d583a9013e4c4408f8641043a0f64349930f0b120aac228865703b2058c98981870f8d4c4e4ed90e914414b5e24b8ff924f20d2432081550b76105c10e83d9059604d48e781150242027c68192d726231644349930ea5af0b6c17880f102761ccc80192ff25ad4c3e25f83e921321a9a140c7db144109fe140827f090d11461258450a4d749ac7d7530d83a216da985d1770d4d4c2624a86932549496e290852308b9452e27484f70b65340e10c8334843b055437990ff092a0b2c983807d1a06055437991ef059604d408a90ff043a087c19c82db05f249ec4018a3b20ea19145b4855321d22c3210ec1550de60b2c09a84b709a611dc8a9815505960f6409a8121013e00ec00686f323de0aac14a811f022a43fc8a5864104b608c427484f10ac606245b4821d0f8d2da632280f70cd22da450d514b8cd21a1c401880b1f763e6c807813314aa1e5c5394d038de60b2c0aa8135096e04848f78115260e340c10f833905b60aac17c80f1098a04ec39886930fb64b645554d03826e055437982ab07b2134c23b918d013e003405c91531a0604dc92d914aa60f087419d5139898a44e2982d075021e06741344a3d85de28f2952d2a50d0d4c0e044809e88a3270c22853018a42197a97fc2a10cd21f0c3b48a3b04ce19041118258a5fb0df420a52fb884e0da496352f980fa33427b8c55309760d2c7b852f7856239fa97ac0b500492c2e0378b0aa51f4b644138fae886710cc94752f38b42140a978c11f01f545661788334840f08248ac8206a5df087419c52ed852a4bae17c833692870b5c4a152e98cca2ac2973c2cb0269034608e8f630292021406852e59ed21caa971c2d30e554b861a58f3ca5bf015403c52d996d63e1c25f848d0c8a113c96c89cea5bb12e42be85e507ad4b6e03789f8a5b30f6c35352d781e241a44ed44519faa11721e6c15f04a90db61e3840e86d7114406f80dd139e1c1c22783cb079a0db41b5864725ab190c271494381d6196c4a152d3963a42f2890c09905a64482968c28b0d094b3e0788a40a59b0b1482d4ee9a0a20c5261bc49b086230da6d3cda7099a3ba2397c11705be1cbc96052cb841e04ca964c7bd0fcd4b1e1e480a9027243841ff506da0da1a2a962d2bf1da14b0e9578d7e9dc33b846d24c9f858a46bc82883188c9f0b9c32784a9190d178e16986e50d2e1ae47f985a30b5e19542f14a3d81e6043451e872309523eec64f4ec39daa363c2668ec2a583045c16f9030a57f362c2668ebe9b7f4ac46df52bd8cca0b9c18b90310eee12a484252bba16212a482952b98b1e162c3de52b785c215c493452b59b024ace75984cd1d554ac679184cd1e214abe75084cd1d514ab616f80f1217a3dd40e352ab892e49ca954c495054e1a2a84ac49521293b8677084cd1dcd4a9e6d38da5056235b28a5d14b12d540be372902ea54b0a2c35352a387920da49464ed99dc639f415a8ed898472f8c60d85f3184546a600e844723513dc62468f70a543079c0f186e0a53f139c2778562a4fb0b7c93e529d87860ef494dc51d0e01273e21f84bb0f1d1a3633289ce8d0b1a1422f868c8ff710942a687faa5333eec93452978cca4a562e186c7206646da7b8cf710d1944e608b91389c7b123471e483d84ba095431c8230907720ec41e8024a527216c42e8024a1bf437c8454fe989a6)) (q (ReplayFast.packedGroup 6 0xd1c736461f89d613cc2af44f589da13d42b044a5894a0f8a195c4c5022e1a4c96c409f813e0cac0aa861f204e1bc424d807d24de3fda30fc61f02aa1e5c8c385e900fa15947f8854f1bd91e5e3e680f10c3e0554375832f0f2e126c2688a43144e153c154806d1b5a0edc62147978bd20f6489385651686199459e879713fa153c1548dac967b28641548cf08f9b05543e6918720251f36078861f02aa1bac59e8da9093613445218a270426153c03687cd1b1136a614a85e907b201f42b2912716861994678879713fa084c0368c3e99e328645858b4f8a9e42525a1cb4f0f2e2c6259ec6eb0c3e055459e849b213a134420b82cb066a0b6c5a182a9144e38f45094b3d8dd6187c0aa83d90596449c19a8b3d13fa10a410982a925852d0e0aa916916852d56021911896870b6c0788b4301524b0c678813f16aa08043998db10f8617cc83a4b3d81e22cf41a58da90542290c5aac2f1156d2cf68b48b4e8f2f15341a58dd68c3f2d540aa879705a2409c378849b00fa187c80792db18a9187e26a861f0d721a5c7fb479781e22d541068155208e2d1c50f806d20d21ca47cd87190f2e2c4424d909d09a22cf420b872ca08f055437990ff202701f48078ff096ab05545aa82d1204e1bc424d833900fa0be47fbd1691fee403e0368c549fef3f944ff4b559f9245a45aa4ff193fa3f960378c549f931bac0aa82cb1fe13e960398ce296ab05545aa8a271ef71bcc87f806d1ee701f462a44e39bfa0d721b5c69505da42c441388291f0e0daa06ec0dd09c53d460aa82d10de20cea79bc4e71f913c063438803163a3eec86890529dfb01b484a4ef7876e159276fc11f04613b3e3b3919e9d4b47fc12b432ba50e0caa6f8c4e709d21a82520c45d1386496c88447cd876e30fa195c09f092e0cac0aa91ef204e1bac37987cd052a0aac8d1849501e21a1c4018b1d22a2290488989e093ef125c4eccff91ef649e2195c3d913b203ac0aa91ef0656125c2208135239e12dc10c903893b303ac4fb849702aa409c8f786eb0de61f344ec82cf066a04d416d8df09c7b02a494b4df1822a49ec401914d1476277a4ecc0f113b137461d587fd06c12aae09484b893ef0554165915893b3290c53f47cda2d22d5218ec7cd1e6e0c746fc47cd86620c7c6e8449d8bde3bda1f4c37908150f961f2849d07d11ee651d91312225087623b8479051d027e04f87cd0f720554322821d0b2217a406d89f71be20a541558aab0dd6134c8c384890aca4b5c4ec4df18b22055416585e91be21bac75291870ac937c61658df10432191471e49f782aa191410e85e901b61a8c1ec85b71d9e0a5412482ab15561bac26991870912159403e89d90a9e38fc67181a104323b2a4ecc9f722b62762555caab05da3b7a555c64514362aac77dc06d0a9e4312767c21d0bd20f6435185b7059e452c0aa864101b63b3c375833b066e4c6417a91fc9d9f17a41ec86a30b6e0b3c10c8df182aa191419a82db1be23b3c7d78ef5905a1ad485f4df19be23b7e7d78829200612548354df18c8a37c421492c29db33fdc810481d9fca207271ec7db14e520661d488189bb3060c1494db38c0a1fc439447cd813e1ee46ec8155235612fc10e85910f9a36cc6ec8155043a164406d8df9065e363c71e8df18426286a6d9cdd902aa08742c88df1043a376416580db1db21bac6d94ed982aa37e26d9c5e907b21a8c2db81550b2212fc68182db24d636cc71e8ecf8552286a6ecc155043a17a435183d91f164c4485682531bb13a963759187066e3bf47a982f50a9a153c15089d49bb3164406d8dd91aa637a42a6854f064238f63498e3c9c8b12348234e3b9d4a3bec2fa8ef493f3148c2bc85b28f7303ac04f46db892215342129012864300bc28b83530f921d0c7af428189de16ca10ec0db097e1a8c0aa80eb043a0a541408495064219147d282ab154e19a436d86eb09aa461c20b8e3b160d1b6e33480f11692403c17788290db61f0c3b4930486430874075832105020a540aa80db07b2092415587b90dd6461c7228565224e3d647a2807d19ce06a41c689f89cfb31548f38d909c77154c0398f728503055437990ff01d601f414086451a573154192c06f00da27da140c6f302aa0c846fc421d81d60c840aa86a3043a0b3c5b482810dd6461c19b82f51bf219147d28aa7160e03c43349096850303ac0aa821d059e2da471d821d06420c941548155059e0a045b4c6f3043e0cea10ec0eb0642055410e82cb16d21bac19b82f5146234ac1508f0096d303ac10e8b689a571914536432582aa36ca190c1550596093486380eb049a0b2c320815506420c945b447b98f723ffc5a4916d154d0c96192821922b20aa49894325864a337610c915896d313143498a79022e3b7a3e6c2ed24d51b6e39187251f763e1c7d7904716910c9608b87cc8643093410ec2cb02aa1bcc98341218c6e1a8204fc4bf0d460f6410e832502aa0c8473e8591059604d408f86db0556027c090928f07b21a8c10e8155059604d408f86db055612fc2c8809f02422da40aa8df3065e1f6c3228a1b0426362a5b4c2951eba337419782131d9d04868a581d52405027e0aa86a30b6e4a3c35185b705560a540aa81350242047c08a809f001a00ec018825b046213a42788561031237cc695832f0c8a1f1c5b489d89a573d4466e46db82aa) (ReplayFast.packedGroup 6 0x247e21383c9227d24762a6907484df09bc24348e9892e3fe2472c49b06ea10c41de47d1868a1f4246cd00305b63c02452c42701951fae37691b48fcf1e745b590f48ca74a7401e83bc8b9b1c4c06345cb8d36194a095cced099a342a038c12b054e03c4960821501e204ac3ff87330f861cc43ce92ad00ca0a9c960905b0586290c08b8071092a172c24d905d041e030451086e50d2e133c7f986b90862190432c86550b121a1c34283e50cc211ac2a383490db24b1c1e08575123a247c3f545cb82560a9c07887ff0e661f0c95692c120b60b0c521811700e2125410780c100de27fc37286971fe61904343866108d61b64963915f1b524b6a271c43106ea126c86b8c368657148c28c83ba825701c4078811702560a8416b904506561b9434b86b70d72195427185cb0936133c20b8431219e2a1445288a7079202a4871867725c9172e37286970d6e19041508429092a433c5408a870a9a01bc1a584bb0455138e16b86e50d2e1adc32a86590d72138c2e683c901524bec20e90e30b9619e482e8a888b9b1a5c56a88cd119e3fc2271c5d71512236c46b867921a10cae09582a901e2290c4f8412b822e01c4078849506561b9434b8ff30c8217343dc812b0936133c20b843109c602a4963813908d644ba095c495025645444f145cd8dca1a5c7f9864105ae1ae407884950f721734088806f0b9641748678a888b9b1254391823b163a203c85e868705b6198481745cb918e230c2e68abe89c7433c542432b822e01c4078849505ae41141958a4315c610a425d84e3079202a4963813908d61cc439987350f3a1f0c80187a70d161a1c8f091b7089a17ac1f044e381e2290c57188e911ca138c4f8842901e2290c24a906922a2084c0368db30e52191c32190950b161fc433387bd0c061f9c2e544e38a9e27c2195c0f1065641745218ae88657045c07883d906561bb42718a4315c62b14585834b084e37742648f3c91ab1e4c3ce90de8657235446c8ae915ba0cac55f4b0ba0ba1bb456284cf25f610d456d407180e23f3485282a701e21ffc96092ad0e621ccc3ce8f870f86400c8f08b0b22b308541078a1ea29b08545885119842a287a585c0db022e0f6486385d722322c2c25d914d089a01bc0608f851605453625d80f1092a1a1c227846b06962c0c06092c6a233431c71ed2ab092e38f488450a59f9a01c482cc2a701e24b045218a27841e289a7e6cb4300e136ce834854f1b653c063bd8316986719e417f86e0951b0a9c24a866505ce3c0236dc0930fd10e660548c3280ff1ba403f436b8bb618aa038c0f100e2045c1b58ad9015204e4399900320d227ba1b5c0f114862bbc1b5811715c20e6456190c715ce10a44f790690a9e084c3918729163a1fc409c8603014216f47c144659f56031a1ccc0f125f6109c1a58ad90bae2b9c1cc82a913dd0dae0788a4315de045c47088e3092a110494192ab092e19041a487b9151a0dac1ad90c7214a2b9c56c8429079202a4963813908d61cc439987350f3a1f0c3d38683080217ac1f2436b892e2b0c1ca89ee86570d2c25d843f022e03c424a84c50cca0daa038c46500e21b6c25f80f1022e1a4c89c8fcd06561cc4392813920d2028482c89e69f9b03c425f8693022e44e45698fcd0e66400c83489e89f9b045c07881390142416236dcfcd055244644f48645065620143c989e300de1b6c4f5511981e212fc34981172272175c4f34fcd81e212547e685d72232191455e8add00de109c2a6909b8222425484d8728a23303c424a911906561c94088906900de278a88ccabd02562b727e6c0f1097e1a4c08b9139092a2b4c55d832b00de1c9408845d78dd2175c21a918d1f9a133a038c69300e2126c25f80f1022e290c89c8ae315b60cac2188731099e04e437a80a1086501c6078849514862b8c56286450656109c402879300e227c2868c5dd0db1119686892832556119415083490686190424b84410d2644641ad90c7229a2a242c89158a29b03c425f81170d2644e48ad8591229944e6262913888c7118c3c7515b8d26045c25f80f10d4e205458e8139015245348acc429261d453686388d7214a2b528a5c5910d4d43460788a4308ca0aa44f8446588ca4a0c95583490686190424b8441097e03c424a84c5022e1a4c3dc90d10b2244641ad90c711ae2a248528ad522730f24054841d258e04e423191318f1e1cc288cd2ab250619741ec9108a1a312fc07886a7102a207c58e808b0272044405e930e88cb4a0c32084650b224aac1a192830cae197432080eb092e03c408b8a430f72239c5478ae925e243441ad843b13e241a43918b1d027202840548adb0ba24762868cac5072a27c2852c679214a0dd421881010fd2133c7c483d509721b3420650c78dd240da095c49500de1534088812b0d09119634984bf01e2125495286a708ca199440a881f163a44e4045811702720f1c1e4811101422b6c0378f7f15891b7e33c82ff0dbd42a6334829b0d0d41ae1e489ce9fe30b5c7f845cd8b3e1732823c0eb1c79404e12e852124ed3fde32286a89fe31b8c8548fd68b9b1a5c16b86e3214e17347f94e6d8cb219547ee4e3d8cba3fe26d8cb1d1f764aea6d4c6970dc646d2678c7c906a5194e35c86b70ca63da21f4c7e907d12d0e15392cc967b05ec0c447cd89d613cc2b0428189ca0a023cbc4fd09f2)))) (q (q (q (ReplayFast.packedGroup 6 0x400c838867f2059023e34b811d02a2408c372847308ee11e436c808f1f211fb62e184230d223e643f686c182263eec404846b0d814e260a99388a71b1bcc26b4c6d843231b2977c2f725dd4e2e3799188a71304d49abc0e726ad4e1e17b814f06690afe34a811705da0afa19dc21906754e1621683d0a7070544269430186024e0607f9344a6ff047406b410d81e60a84086537d853231da99cc665054e321a66cc15113f116a621c85a90dda1ae435e8cd909664ce29bdc2a72081499e1739267211949563fe89f69fb33f643e552298886111425684af24a91946289865099e315b491446f98a2200ac67882288ca311343b886f90ca11c1631980cf0e094dce23c827926e54de69bb8db7055e0aec6b753158a3a4c529bbc2af056a35c29bac53b26e701840c4805f090d33c63a1844d19e148ce30c804c9f6b3ed41b242f983d207ac17c51eda4663d7a18dc02b23d9023600a808c85f34dcc17c8537009a1864004820485f309dc156831b05f147b628883650e763f1c2b687ca85f309dc29b82f926ea47b41db84e90ac54dd613b8537063e0be431691ed09d2158291bc5ed246d3506015802f1a8118ee31a863b04b54dce13d923ca6e30ee403e47898f1203821d9c3b30ac93cb60c68f5e8e9f1d3c3ad800582fa00140db4dcf9e5a373c2668f34a3af0c0c2f280b723ad4dbe73686b6a6db0a64803519585324652816c49320594dae0378f72a0931bcc8c642fb85f64122091c12302894da61ec844906964d9e8938c48a6cb1bb48c64fe981523fa42e64fbd822e3ef294ac41b25291e263c48354a6c7063c0d08e56a6c3330c1c68f0c9eb717cc2fc8f5aa52f106c94b535f941228145038a031f7e282a9aec28100994d3e2e1934ea6b725544a8859112954d265b591ae9a934d246a4535989be05729abc12d01a11186230846d072d4d560a79353823a03ac973535188de42129a7c1131f76100282ac64515190bce1799054a69b1bac8f74d499a8e35240d68d50a69704740a45349a692068c0cf8daca69336240d38d7e8d6f1a5c37286b6a1a719bc13450338cf21b82200c403080211ac86944a98a32158a202c15121fd04f609f813d08da11bc25384a9080a40cc364534782aa134a9a2c1511ec5401e16e9006a687170c6f75163a2c6096293bc11705be04f27fdcffb24ed443e17682df15b53fa60898b1d221d27e63728fe887db0fb44fc519189164642909c60b2425061e0b08186a11f0a84847511d8846447264bc345192d454624a9150a3c710848f1515d891a4572115c48b0455115e20c8456a4e312fc938534186f6105299fc46b0d911bde05186f6a43302a408b92189e533cb479585eb1e5142168428776a4cf2c747dd86c50d8e12a4933533d8d221aaa99dc06f13f51db6363846b0ed9037e036933a80d701ac06f810aa6770a7408853398a4e0fda523c113163a02a409f813d08da291a99bc0f1027d4cd62238230a09700f482553338aba4cca409c34b1025468e01d91a2a667156c281533181e20a9c9605095854a42528b1d16304a90f360b283cc87a30f44208532f81e249723c4c71f0f114cb6223844504614bd610a8a30885f0f4421740af815e4bd2887c0a9221d4cae3f48290a5e3038c978504d80de4132994c2d70cb603ac52086bc986712cc6194cd399a638d40c78e6a93932724229532786f6121a992d19d0ac14c8e15a8d74853f153c14f53218a461c0298fd16915d135566aa818b1acd4c762888f5ea63714440b553199b220c3c6e253138eea1d3a843c665210d4c3e39e8f5ea613196c474502fa04611dc8175307832a48aa6ecc1011bb11b566f386d51b9137f66fe8700a60b14742b0530386d210641c952fb80b60622975c5230a423fd2341c8290f861a0a8bdcfaf0ece391209cc0f11eee04e27e9c05d1fa545660288024a0b312348bd50318c8a0e422d2c4bf0b49289e8b48b43022e41648ac8ab70536289c8185159a0b22d0c15382df1fde2c743bb8317060e0ab48ac86e91b6941661538b4320b24bac07892c0a5d719e45a182ff00fe4562974c3f1224d40c617180f720614b960189302a5b73eac064446588ca04f296cc43909a14b5e25e92bb8c8a174a892c11722494a9628b836486333f8418c528f810e0f5a93dc215062d3ef67de813aa4ef3f74619525b81b6391625e8e44a407068c18c435b839e02541ad51ff897a174a774c2a723411aa616286931dd21aa21f4c42d250a3d9a1adc35b07d203b24e8c9d1101d47f637491889bb319e46ec50dd88c243728f3c5e518650e462128390a36b083c18b51ab842a4ada7f8c34b1fe10e4625d834b0a9a0e42510c3c914413fc624684bb089d1b0e34b8ff0894b1eac3d88fbb0f3e129436150d181520f2486851a383864c0a397c2110a9e0a94397516d8a460d721c8c491072136a616c8da89e170d2c785515f897e174a04fc09f00e1456e3208f9ea27f196432a8502a25f36142668eb8a1eb0f240548a20a1bf0b5c35c48d581b6190446a436d81420db286bc49b0862133a868c13f21c22882852c67905fe01fa1c8c44f0f623e1c7cd8805072142562a786849f3f3e7c34345858b0a0f5a7e6c215063136ce20e8f848def029c37b4b0b85ce3eba233c0a9079212fc262811705be1a4c09e91390e62119c3c74a8586924aaa510c41d07fd) (ReplayFast.packedGroup 6 0x296c52b849505421a442e191db0c8219149418a58a2771bcc81b47e7a1ca3ff424d9027080a208c84e84d1082e1f9c53f8a7b14ee29a49db929701420bdc9a547e7823a1f9c44a889726491f9e25f88231ffa16443f38a7d1466299c348866f220d1f9e4118ffd227628dc33482a126aa1f9c539513b904644449e38a2d092a0bac557935514c544463328691221b164425f9106a1cb126c813895b222225a44af90ff268e12fc84e896712ca4a24375896112d64434872869112c6209c322913aa223126c813895b23c6297c87f9347213a134452e8a5b0dd6295c20b8a6101524394200882b0f4e44428f1c49b21fe4d1c04f909d09a21bac53e8a7514ce105c20090bea2df29448b7895d1ffa04744118a551452402415080f31052400c97391e0a2df2944078916f0dd6290c52a516f81e245bc5298a51013e29249c58a4f23de29343229151026545be5288a4324de29528a4c3690b8602a48b791488947478c38384a32291402e249900aa75b0da49d65103815210841b480f1220640b29e3c2a114594f16249806f21f14f0e4b289670a9a25729e0c96520ba257200fc019003e02e49ca51658a4e45929dfcc9318e2062c62e52e781b64b9a9ded22718e54eee1a584569a87350c0d18d649c9b06846a14e479c8e394415a8e4ca343045c8d053b981e640b206fc0f301bd4ede1758a34a76b13c42b14ccf869601f4667422b897608aa09cc06d022e04e29d9c36908e116a682e8a5500de112416b81510b5211a49d8d0b926d1485e1f88818967b121c13d8b3c9f5b14c42ab92171f594e1601892348ee300b43b8537f80a601d29b7c3ab00ed4ca628e89c3807a0d844e18700a57b00dc8a0518f870201da382c44d005a1c1284dc0f1092a0a9c2a6842b00de426a234d18f08d24cc44d2518f841e282a48bc06f054e10ac2a683170ef61e54801846188c240b2234c151023a11a459b8919122e40d401c80e301563e447d8809314c13e765b591fe88d31a8c18382a7092a3e745958645097a11a44d291ff103e206c04587b30f86042c22790dd0d0a2bec1c681c69f3b3e74351815108d226927cec6a3060e289c4d2810b15f601bc94390c3202e2a8a2a5c48d0c8a401c7ce90a888d32d0c59b410b8936101437a938281bb03cc847406b891e03c4037806b01920e5c08580a3014e152c06e44018e7220bc39a87a70152170c2004069904e1cc434a84690ffd002e034800aa1d70a9c95b50d5806201da859d10b096e43aa7efc06f0842030a780cfb1090d340e17390c11fbd307634a86c4972f0a6c8034ab1891a2abe322866521652ab62f785f918391a6634c90d488bb196c075845d05ae4ca41fa86bc954f3f8408442c98592340a54ac20d06692a2637884d493b7083c06448b382a6409a458c3810696109c8938dd48db31244322918e8cef02842f293848ce70d2c981464b8db22a24339867713b62abc34b88b111661b9416b86b91ed228c2188c3110c963fba544cab127661b6424289db155e22c4459811d02a225de7c8903501ce038c05546d993b62abc7808aad05ae2a5454482a7257a1b644bb811d21e22e5c9b78aa715614dbe34b808f0dca4dfc35c46d993b62abc7808aad0c820b5c54a8a89116222cc36c52bd93b62abc7808aad0c820b5c54a8a89116222cc0a889770db32a3455886970dca4dbc36c517581e20a9c95e4f0193b62abc16b86b715622a545448f01023a25dc5568ef59dea49a2780c9db155e0b5c35b8ab1154e05447808976954f276c5579045154e123c54a8a8905c20b5c45888b3026a00e40718aad24d20a9c4168fbb0d6a42fc4bb80ab1f2203bc6624f0193b62abc16b86b727622ac22bfc5210b650f5e2bf83d699a7400c78049db99a605444ed8976a07303c4151939093b72a5454492cd0546276a669caad152a2a243518a2712ee04746698aa70c8a47fc40f87b31c8a036c09a82d31461334e54a8a890d46289c4bb88b111662a7608e80eb026a0b4c8ba844123de125c95585bb0dea473c1f886cf20711dfe38d877e952b4ed45588cd3153a0554375895b26d62a529c4c1550dd60b2c19c4cd3a712334c4bb53b5a7124ece4bb93b181e2290c55653af82aa4d329c4c11d116222cc992c2cb05ee4e22669c09f15591f2e28f9324851305940b08288800b14cc2b7800489bb3f047e38fad09ba1f2a0b3c1671c0a0674669416782ce06a466953ad85ce03c486853ab8cca1b1a618cc31071a346a9d4c5190b654e9e18180b70dc212cc25b8415090605322b4c4bd0c8a15a29d2c0ab03ea46fa80ac6f120291a36211868ca05f0b6c8178959274a45cc39582ab0de20cda9d2c2e1219e25aa817c2dd05b645cc81782eb12d54e8e14d8c769f7b0b7c7de53a19b9a17ac6e74fd98a6215b47ec539f823a442a3f3c4bb0b22416432287e710094e7653a8a2712c94e4e44f8a2710712b2e5658987013e2b92366c6cd010e4e4c25c539ba4be231a9ccd28f09714e5e1818f62a42b4854114539582c2058c10252dd8d9a4b729c9c57d080e0f5a77ec54f05523bf27b2c06f25593c6629b8f8f0ac93c4e7898f651e1e17ac7884f139e263c642fb8f1ea72301b42478f772179489e0d281991c014516017914506a108ae213834b0455469e1b484210152469a1f7c02907de489a9c7c03324693e6624884210f2a)) (q (ReplayFast.packedGroup 6 0x27e41c285a98b520a64079902d0d321c4a2d4c29914ea29f4079821505ca29521c2c9f90fce03449b284d30fc60da4260848923de16a4172889914de03cc08e843f0709226617280f3205a49fc39145a993f247bc53e85a914e51f9e337866914f91f8e53393c714d603cc81686998fc649a22dfc2e300d601fc2df872b02a228cc06886990dda1b945188a370cca0a9c230469981a219de1c0936a8b7f16fc03f42e38fce055444c806b00fe1cac53b8a290e560b8c14c8a7b013e43a433b905d0dda1a642eb8fd708ee403452b9103149119de32a8a790dca1e8c527806f22063de433b8a6494f729ec53a905d14a129ee07b829922f240b2514c64b20ba28a403792ad146529de39585e914ee027c53d92f51456426c8ba8a29146e1b943d14a7b8e560a6c07b8215258129de10a8a4b1465295618b8a539fc240b2525c0f705324b024e5c06f09260a6446cccd3022122663f3806b00fe256444c81550e5623644b2918b12cd23660378299092603cc08887231f7620e441b90090d8625aa44cc89912cd227610a82e50eda272a44cc7e700d601fc0aa89590542125433493c10e560854406896b0dca1a5c16b902f22b63fca406c2a1256d1f9e03f806b01a20e04249806f0fce259c4ac80f306e64314334823b27861bb49b28ba317424ecc4b047e781a20e049b580d10de21bb4372872b0e261f9c325909b14651f9e0788f6105322362389ca7d146e462c53c406b80fe01ac867901f14fa433c2df896b0d321bb45258a788d33027c530872b0f463d9452a45bf8de205540688a770fce3e9c099856500e601f4671406b80d601fa1fec369083e170c1fe90c888c301bc2a6842b2042202c4068f9b01161182035ca7b0e561a645298a7701a2411417380f10d2a4b3c85f8a43218211ac335866d0e72226444e8a7514de1e443898723105e10ac10a806b0b7e1b1253dca5301a20e04378936a94ef03441c086ed26d529a68818a6694a71a640aa872b05ce03c48228a4314de40e409946998d3205444b3869902aa1cac238c2a708e11a6680b80d109261a6424b896314a61bb49b2918912c2257c52fc06f14b712ec9dd4a53a02e1a544b380d109260e049e182d7205e421c14a82a7202a1caa34cd01712ce1994068902721121cac4b282a720424a64401465594ea027c52d42f38caa1a62166c2cd05e525a62668eb4870719941538ed9275501fe03f8a7f14f61994967838312d128d606d932e87070e0c80f8a3480ff0e0c51a867905fe01fc53b8a7b270225a42508a4b8e5625de10a933089430554165905688e34b2c95b44638ace31321c1c38312d203cc53d82a11486444c1748a7f0e66118c801902c870b1edc662438392ee1cac0a88a7b0542125433480f301a240b48c5806f0e4608ec53b90c51f76292c1c2847106d229a421a8382870b12845d08cd70709292e2618ba3070b1ba453f43838b760e041b383850706312c6ea904f006e439c7c9497794f619a4079815301a2425c09948d98e4640b244bc34b1fb5222e860908c8edb3eec08985c308461db2231d2d30eee294c068917308c60a9c53d4463862e08548638a7688034a342318826827b170c20080a9027903460688a51089703442258a4f11161ba48fe8a49013e134c8f4895c9117034452a844b149e43943958a51054e1254445843923124b642dd86ed08f229345298aaf144e0b6c9a2895c9117439439580d114a20a9c524888b14a62236162904091170344528809f12ba04742258a4f11162234844847912ed112e068844b12ba4394395821526622942225d0e50e56034410a889714a20a9c24a844b1496108c46c85bd216628a44fc830301e619a416e8a531b920c5c6e98f9f098e1dec322908f1499112e44b80d10896292421691d691b30344872872b042a225c211830311b20b749cf8a2891b3360c5388dce912f439439580d114aa294444ac21521d5112e068844b14a616442f483d90b6e43943958429042a297a225c3d901a243943958a51054e027c4ae808f23562952068c89512b6126c872872b213a13442259023042a034452e90eb14c10346395821501a2299c8758a6a81a31cac20b8215112e228c4508a7d013e0a9c24a896b202e28dc08e903501ce036c06888d9232929c60f681eb2695225e44b813f81e202a41738401027d225e44b8777042a0b8418b82a70532259c80b8a32912f170c34a86c0889717a44ad85b70936134420b909d0e56085444b8f63153a1cac534844b146a405c4b4807114f5112e1e4821509a2105c14c83170ef21dec3ce8a7b20061f0c079908f14764974538844b089a0f8a7b1c49b12b6427444b872b1ec640a453f8a7b013e25a49cf82dd146940a617282e7146a405c4b44f638936256c84e88970e5608542f485b709a2105c54ec59114bf088496248978e56085452f8a57112e2974513895f273e28ac16e866901e612541538f9f062e19143bd908f14b1225e52f872b042a298434885c3058a499c4af889705b60b947b180ff1455225e81486c4912b439487f895b0936296c44b8965202e2254325489780e229d244ac11d0e5629d4334849501e60a6444a902314f20b948418cc4912b29d444b88950e5629dc54e8a6d1f3b191482c8f9d100943968b787e7a27643947fe849b204e256c41187e7213a29745158a5f14c2) (ReplayFast.packedGroup 6 0xd0c00983450036126c21d88088707019486c41418516416209fc04f01de0e0c82e80731262108c10a81410dca24f4170813f0eda21643bb8151062e405c14c88b68283013c077849b028224a49c1885907330b7c81c88808707013c0778073028224a449c84bd070620544108b1d0f023fbc42c8151202e4db445b438392720b143498343068e1aac2c48383109e10dc1fb438382a210144ad8931235e244219ec55310f909962a7886c81df09940278399067a112c1c1815100e6240449e8369083e1c4c2e188291056400c3d3840301423e4480b80ef116e127e14c902c8707112c0a88073202e127c17085c3054e0e0c44e88aa893f242445f821505ba245a225c8f9126224dc332849100e60da40a890170c960a6c44c433d873209940278073067a2154498893724d220b435a9124867b0e640278073067a240449e885906d2107c38985c310561e9c8b0433d8732013c039844b1092219493485c3105220ac3ca87a70fe20cf2225c04f04ca0e64039849f0922112a24fcef512110e66132804f0732240447c849f24ca25dc424449f920212542b9890511ea2d0c32291ff1092206c0a8939f0f8642a4455439984ca013c30f8013003601dc1cc8151202e0c0c0378c4d188e0b74325854d116d0e66009801b00ee187c03984fd004213ac05c83990ae6395432f844b10b2217442a885100de15343228ce088973fbc39a871901e2045c16f842100de02a48d392ad21f203242f989308733004c00d80770c3e1b94225806f0731112e42c885500de15346714265809e01cc010801b0896099425080b9093e15a63518da900d5127e27e84eb0ae6197c72a8013003601dc1a1849f10b220c4210806f01e202a421c8c3121f1127e009801b00ee1ba4153849f16862144037864519cd1286374890a893f004c00d8077068624ac467910310ba05448fe8c4906962452132c07306d2004c27c84fd0046008400d82650dda15cc35092630ad2213c25082c5122a127c949484f922224e423388588ad313f427c86a124c6110c3cb809d024e4e4a250c73710ba21942b4885084cb004c221801b00ee09942509189024e1e5a132c07304ca20c415388a70832213a453d1031099213e1b4834300de23c4668834b25562142418c3691222216424fc41911e10996249807302a2405c9c184d523de11e420b8f910142127c48882651251127e2498369098220c41ff849f0792213a418c2a70f4a1e9c801882b24d24ee445f456985c215a2225c04f1202112c424809f11da12845a18904889724040a8901711560b7422586e90606374a225c29b02a2047422187970dda36d422590f124c11dfe3bf8316901301d41de404f809e21ac03688df0552006c0098075101213cc275891902a24e7c46d8561055a153c657404f901221ac46f8343088613cc275804f023a054420287972112231c2b184a10dda125c2a9925f1e81202643588df00e6211409cc0a9092a0aa409c4141893249d2085c64511a5013e46d807311be23ac2e18695219220a43ca882b0f4e1fc419e88c7105a1ad4211880908da013c08b82ed01520502027c07311be23ac2e18695219220a43ca882b0f4e1fc419e88c7108a0544931810b202e256c453804f119520264048403119602a44ad815110890cf621184910a9a0da44fc404f85d61994211883106860cf495188c7230e1ab47a3804f11a5246637480730026006c81b88c700ee10840378919119610e466d491980e61ba481b88c708420da44788845121747a49c148f1822e03c496348cf80de2412457cdb726ee365a3b4c0a90d2a108c3b4488f9d620ad474c4873856a368a427c8ad0c8624623dec0f122711da639c882f0e6a1e9c2e182ed267e100a389c2e10b7d1c1e33092ce8c8f46046f6464381e644dc80445bf8d2a170c362426580de16fa039c9210c86249403988cf06860a9c323884f24ca0544491939f115e19a495582648c8f01cc46782a70c8e4b34491464780e6233c32189250dca1a5c39b80710586223c8dc890a8c87190c42780f114862482321c92100e6233c170901f115e0a640798643092a054408e8cc48c8701cc4678fbb24d224822e0c34b19a115ce1a192aa894310e48be42659f3a246a039c073109e053c9a985731246248448d864509fa13ac32f84a1115e008c11880f30542004c279801b10e6062403a806d194a31fc132939119920bdc4274073894222bc07b892100e6290c49240738ae6248c49083432556246c32284fd09d6197c0aa801309e6006c375918711e221cc2b1807b0aa601cc67045738ae649bc4924573894222bc378934708f21c4c874884e89430aac49082cb1046213c2b989230c8612842e0464392420bd42e0c7db124915ce0aa90148a931acc2d943cf895e121a1a0c0f127890af62d392f2853f1dd43ad404fa16a20a43e1848d053e10fc3b4882b104e1a5426180f3054228ec83a90d304ce1c1c32386430a92013c0be87490e9a1ef495c8341079e17042b982bd139d28a624d80dc93f3447483849cb987a310415a8c448fcf0b3c5b445bf86d20d2c1e4930320ee0ffa2d4cc5f032a38021c2c19f1cad0b8e2e186c080d701fc03582e30b7e0e140a880d10de21cac37286ed0b510e1603f806b05c616fc1c2872b11661f8e23c871385ee4d1234cc0f313950e160a880d10532))) (q (q (ReplayFast.packedGroup 6 0x2efc0cf850b02d61d0c3e48007175e0584222844323921dc45e88bd30a7e4552387c76117910cce3878333171d1c3e26f8bc5000e2ebc0f18bc7061212c4257847f03ca05345b9847b095a079c20a8bd108fa4a843878947130626340d385c3179a2f5431189868e1f02a488744df82622e3a26cc381071a0e3c5e492e91795098e1c689fa82ef07fc5e84007800e09845e0844504be4cd2003c1770e763f04003818d04c50a460608bca84c71c840bc853300962f441008b7282ff1a9403f417782ee11040bf40078882001c0bfc5170a222f243b08bce800f001c3a4873d02ef3cb40158b8102bb04b45c74007978e098c0c68441000e1c3c39d815d147e05fc5e684d91e5a00bc0148bc924162d6a0aec18d088200040248f2d148a2d6c28b8bcd24162f22003cbc704c606343908bc704c6063426f817717820574003817882ef11f414a847f02ee0a44996433386662f52496c0310886111c0429158924b10f457a8bca92472e140828b64924311cc25c491b82e6095a48cc8bf15a1242622084b891eb122c81e48f184ea09dc1e748cf88f6102425c48bf88d22cd21f7c53307dd22ee33a8b6c916f43740e348ad8c8a3fc23eac38d19a90b1e16383648f8b141429787d50f8a155a328c02d0ca122ae2429372902710944094817805e205a086c49502191f9e0aa87e68e0b144c38248a7892e495244ec5110b35221685089428ee3144c3b848778d46289a437c2ff1bb116160ea91f2812302442c2485da1260082248c4912099081e9ca820690a303cc97f4813891a204a424c48d13911e5e221879688a303ac228483b9b2236d40c98d66906b061414848318a1600ac8e548178a2e47040b64809807a1d841fa91d322811f8e711819d1bfd1ede8a18ed48e271c4c3db89c7035a06ac63c47b78e2631c472781af1cbd1c4e38987b7032a065c65747b78e26324c0ce8ea28e27064c0cd819919311aae90386738ce617bc2f98de88ce7362c2f58d888b6b00ac8f645558a66154e10b85550e4112ae6fb8de70bda37ca20fc98b130a19144c443fd89d2205a1c1c5e5274d0dce24d9346867b19148ee42fba4f209347a342f18f4a20a41fe42d18cd203cc3db42c985e223d209fc09d0b6904f6211813c82730a6444e407b835a069c62d407380de19ca027c06d13b50086039807b027224c40278021027e216417d893d0b8613e427985e71166054c24d861f12020d0c009801b1bb637ac1c6807718a104fe03d8139126200840278073022e055437884d5230e105c48080f124de452449e4021809e055403d80730026008400d8139027e256c48082c91ffa216403b80b900de02a461542c980e601ec09c8931009e055409f895b1202107c27c84fd088624f4350879724c6045442c80f1229104fe03d8931009e15cc4948155127201cc27c84f309d624442d98591027e1bac49e85e7268504fe49885910686461c7a189008273013c0aa807b00e61bcc09f9037271620c448040ef8d2a436a03dc04f00e603bc03d82c9089605542b986f32716135420b813905a10c96078939085a321b443b886f0db22212164c07b01de013c377809f0026006c2258155271601dc7f288ec84cb09942a6833c84cb099447c407b809e03bc2b984fd09d60b4432f82c900f61bac8b4892d0c8a250218ec9270c8a24ca03dc57302aa0d0c009801b1bba461c30f8ded00f63154192838d05e3191448242d1809e1bc4937804f01de05548c3861f1bda45a449b854d12110b26027815509f213f4221802309e637e437886eb0bce1e5c6fa82d11b4208c415582f105923822168c2cb1b86088c157831d02520962077c2d101de013c1a184f309d6112c0aa857327162124428884d00de20d42b18553199d0b4609f80ee82830b44377814f25dd04fe02786f30fc64e0a077c04f088605540778ffd023a40ec3cb40ef809e15cc03984f909fa13cc275885510a203bc42e865f0c8a04fc424861f0a9a3d6437585e710ca170c7aa413f82aa256c1c140ef90aa013c0aa86f1230e187c0aa86f1230e21242a68013003620d403d8fa4809f1aac09f80ef009e01cc0a08373015249dc39c882f24d2045c16f84c106860d1424d871312ee24dc33c8495255a03c4774806501b60ef493c8417086e1334493890f087e12ec1e484ab0d1e438a389c95b013e25dc487437382821aac09f80ef009e126c1b9901712b6215410a8383204643ac4324383909a215427c84fd09d615cc42e865f0b6621443228fca86e703bc24d81410d5604fc0278343068a054442a8215054e4adc4328373099a1f341dd43738f46433c426885509f213f4275857310ba197c2d9926d10a10506355813f01de013c039814106860d1405492770e662c7439c87c30eee20bc93483730c9624dc334829b172e126c49986e50d2e12549568ff300ca190483e83c086e702a408b82df0846085423241418d5604fc077804f0026008c010801b0282192c41d815112b6085445682a7256e327c40441418d5604fc077804f068619a414d82dd06e6215408e815112b6243c24a80f3198a3eec9348713255612fc0a0892686e7013c077813f05ba0a6c93d877b0f86400c1a18345093641d41c18372909f085414d83169013004c0118021003620ec45f926511751c4e42a893724ca24ca355c44b01dd05060a092ba8897) (ReplayFast.packedGroup 6 0xa9c14c8a3285fb03fc17e91228c473d1c40388e886330c64088460f89261e5480190ed072515ee2bd80bf018230aa2bdcc3f017a33b2198c5bb066243322b3c56713a60a844f6456785320a9c4ee453f8a1606a47af44df845e18fa13ac275090d136628f856088871a7434f8fdd23990cce26c8564865b4de46ca42bb9e060aec76d432782c2058c10142bb85763a12128c25118e50c8e97585b285234bac31482638a3a146c7fa4011802201e2130c2ff1e05094673181a91c01093e2c8881d24e1090e2888fb50b2d088612e86b3202507161d5904e837b2e2c612844d182505d61db8566801f15ec0e2852502ea003c0de41d38d4a307a0bfc44108f611cc990916d006e0f0a0aec51506c9020e3528b6480ff0ad45eb402b856a2fca003c007174a01fc041802b03a6493a04bc03500e900ae03f802b177e2e3c0978b81012e2f245e68007174a1104128824317a62f0c22681ad0d02285a04bc007174a020c0158bbf02be11043fc83ab179624b4110408380fe001c5d2808304862f0a041cb5b000e2e9403f824f020a2e0203fc15d178a01fc162807f0d4609840038ba5178a11142208585179e1a943958bd302e6197a03fc261178a00ac5df8007174a057c2578291179e01fc5e1830f0e5605cc13186bb0d7208fc0bf8323179a06b42fc89eb012e020c5ad832d13c5025e0158bbf179a17e40038ba50076057c2218441088e11ec2398055004a01e404b8381262e0eec3e2861117a10c8e909853b2451098e0158bbf000e2e940af89ef035a064c0d58bcd175e2d6c49689c716e501fe5c08291000e2e9411a8bc1095e092c5e986bb00fe001c1318ba48523001c2c28ba484c32e040038ba504c208fc1488323178600ac5df8007174a057c220810516b624b45b9832717921fe41d580bf17950c9e0828b5b17a6001c5d2803b00562efc2578441089a0c9c35d8075143201540c98bae864f00ac5df8007174a057c0828b5b125a2dcc05f8bcb03aa0fcc92790b9179a0e04340865086472f4c0038ba5178a1a942c28bce84c32f145e082af04c10a460038ba5095e08d41258bc117a6161435d8bc5000e2e942c28bcf0d4a01fc131c4410e0a2f2404e8b5484c32e3c1918bc682ff2f0c5e0802b177e11f423f8baf051e05360c9826113a5020e220847b08e60f041e183f116a900ae0038ba50396001c5d28e9300562f4c0418007174a00fc5e98b5b08f611cc7db824902ea2f245e1851f179a0f0434081b104c5020e0038ba501063f3c5e640839702001c5d28fb7179211340158b5b088211ec2398547071a0f04526402b800e2e940af892d000e2e94257808304a62f4c0159231049e14945e286bb02fe2f3a041c007174a072c5c08b7301062f0c0038ba5096212b4220847b08fe48c49278fb70a522f345e48bd3089a1a0450b819b175e079c20a81e31672053405489b08107001c5d2824b17a609245c0802b24623edc2928243046a2f245e78bc517821a94382402b800e072c5d240078106001c5e6802b170200cc9c7924516e62ebc0c885310096470c83f41778c3616ca015cb8f02ee2dcc0158007179a0a445d781910a62012c8e181688523020c03e800708f611cc922803712820eea119c0372641001e041800717960edc03e4007800e2efc0bb8221817e2dca0bbd3850105001e00380830882482c5e4802f0a2e0d943a287090e861f249c28417179212b423d840f03a22f3c1fb83dd06a248dc1c08bd10c1e2492070c38100f9020e0418b5b177e0384148408396b605dc04140e181c22f520bbc0290bd20c9c5e7851102ee2f340d481690e8a1f045ea86130c4e2f445e5852f244905de23986230c4a133a041cbd501c22d6c014808302d22f2c39d8fc102ee02f45b9417783da07945e8922b175d03862668b8e81072d6c23d84730352063c5e68baf0aca14ec11940078106001c5ea80e104422d6c0d48177179908ce98283bc844303845ea80070106088430e86230c4e2f340c88233175e00dc92240e1800e020c199822117aa020c30e80e1179d136628e83bc865b110426c41778c460882070c17700fe03843528bc484672f245e78bcd095a11ec2398bcb07760fdc1c483dd1491001e041800704662f0a193c4730c3a45c2119c32d171d05de5e98083000e2f0c5ea832f0e56091c5e282c500d5020e0038bc3177e05dc041824717a5020e5df808302ee0b5c03f40838a2a05dc0038bc301c208cc12281a3031606845e08b81179a2ebc5ad86330056033c91e836504be020a070c515000e2f0c0b587410e3e09145c0802b01c208cc5e040e1978609145c08bd5064e1cac16180cf01c2416c322896702a22e3a0bbc17724a22f320bbc177175e062c09943338d4601aa0bbcbc5000e2f0c09981a116b648f41398bc706160aac3954007800e2ebc26f8333177e067c29f870f0e7a1d7c0bb432386462f520bbcb8f177e271c5b9817717a9271e05d80bf16b62f2c4a1c03100aa49220bbc53b178a2efc1878161088a110c10b81770a32140c2ba8bd10bea13345e54177977e2f141878217179e17bc0bb470f86662efc0cf816902d61c3c2888bce8a7f0ccc5df819f09be2f141878bcd0a1605ac39e875f0a7e3f8c5e7453f8a7e2e3a387c441005e1c3a29fc4410ec22f345e4812d170214fc1c48bcb128313345ea453f8666)) (q (ReplayFast.packedGroup 6 0x5f26cbc06f188934266848eaa993f327c6c04d558d2e46e23f9c0530fe532f69bf919c8daf16a46aa8e14866f15f429e86d70bcd0bd617a83369247248c5fb489989fa0d1c527889898bf317c9de8e5a98bf317c0c792271c3d317e62f818d194d32e603789f2871f32f4783838f197132f61c4838b197909461288d970322067462f4d979c5232f40c78e629acf049c2be8c7c9aab063c64a4d09817a342269acfb11f2131f69478c78985f31f465d80bf185d327e64f8cf299c347bc0968e3c99af18f41184cd58fd20a3a664c09d1f9d1ebe3d7847523e11c4605c8cc90e21334e2288b5494bf123c52f4ccf86e601f2664c059017133160608dba994b30145fe844d170900167e38004993f02ec6224c2b830630aa03cc055006201e2643cc8718be06bc7144c878346068465e45a98b5206840c58c7287f30fe463fc381087922661a2889886c30e041b04c7d818202ec68a4c79824e12e262dc53509b12cf6018937e876b00bc7d992a48003062c28892370fb21f747e08fb3243e000498e43a387523f5213dc27b090d01e69bf807907460ed459e4c5180aa025a618c0312491155e29885570f821d3a615d2f10049137626e873b02d92f56291910897a74d8478e4a5394e2105238fc06d0e3d22fe079829914a60c4a327c09f117e199407882a70c9d29964d08a6513610bbe177813c97a319149684bcfa4e245dc7f74bcd841e25425e5ca3712a92e8e5d189b4979312fc99e4bc7930216444c54bc58c82457a5e1c3db0f1d2f060368956977f2efc17682df15d12efe4c382e113752ebe08b913097472e8c4df481da01225ea2c1c5830d41100634a881d104e10025d2c1951c1520d633d883481df106c0774ba3938226ec4d29031133127461248d348adf158c31542d585aa1acc920913e809315bc024817d8a6605f498985c684c7098c2b0429b8cd20a6c7cf4211842227425d0c4cd0779274615289d121291a1e334829b13a21a1a5adcb5b0e691f162f587c4971f24948ec491b85aa246a1fdc5f107f522ae23f88aa8a7f00a429f4b8b807a485a458c44911612e061c09368892310ac24842d1892a0b4248bc215122d01a617680688db3106436c4b7382c64e925b6c2df20710d0621083408b9f19ec2e74b698fa20f0a33ac0a908c9173e24086750b9d2d6e3d385708d1b153c3464245848a2d6a0b3c16700052d6e12388e8969f15c48378fde965719ec9934571879215c2594c9a906d226522efc345068e2262221c4430bbd2c9e0368c428ae3106483042e585ca15c2592c42b20352c6e0898a2095e701b4151811095931104975876e955f124c3934a9d85ba1c9a54dc4c1225129de53b82569237196448d488b85ce222a53fc20d22fd29ee6a684cd1c5d29de83282548f5f10b47b344538f5e114a532c34b1329296610a820f14390e0e1818383237e00843af438386060e0c05b84850295295e6948db9089a370a52ac8110b46318a527c5e500423f72526c2dd12f505be0b784b722151c9e14c87272329049609280b30049032603784210191292631584cd0c5128fe2108ad2818731f40614a319a4e34d42668d3281df1a5426180ee85e310ac1788795146128de2a7906908de4aa2518c49500de3f9a37dc6fb0f31289e23590f6851b19d41464a03a222269a4cec91f21c24492459c3330785226620a8020859b01bc06541539eee4cda0a0c14102a61bac44c414182a60b344ce8b2b02822b243798b27164a208c54d91830a9e280a0a0c1411652289c595415382a62266564814116520b1451f44d782a213520a9c2cd133a054c26a84d7059a26740a9880d85ee410c05b918708791eb60a38145042a07a46c844d7859a26740a882cd133a135c57986e7a70611e40378f9123623152166ca59146e2b241668b2502aa086450182131b2201b41668b25146e2b243758b2b164e19941548b4e859b0b3458d81411652175c59587db164d0b3651b8ac90de60b341b98af2859b02a407884c5092601bc21083690fca2c9c7cc84a2828305044ce86e7165645a45934141964e1b9c59584950cca0b343d68b250dda4174579806f02822b245188a9b218a0b9444c85470d320da4106862f1635050616687ad02822c92166c2a705422b2454d86f102a60b323d6c6e7165619942308af3093622cc5648a31042a203454d46e794923ff43d6899d164e2a6c3dc86410dcd29265648a37011e267251fca37133a28fc595830302a2407c54d82dd1b6e0b4c52c4a3f8d2a292451f8a9a94934e8c5934a3f9462289c5944a37964e28dc4bb8b24946f0a9c0788b431fde2ca4399900320ba40b45794a31a03e26745188215164a41745798f65164d28c68ba8b26944f0b84162869526722c9a2b8ccd7053215c24fcc20f054601b418a8c870ef611bc22f90908b7f0644638440185da16fa077c0ef079210024f1c155271518d631a867c89d313a49da49db81aa040a4e4c53b25f5271e2e882029283062c7304385831a0e12492c345068e103401048f5897623d2457c51723d917462ed80210ba12076260906a900f35546c8475f81560f121f2c42506960f923a0c47f08fa0a3238fc06f12910cb64579379065a0ac46b545498c361522387c70f034a06ac70c470f9d46068471146b98dea135234fd00310a21a0606d810c8c7f17b42fa8d8a8c67) (ReplayFast.packedGroup 6 0xb4c395806b00ae04c41618245062247bc8c380d114de29d4037834b0c9e118a188c2c300ae04c416982cb0e5609140a88a75042a0e3a122c06b062205448f79187048a0342188c655054e3802123c2df062104be16982cb00ae0b5c12381310bae40dc09791ef01a201ac395824514ce29bc233806f0696193c4b3424590ee1b9c39b8962825f091c2eb82d30596373c097872b013e388a097c12f02a2015c81b82d3059604c44ae87af092e091492a89670e560a9c81547af80ae0b2c169903702a2373c4ae896712c61cdc39547ad890211dc459473780de229a16bc13100ae1cdc16582d705a61f948c387af0f5a2be23f2c057048e0b4c09884d308f24e5c4af47ad96663d94567473785960b5c3d6813105860b4c39b87af8e562d0c52e473796661cdc56747ad82620544169895e8e7f1a4c70f4631900245b431846fba1320f9a245c48b14b519fe24986fb260513060c88c8085a3130416842478596091a327c151011a4d9a123c24725c5128e03788a4848f091c6ed82d3048e04c402b82c30946193c52e806b1c52259c23190c1259e37dc3c8846b086a433433f8a6f0e5b124c0378427216d193e0a8808d18aa01bc52844a38262015c24d90d7270638a46e7424785ae015c12391ef02a20b4c6ec424785a60a9c09880570586193c251937b0e5a25ac02b8151011a36d462a824700de37e43228b0c8e5b270458c81510dcd128e16181310c9e0b4c02b849b270601ac6f6896a88733d1c474834901b6128c98142d186d20b42098c2cb02610c4e9c18151023a11e483c430785fe110a098c13125c50a2e32284bd20b20a2c39f413186260c1c09882c308720854169838e887301bc24982a7144d0c4e18380570f460b0c16b82d30fca0b4c02b87a312b90c1e0988057270611e408e81510f5904c602b87a3062604c421c8307157e261c3968ad506822b92396c0570f5d0c1e21c8313060d10e602b8313026210e43d1805705860b4c39585d70e5a4b2c6f447e58fca2d0c52847e58e6e2c52396d0cd12ba01bc035872d084201f466d472d9352229c4d34131862604c416182d31bea1cb2175d27d05d519fe6f68a508263015c098918886270544189805705a6385462a44a3a0c604221a0c3690842130424a80f10152440c1a087e50cfe128a3d7c5e50f5d2f2e037842b19b5289e2158fcd08c21534513877a94db12f46f5472d95ca4c7c4c3405780ae368a18cd2191f561cb2189c15112b60232183c2c305a637d20e3c4970ffa395202bc2d314da085402b83130dca0c1c03282c317960e3c10a82a706323f343bd87c3200628dc0e3846f21ba41643209283129d2f2e10a8bcb1bd226f25e5c215054e0c647e6877b0f86400c5e54e5580a601da6fbc2d30ca9015e0a88057060d0c4e16583131bed393e74f8eed0bf23baa160c695058138a64b38a5d1c47119c5334057811a0e0416980d080a7014c02b8f96811b023400d90d4811b4354046800d0032014469a48a7892a0a9c96b8f9d103e11bc8a7472d88461cb2205d279114e0e7c2054401822e1002619c5e51866103270fc1170f79190e2618642853b0aa414e8a8a9c3345a455b4da385964b8a5e8cbd11b4536de6db8aec9c134e846e54a8f987e36240d48d4685d70bac91f8a8e972f2bbc176898a85d70bb4175430785960c1c971470b88561534037870b20411d7e8df875e8ed31da485f42eb85d625b206ec0dd0ef62e5a593c2a3164d2f3e8288fcc964b19140a0446392ce2f3c52e43079b9e29b418384cd025e054416982c3042a2c941c782a71f9a1de45b58de9235e4b5c4ae895f039e258a1c7cde912cd0c1e704811d1b9e1a8c183838f0dea442c53682d30586034431983811f9a118c3bd854d20064ee45194e0994da373c1c782d305860854704895b01a237a49e184629c130b4c35185b71c12313c70ac06f01a138262c8895f10ee2972536c38f05a60b0c53681511beb259439b8a7494db373c3518307071e1bd41698e15023a442c32582991bea29b495583f10b7537d608e910b0c960a641698df514db29d42a58a6c9beb0b4c7048df49c2b373c351838f05a64e72704c38101a1118e21584629c033f349a487788cab19544b24a478846291a231c06f08c6312a13ac27704e937fe3f78604965f26e404f8b2e9bef0b5c37a4de981e23ef22a1c8150a85222e3048924871f0b4c1c783138dd20c4c4458ddb85a629f2445c88b1b9e1a4418982c326fa0b4c80f8a329a13407c54b488b8626222c169896691170b0c16992cb11150c4e6ed8de921fe1ba41618dcf1a120b4c1898df5054e29cc7ce92d708de207c045902d01a10c4e21c85bb1b520b6c15383130ef22dac96b8a729beb03ac71e4ded8d220b8499c4deb897e0502229c48d0c8a12f42294de982a2376e16986e91bb334244b582c30e6d373e169806a9b6f263404f8ad09b5305449a2847909a1368e25e8ff69b4305447ca84d09a130b0c9bd4319892a0a9c0788318990f4a142094c2f9582109c56646d780de27fa1c3c4bd0c8a12341c3438f8de61caa091c38f024509ee0498f89025a474213cc27904f507260e492e482473c3c65d838d1e0903e607c81228b3f167c40845a98dae16a47284a558b5e29522cecc871c2a32540d48eac8b3330bc6848c94853f0a7c1fd44db8b32136c2ce417d8ad6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc471e879d07ca2d32337c64f029e1f9c0aa82cf054219bc39f8135022a3dbc2b2807d0e1a1c7c657473f892a0a84334814f0fce036c8d28a3d01d62b544d7466f8c9e150c375809d029e1f9c3378ba3134a26ec2148a3a8cdf027c598918b15f5193e2a186eb013a053c3f38155213a193c39f866f0d2243a44d089b7221a26a239fcb35168226fc377c4bf0e7d193e0aa909d013a053c3f382a1092a193c37780db234a28f40758141140626ba377c14f0fce02740aa909d0c9e126c26884170042150c37582cf012604d408a811f01323dbc1e6883d224228ec377464f8542150c375809d0c9e036c8d287968c9f055424d84d1082e427401082cf0126053c3f38135022a047c04c83cd107a44843e881cb03860cd416d864f0ea628ec39990528c9f20f45aa864e8f2f03ac0a0809f1369150e0aa85428de303cc4df8b1722263dd480546ef8fa22d540e581c30c9f193c27884f707fa179c92183c08677055416786eb06751b5e16d8a948d073eec40e433b829e0cea2efc2cf029e08649c34543829e31b226bc06d12a90dce1b98ab286731a5419c43b3898a2ebc85e4339a162177c4144331a182150a17bce3f1df2069467142ab8336356210fc6650c8a1a0c7d7414f829e087c8de82cf049a0bdc155432f9d360ad473a42f78de2053a155c6bd03a247aa10fc21f029e1bbc16785ab19be1af40aa90f0843f053c10f8155204e2a24378849b0766333c386871f19c5087e10f814f02aa409c378849b199e403c5ea8c5522d21b5a10fd26f029f087c16782ab029e1bcc977421f85ee0aac10f829512aa055482486f3230e29da10fc2f70556087c167829506620554824938d0de6278c8f7833905b60cbc4a989571562253a198c21f1f910cbe08b869314da03c485e8733200640b44f987bd13e90bde0aa82f6863f03c48348f7502750bde7bd82ab859e0aac411814f013a047417b8ffd012604d43cb93550132038c18f8a17140e288c50e887f13ba289425e85910d2634d47d881250cde441c508431f829e0cba17bc2ab023a053c16783311ffa04d43cb8099063e220c17b431f829e0c7c80084d286630aac08e809d029e208c09b82cf052a0cc47fe8093026a1e5c04c80db26aa038c5ca8a8f1ffe053c50a88751436009469a911101662832198c2ab023a02740a782cf1ffa04d43cb8099065f0c7c40684d6863f09240a7831f065e4d2c9ab923502c213d43e342ab85561ee451383310c9625e40aa934d23de2ad418f832f05da360c10989dc86631ee45138155269a0cc41b9c9bd21d22d5a198c497066226dc4a992ab013a411c109837322110cc60aa91ef065e0cc49a6849725564a0c04e904722120ea443b824b21d2273451247b9944e1ee43258155092e4d348f78331065e2a8c4a292ab208e153c109806d013a44241d4887719312a8e70c809d1543027c3ed8aa28f73289c0aa934d0662105c3dc8a3ba5564a0c04e83490c8228ec4018fbb154220744e04aa1947620145b5879d230a26ec2d289a48f734a0c32087b8944f289c14a8aa91542288c4de8ba516952aa614a8aa913ba25e419282db05da2ad410c938897ab4cec62a4aa1944e2a844a989b700da084c1b9807d0aca1c34671832f19310dce0aa895b06e642744d086eb13521fb44df4aa1852a289c0aa80f31542285c8749113091e289439986eb2006461c99d81109543289c0aa809d14da2a840a0806d022e1a4c3de90e916722d3484e86eb1ee52a8614a8ba4944f0a54513864b154225ec4a289750d26153c32284bd0d0a201404e8b6b229625c2550ca27013e2f5404e8aa097ab027c325809d01e2275c0a0864522a1289e6408155144d2b563858990944f027456a8295144e26bc4a8899f0c8a46147b889bb13261bac1b94a2794da1254334829517aa253c513814097ab1a4c33482950c8a41648c2880516d61a9c9ad85910a9e269403686eb09a613546678bd49903027404f8669028232045978efd1411320632287b897ab0ecc6714ba585d20c9256ac9551df626e2547d35f1ffa252a52dce891db91d463a88728939b2a3c4e68c39035e3542528ca5b14a24d8c5d2433d891a0cf253bc9fd2206284a513c213144d296e5288c6903163202528cc9b26c63872513c54f0b2210a483649cd951e068c0d08c4c938f25f404f8aa2923b311462986a5189d0bd602b82ab05e9004600b801091330f3c370420782e605c42e88503040e06ec4e38183207d1d7e27588988e6f05940af87368c9f08c432742f785ee1d7a459c5eb1d811b8e0b284ed02be13fc32f8256851b08b414642e388360b8a2cfc6e30b3d22c601b936e914b015c752483d80ae20f243bcdd10389214602b8dbe901f015c958480180ae3b8214ec2a305391fae02b92108fcb015c853463b80ae18ea3d7c0570fd5096e02b825a84b3015c12c425d80ae097212bc05704ad095602b82548d6f0fd45ea469f80ae1ada1e6c0570799177e02b869e840f177c103475380ae214239bc05714ed088602b82208cab0f64458464f80ae458a231c0572095115e02b911487df015c95a438f831e0fba188c057256502ae05b802101550c1e15489cc85af0c1c098802085a71d4c40742cb860644047f642c3835a064c6b24245937225ec48e899682df01bc22b41318bca1b7a097c15102dd015e16b812f0596) (ReplayFast.packedGroup 6 0x105c21489250bb62152011c151004600841a38345016e294a011c06b09d613cc2488023004205449b2855f023a0b6409a926300260d1c1a2801b203e02dc20a81491f2201dc0fb81fd08f2134c35781d904921c4c444888110ce325c8c140238042004c1a380230a0202ac7bf4491a4de0084009850109e613ac00d85d70dca435c2af80770bca1d7c16b882503d20b6c0fd82ad0e2621ac43e886d122e2202238c0571b2d0fa6348925885eb1ee439142f1829e01aa175c2d900d5098604e806a84570c141758d82839f176c492415585ba213a099c039070503465aa931704b901ce02b929080d701ac099872b02aa03441f485b70c8a12f40e780db00e6199488f884880e70fa42db806b039e036c72287b11f360bd4099872b02aa0344130822b14f2278c8248a6100e629aa115c3e90b6e01ac0e780db1c8a3e1c40287b11f361914099872b02aa124406841cf87d204cc395815501a2098402b8135023e04740e788a3114225ac04f8a61013641ec1a0913514d5073e099872b02aa015c09a811d08e220e441b811f00d60fa42db864501a20e0403781cf2786259411582f112be258404d913520f5073e099872b02aa034402b8135023a01bc1f481cf0b6e0e044f186f3224e42e42e0895e88e319dc1f4c1330e5618cc4b3806b04c229f4348815505da42fc39c882f0d8a16f423889e307d229d43b48a6688e304cc395815501a201bc238866f07024ec452e463388e219bc21f81330e56227c44d826114fa0bd40aa80d100ae04747e181351466036c01c864320120d9c1b4882701c6299c7c380ad23223e4c52e447182661bc217ac1330e56055424980d082670bd423882e700d61a4416289f902650bd631982f502a2259a319c06b058a0bd44b3901700d611c434882f50c6631dc519447185ea098453e42f588e20a9c2db826100d6015c96692d712d61cfc40f811d0f66496c09a42618f7a0bd439582610dd21bac03587ed168625923f6c06b0f7a16dc17a872b054e1f9e1628bcf25ad1ef617a872b04c21ba4375806b12ce29d43c5c2150ea51bae0358057023a05449cf80d1026a036c3758a33058a0b7455746eb80d616dc189ce450f16206c96b426186260bd4395826112ce0a9c03585b70c8a015c162869325ae2f447738f271042092c3c08133240638b2130c2f50e5601ac13086332599098617a872b00d6015c16282df04c10bd6375815500ae4bb40aa86eb230e4ebc33780d11ffa0bd44b387bd14ba449c8d647bd89aa03442168a6885eb1bac0aa82f509aa03447fe87bd12b2027c515842d068228b23dec06b275e19bc375934708ee055402b91a501b604d425b91528f732c747f74753858a37a2341cdb10e464cba2dbc1cf0cdd0d5e5858a8d105219048018a3511d1073e3a980d102a21ee4395875301a21a0c035895d054e073c863888d0e7d073e3a980d10f721a0c4ae872b00d61a8c24b8965039e133c3d184170b6e257c2c882c5101d073e3dc872b0d0625943a980d112ba01ac3518057099a073c1ab85b712be10a41628f1086af25741ab92aa839f16444af812d039d1ee63a9815501a11e5e153888c8ea7125c1ca81328e7f05444b546838d061bc6395815501a20e0436dc5bb01d64aac1f88e3c8d072d0c035466f80d619bc539868312c61f6c53746d7a0164304391468394de1a0c02b8151023a04d4449889126ae0b6c06d80d100d619bc5398691216220a480182a723651a0e3378a730e5605540688a6f0d06258c4118a2f223e460a341c66f22d519de3ed806a8cdf19bc39581551ffa1bac0688a6f12c6135404f8141085a0d04531466f80d6015c162866f12c6054408e80d1026a4e7c24980db153a28ba337c06b168629ba327c2a724f5150e10685430b4917c6671818f1cdd177e2ef8ebd1d8e17b476445df8bbe17dc2f88ecc8bbf22cc75f45a59c0e17d42fd8f4e8a8717cc2fe8f4a86e735fc0d78c42867709740eac1d50d790ce60e886bc860f12bc8ce869a84331a6c8ef41d7892a0c1a0a7c1d7029e08647a842cf96ae027c59b4289a5b64cda0ebc14f03ae0b3c0aa8cdc848b0a241224335813204b44ec42ef81321b6a122cc2b2655087e15490dd20d1075e2ef814f0fce09143258155059e075c5598979043e2ad41778a9700de124c21592cf218211ac3c883970aa22772177c95b213a2a7c55287ed0dae04f210fc1550dd6461c33b8a9683af091419d81d7156e45a44bd41d7829e1f9c122864b0676075c04e89c706e6053c3f3864b0676271c24a8155059e38f453682ef0432191419a82db043e0ce42fb926a83af053c3f382450c960cec0aa895b138e075c1b9c0db1f7e03ac17741d7829e1f9c325833b02aa256c4e3849b09a2105c1678219066a0b6c7d788270f3a2dac19c88e903ae19041a485a5154225c219ccfaf10561c6424a8a6d05de3efc3228ab1043e49ac08285f901950bbe0a0809f12e909162ef864f048a150c3758372848b193c0a787e70a861bac177809d165e0ce412289c10d06200a19cc09f23162be2177c14f0fce0554167895b213a2cbc17789c104320cd416d833885df027c59b82ef1641193e04e814f0fce150c375864f0cde1bc434890e9134226544db84bf20121644413879d16d61a9c320928307ca26c2378c14f0fce2c5c59a8b53137e164437880db2226)) (q (ReplayFast.packedGroup 6 0xe5c06286c90a8e29fa0b7c15104c205bc376808f23de2b8a0b7caef15c21ba48f740b1880a098424680b1094a15ec5778acf0bae12ec1a5816f15b115ee0a8826126ca023c56d8a5f15a11296561808f158902c6246843f0042036c202815104c217a402b80b115722b0c46288c109761bb4844936509aa11e455d84171f220f24050810b0bba044e35e868f0c82467c89e91970f560d3c1a68113153628848db811902360dc42e287030fc21652058c6650162008406d840504c21bb42bd8acf11c212ec8c8834b068e0b6c25240b1823a05442698479028e0b6c7c8808509aa105c01080db04c21ee446480b08f73199425d919106961292058c0b10a491ece0378aba8f1b064463a4767947e2af23a3c4ff0cbe096a2b3c06300490a7614e85668de72eec5de86a51769074e25784ad0e8e074c600457b959e109c56144578af6361c67c80bb189500467c08011171d10ce3c68770885f30b405f8c928037176c21a801b0ebe10441ea841306f60df421784330de6058c22b80990ade0092292c0e701c6009222bc6ed02c6086c04c8525004a1d9c071822108ae18aa3d7c057194e200405e8d0e8ecf03b44fb456fa5e20ab2292c525001e15ba34dc71f1972027c99d422f93fe25248ba89fa803702d400d822e8cbb30ec61f818b1871006e04c92f1003508be0dd82f10386077c05a85db086a0024316862b0dda0ab411785bb08ae00e4071801a845f058c2658099025a006c22b825504ba111c32e80d5045e46740bd45258a4a1a6a3afc41308ea133a02dc08500b600923a3cc1b097110665ae84b8880f106479e43d7880e0f5a39fc63d0d411cae0cf8c988d871c3c36181a91c251bc6136826b04051bae18282028d8b14d429d82028d8706bc387467185be1d1a2efc69505c909a6338853104d103a6074844101da13cc02e84f88b4b0b1478a459b8a1e166a0a2c42d0289150e2ef85430bf2169234dc51f0c5519de02b8bfe8cdf015c6e2464383323942319c0e30155075602b931880d707540354339867201aa009c01300d50cee19d806a8ae715cc0354335866a01aa103c20700d509ee13d806a8c3f355403542d585aa01aa2f1c91b00d5138e271806a857b0af403545dd8f5e01aa1a2c34500d50d0e1a1806a830f061c03545cf9f4601aa0e7c1cf00d5168e2d1806a839b0734035417182e201aa0e1c1c300d5072e0e5806a83a307440354099813201aa0dfc1bf00d507060e0806a837706ec03541b9837201aa2d0c5a100d5086e10d806a8b5b16b403545af8b5e01aa2d3c5a700d505ce0b9806a8b6316c40354219843201aa2e5c695076516e60768ff883ab075412d45b781c616ae05584f2854b0a9495b459f80ae04d226cc2f1130d0bbe29d84d8800b3f04002401380260bba183c013060d15ce00985ca8433004c10c424580260912057c013015d02b600980ac8abf004c7fd42078026081a1adc01306b509ee009827a8a07004c2cf4501802630aa27ec01319a913e60098f0089e7004c69a42d580260b52275c0130b9d138e0098a54824b004c09242fd80260bf2221c0130885124600988ba857b004c15e444b802644fa216c0131f6110960098b72882b004c99943c5802639b21ccc0130d850d1e0099356868b004c2f143438026448218ec0130fd10bde00983c485b3004c2ee42c980261a6a076c01301d909960098c6283b3004c7c441cf80263da20bdc0130a050096009802482ef0bdc0bb81a7035232da0bbd0671c49053e0bd828e82932f6c8518b82827f1c6c0624133975a12e2085c5ab00d5027627d84ed09a2134c1f98176812707640354067812601aa011c1510266008602b81512375006e009816300cd004e2b98021013a004c00d90d700ee13ac27981490abe008c08582d9029e01bc09f8ce3063a24e20a7c09d0042435c01182c9120104fe085814905b210ac037810b00420274009801b21ae01dc0a48057004613e42758cdb198610b435285b319c9042e010809d0026006c86b807709d613cc0a4855f09fa008c32f83431eb2339c7a2838d04ca240204ec021013a042c21a888a82170274275802309f204fc2d9409d90ba052404e83990c3d027604e80230292217402b84fd09d6197c01084e30216053c47c8901120a164416482c51e41053e42e81490046042c1a1814f127224ac499854d069610940e78f38829f027402b8343058a053c2c890251e120d2c494414f80ae13f427580230cbe0d0c49382d91e15042e275802109c6027402b84fd0046197c48a83451222243c476854d058a3c6a04ec023013a0bc4471409d85e2027408588de813b008404e814f027e0bc4465413f804613e4275813f10b9053e1ec814f07320bc41a3439989d600843e684e2868f237c46988c72062236a0a7c0210bae10d449285bd0896053c37988df11a623ac46390cb0ece22b20a7c44b004210d41ec84fd09d6008c32f834309f23d147a683dd1eba16e40a7939a868b2c94488431d8046153416442d980460c7449841cf9bae13347a04149813a0082011c0210046027621a81ce8047008c1788491013a24f44758977126d027601182f1013a45a446f409d804645a41cc892880470bc4011849110b22114432926905c220bc3c0885900d60274426814905b2193c42a42d980420d1c1a286ed086a466479741498042) (ReplayFast.packedGroup 6 0x84c56e43e593d2085450a435d8c1a156c914434d982a30942878c250bf22dec19cc56d096233c43ad87090b2a1bcc0e981971f590cd621b84ad0b0a0fda198c26d247501ee0d8807a85d71fcc03a42d188fe11ec223856685970d1c01042c1863a420401240918122475404942bf85ba22fa148d191203a0f9213dc5910ad6164c96485c884d32a9c18b426785be293212cc261066908ee1758338844f00bc952405b82c2016a111c1650c7205ea0e3c4930871054e0cb8556828f026413d413b82c21402097c7b10f3e0d2c25d8db282270d2c20340b396b64cda058c069206e01f405580b104c202cc38f811312aa252c4a487e508ba0d742e0894e822701a481b807d025d02ce17380b3027602a499b8b1d0eee044c15191b4822702cc09d8069206e02c413080a905ce1a6c7bc89fb275a281a059c069206e01f4058826100ae10d42678489028e0b9c07880b30d36330c66d8113061e02fc0a941138d7e45d41178427140d02ce173806900da02cc66581e90225051e0348435099e11d481b807d015602c42ed840d0966086c2ee80b312a904ee034903700fa02c4130821b01662534508809f140104be10d80b2815701a4055903704c23382055c14705ce01a481b87970156098453681c708de117c235813b00de04ba09dc26100ae050421390d1167210d42d2412f85ce04bc1a5842707261e443c98b1d0f3a04ec25383e2838f4b3c0a3c069206e1e5c05580b104c22684213821b028e26c453281c704462ca421a86311e79088e2498427112e1e447dd82e11f51071e249842708de11ac44b879904762bcc4a9414780d202c481b87970436051c33081c70166254a0a3c06901621e5c13089a1219a10d44d483c9206e2ca424b84bf043602ac2138691220a16f414886230c820b84162877280d3002c13382610dda051c17082270986015c34a90c100d2045c40a876b04d212fc1628d0322be2f2433882bf058208343208589052a088c0da928304b2024c5aa812d1b722e645e14269a1821c8c37680f1259e117c5798a2284cf1bb40a382e1044e26f434a82c513f2254a113c09f054e223495b820f12a9051e0058261028e050437682271342268c15382e11561089e8b48261028e08960978140828f1bb41308397028e2ccc4d0869105ce0b144fc8a06828f0e5c37682610f2e268c9438a8c825f2db45034113886a176c3af40b3841e417a055c00b04c2265457b84bf011a2c249418641058a0cc2046cb6d13f5002e010808d02a2101400588fd0072038c0b7400b816602341cb80b105e2002c0108039080a03fc47980aa81ff008406d8312818745ec2298309232502ce046839701621bb417880210072101448180ab81c602ac07f408d82260e5c05886ed05e2002c0a8840504c202340618b3301662d2a061c02101c61bb413080c301ff1bb4010803902a2019c07f40c381b60284061812f1225030e050803901b602b40978b210842030a097c427018503fe7c884f301fe0ab43714125884a13ca089c2f1001605442028057011a0b146cb40c380de0a9c06140b182a247bc0588405011a34aa058c0b105e2002c089811d02a2134c23c814705b6122401080db080a098402b8313024a2be4047810b0bba1af415384690d1e190495b90871be6476c10787c4824b04740a884d308f2051c16d8f910912008401c80db080a049409789030c6504be02b810b0bba1af434786411d9e42c2092c261080a05448c681250976134c23c8f910142122401080db00ae0a9c4858b1902161af4320919f0eaa1eac2368b1a824b2c0c0478b048227054420286e681630544202808d1fca0984202815105e2002c8c6812523de134c23c8f91014202c421f802109aa105c24480db0bd2015c57b88fb11fe2c0458a84bb0792023c08585dd02262c5a092c15123de134c23c8f91014202c404684d5082e122401080db00ae29b47f28af716020f240928725232a3422092c79d1f0e0f9c8cf86a51b8902ce0378b8081632c240a08b4f1671002e0a8840500162b0405980b115d502ce1308acd0dda4d948f78ad714be2b7a058c15100160474058807315bd02c60a8826100162b3425f84051582237461780210072036c224919106960d7c3d8879f1f0a019c56b84f3086a02cc86a806f1999002e01080db01621a8c1658449001645ec8c982db052a1b8c1a3400b8042036c05882cb1c8a1eac21f840504c2002c5688ab90dd2175c0978ac705a22a0a005c405004200e405882cb02a2002c112834b00ce089c4738adb085a13cc0718124844f10141308021007202c4165844906be054437485d70f6602346684225958a175c55d400b8042036c1658e451f0e20143da823b0f561d9432284bd091a10fc202841d0db20f2489e8ac5118a23044619197069a1ba409783470b1a2a0416d8693054203cc33482670d122a6c0878269044e089408d800a8597054408e83ff00e604740a88ae30dd20b2a1ffc021007210140a88261072e05044688abd068e0b6c7d7882b0f4e0ffc56984351b420214059852487ff05bc2b880a101f10e5e08e815100e505be03385aa816304740a880b102de19941cb807315c10e5e202811d02a20984376908926ca47bc23c84890ece05045698abd1f22051c03783690792028416d83ff021617743d287a90f4e1a3c3ca871d1056))) (q (q (ReplayFast.packedGroup 6 0x3c5a0efc0571c56142c05e816b0e76015c0f281df1cca0014741450180ae02f42809385197d144e75781e51cc9140602b85011d5e02f471581e51cca144c0ef8e828a27063c0b4c029000a1cec0b4450180ae0fee0608f1085f31cf41fd40bd80ae345c05e82f9197e015c05d8eae87f7015c29f816d1e2e2e2c78443a580f23b8a17cc057017a3abc68b82f9017e3c4217cc057017a3abc68b8e2b05f23994025818b243e1d2439e816d1e120eac03e42f980ae00c405e8eaf1c56250c96f8f1707020eac28581a324463c243e9802f261d02f602b8d171c56300c05e8cbf006207047418a390eb23ecc3a582f91e220e941fd8e6512864b7c03c8f1707563b8c2858f09034e494a1fdc0572442064477b8f16874b015c3138f2285f3015c05e8cbf03823a0c68b8a390eb61dd41fd8f170eb21d2c7d980311c563c8c17c92df0762140217cc0571a2e16f46018e65041648840c68ee3167a4dc47e282f9074902f603280571a2e38ac65f80bd1e2207047418a390eb23ecc29f8f17171614061138f0889fb104420688cf08ea049c26844c380ae36f2167c2cf13810f9e02b83e68337066c26144538d86114a261d205098616fc62e44c383521f8a03fc031010a01fa14fc29f147112f625e8f571ea617bc76543eb928238921ebc3eb07ad12f67ad8ed10bd617e476944a789da13ec2d9828e894b23649a8831688ef394c72b84cd1ab104d623b912c81db019c0768134891b308c5568be10bd62f92244c0850e2111ce5aa895b0ff111b61ee814084a741cc63385eb04a6354a0cdd205034e066a22eccfb19fe17ac67e4453995e47e462e444d815a13ca222c1bb092110e613286e0884b09ac1824293863a0a4a20ac7510365101e28a85171e7d10166058c0f0bd63032147c15f02c6024a123c28f048d009605792fd004904d609a91cf03b10fde37291f487cf1bb435e435d815e2e3a17ec11d05f9035e32680d718f90d3635686a0833b06746fd433982ca1d1a19ac3351c92063c644433583520644635428f851e39a40c78cc6851f06a43c642538352064463d42479c62380c0ce8c6083a738fc705819d18d1066e0cd81b118ad06f664a86431d3905c62c085750125053673982b51d2d052616282468107015c8fa407f80a2009201fc441007d003e220800f007f09845aa400f80ae01fc11e81cb001e2f640a48bd6801f015c03f824904a608f401f81710b1205cc0af84b1088a053400781ad0356064c0e986f30a7605ec04181bd037648a2041c08316dd06f691e81fd0e81003e00782f100fe08f41298057088206f40e1800724ae0ce20dec05700fe092411e81bd02e1053619a805700fe0924129823d001e00fc0b882f10386001c0a681bd13dd053617881ad035606f4567814d056a2fb45f88b5f07ba0edc5f7414d97fa05345b283dd076e2ffa0dec30f025a2e6a0b8cbf717d6052615a81c3000d003e03f823d04a6092402b84af0d76003c003814900fe08f4124817108fa11fc147818785e20a720b8c4af00fe015c12986bb02be11140e7847b08e614ec0de403f80fe08f4124847d08fe00fc3a0828f02e207bc003417180fe08f402b81710b0a300a0a6cc05088205346004171856a16145f9414d835a495a01fc03f02e2001a01fc1cb02e60bc403f823d049200fc02b800f18062f8c5fc8bf3061e061c0a68bba830f1114223818682e301fc11e824902e106f662883c082e3015c178829d02930d345fb407f82e2015c03f81cb17b101fe0a48171047e0f9c749807f000d05c60a4823f00ae0e040af817107ce001c4968585037a0edc1ae8b8517fa2ddc6018bff005a143c67883dd228e1d621aec007047e0ad45ba80bf17dd06f62c281bd06ba0ad45f68bf117e62ecc284856d0bf2054a1aec15f006a111c20241bd9802300c2fc85050ada054c6288bb482e30f9c0a4817100ae092c4914171800e05c41788149047e092c0af844708fa06f4042805b09fa0a741a6c2b517d506f60a4847308f60f041de815f0a5216141ae817100ce0bbc1684149839605241f38057171a06f45b7834d046a04145fd434d800e0ce660282b517e906f60e58149182a0f9c0038be700ae1614612850f171a00b41c0815f125a2dec67887590f0e0d441ee8c19076e307c628834c82930cd422081bd02922f6c0a08057096216145f183dd17be2fa42668134837b0f9c003803b00ae057c257847b08e606f45fe82f10b0a05cc35d8c130a1a1a941fb8f6d0fb23f1c6788b79125a0ce41de43f7842a084c4f74339888e11ec239892d00b60f045b38bb706ba0fda0dec057070206f45c28ca50ee21e147e3805702be11ec2398339077a2ffc49680bf16ed0ce61f3800700ae057c220847b08e60bc42c2817318060f94678835d16ee24b41e041bd8a260f9c003803b00ae057c25782f10b0a05cc19c86bb037a1134352856d080e24b45b88cf10eb61c242cd859507ba17e45c383b71711101e223847b08e60f041de8b5906ba02ec5b8805b16fe0fde0ca911913dd0f9e19a91a2867300ec02b838102be110422382f10b0a070c0b983e7125a0f941fb83b70672101602a83ff80ce009219cc00708f611f419c854524510ce62f48611184e0ce45be43f7895e12b4222847b08e60eec20a85870c16133a1f3c2f1088211ec23983c1077a0d741f2c3e5041e) (ReplayFast.packedGroup 6 0x25448188fd0db60c4a1cbcfe102190a6e0338090845f02541cb8215045e0b741728995092a055414d87790c822dac34f9283132e4b5c4c8422f845e0e5c4b788a900460b921cbc095042a08bc1cb8a4b152d0e5e4bb809485cb02540468397011a08bc54c80950532241c4cc815104c20b2c033809915f60b6c2798429042a02843bf80c6845f023411782e5012a08bc0468397962e1cbc4ff42e5a03e2662117c095045e0b945a1845b02a20b9404a82a7045e0e5c7e6877b0f86400c51b894888b708bc04a82e50bd24e7c15383970d261b6c4c8870d17a10ffe2c88096872f0b1404a42e585ca0c044ca42e5812a1e2c117d0cf045e265c1cb939e845f17a409b83fe811b025422d822f0a960b940468b088a970254934882f0f020b84327822f812a152c934882d0d6a08bc05888f71fde264c335c09900ce16dc010454b812a02c4587445b845e1b6a172c2e513290ffe04a8b15132e4534998427b902a19b4335827b17910fa61628566845f054404a822f0162264c8b48b0e845f02541178895132908be07880950d7e430410a92cf0e46117c579822e872f05444cb42e5812a085434a82e51a1102561788261157202544bf807115810cf685f82ed07d102b6372861e812b0bc40058abf11860b2c16d80210072054456080e3067a2b1404a8ab9015a019c27940ad814202b494b80c2812b0bc44618094867b0bc40a886db157a2b0401080db273e2a0415091a519b22b0a09cc09907fd03fe173868281bb265406e80c3054e03fc4c8813913320cf4852854b12dd0cf606e80ff054e26443f38992827302c419e85c3132503fe15380c30042036c18980ff234a2c340588139160d03fe07f901f15250c4e01080db02a24e7c1cb831315250e5e01080db054e12548d288f305960b6c1abc2c50e4d084603486f481bb0bc41538495092e1a8c06180dd04221bd49c189991326170c22d91dc84230e5c058899881bb0e5c07588e90c82125c16280dd12de42944c982111291030e1788abb0f6a2c0c58082a701862c141ab898f0042054406d939f152246940758afc86af0bc455d87b516062d0c58040c385e22c043da8b031576030c4c7905506ae2bf2061c2f10f6a1afc55d80b10dea2c04581802102a2036c8f780c315f91ed658087b5131e027c1308af08f6b0bc455d82a711de002c01082cb15fe036c16d821524f61dec801810d152242ac95b8b048f6713342a247b18dca133a24fc0f3093d0e2e30a861707151e6617882ac8c7b18f431b825a8de7050c101438b8de615141c58566853b07cc049408f85e21e644ef89d304c21ec44a2808f13ba0a744f080b12356192a3d8c26113ae027c4ee479f80ce054405b809909e51e6617889d30f32192c10a829d055a277416293310b3605444a2479985e2274c05889e1218e1ba4156829d13aa01f481547938a561a8613089c28aaf0ee41754123812e155c2f586a080af015c09144a780ae129a076c05701d90a3e02b828e84a3015c128478d80ae37f20dec057037905c602b81708123015c048459980ae1662035c05700d51e1e02b8bd28677015c19d478580ae471a2b9c0570ae5086602b82188ee7015c62f477180ae24722cec0570b391dae02b8c9e8c3f015c30f476780ae33123b2c05714ad1d5602b8ca48577015c15d432d80ae0cb23a8c057111d1d1e02b89ca8e83015c723472580ae3c4a38fc057254d1bce02b8f0c8dcf015c6dc46e380ae3c12364c05717f91af602b86bc8d87015c68a46bb80ae3302350c0571e491a6e02b8ee48d13015c6e0467580ae2ea2338c0571a95024e02b80928cbf015c5c2464d80ae34a2321c0571b2918ce02b8d308c63015c5ec462380ae34e2309c0571a75184602b8b9a8c1b015c60345e780ae370a2eec0571d55176602b8e268b8b015c65d45c180ae357a2dfc05718e516a602b8d808b4b015c622459b80ae36922c9c0571929163602b8e808b03015c6b7457b80ae33ca2b8c0571d3915be02b8ca68acf015c78a455780ae3c722a2c057198514fe02b8eb28a5348b4917409b80ae36ea04ac095013616aa17bd1bf02c2016c17b451382ca096a281c4230ce90fee07c81e9237d007e2ec85030436007a1fbc0570b510e9611b886e85f3197c808845883cb015c1fb40bd85e21bd204bc1e500ae02f478f82f91d5e3c4405f8d17018232fc028809703f2024a17cc2f100ae0be465f80bd1e3e078474183a51cca072c715818f03da1d5c68b42f980ae02f478f82f900ae3c8c02b83a51cca015c0e58e2b006202f478f81e11d06300c0f68d1700ea01f41fd875703223c5c29a93710fe63cdc36886f50bce3dfc280c4b3213d0fee02b80bd1e3e484c78b81910ead0e9602b80bd03ce3c7a17cc6131e4502f602b81e51e2202f40e58eaf05f202fc68b42f980ae02f401d82f9246a32fa17cc057017a072c75781e507f5077e178856e817b015c71580bd0a02077c17c8cbf00a2015c6018c311e2e06440d383a51cc90be602b81a1031e144a0efc057017a14040ef82f9197e01447578e2b11623c2428b816d0e8a1f048d88381076e488c78b42f980ae14a417c8e648a53015c05e81df03e2024a17cc05703be3abc2808e2b05f24c1a0f2c41710a1077e02b8e2b03be32fc28080bd03ca399491582f985f21d220efc057017a014428081df1862)) (q (ReplayFast.packedGroup 6 0x13420bfc0130e4d041e32686e70bce1d9437c83e50ce23f442d44057900217140828612802304b40338261013213d42b283fd1e6e015c272851b0a3a147c01084cb099a041c00883330f5a23943e8871103be1eba008c4cd099604b4175938502fe1b2c368801118f905fe33e81358f0e0972083c29504b901c621484231401015e2b284f5025a019c1308099001a025c2b08fb90a7214dc29d805700e24ca41d68f8f0c8213e400981870f32188c34d88010ade17b4060870d0c9606f40838687143901c629c84cb1741015e29b8556801b0c84093812d001a015c28c861503a21614130806700121dbc3598091138647dc2b288e5270a3e0a02bc61503a21104318876107ca1d5435990ac801b0034190812d024e074401084cb099a01c402b8599026a30dc195848880e342bc03e837902fd00360e88609001a098485781c924850036304861b0642074402b80710b32202423a837506f2002490d800d0de50cae23d84410ec20eea0bfc32b07760fd40bf89c30d661dba006c32100ae05841c5800d002a005c2668b6887170c8402b81d102a230dc266921b0b31015e35b84cd00ad0c860e885850b5219c4190876b07ee16943b3802907e6186c00485810716130c2858a450e761d147e087bf0f821e0c2e081ff0d1217cc91183f91ed50e2e0e885a9064216943b380090b0202641f983f70b0a19c440c86e702da1cec8fb924b0d1200142e0432183a216a41908615270a15ec05f8ef701350c8603e878b0dce161433884c30a1607442d4838b07020984033832102da1d143e092230d1215d430483d70eca1acc2bf43d78c12184409490fd07ae1b3455586af050242747c6478b806207442d486b70756026c05f92350af516763058c5a87ef16141fb924b0b391dce2a085910d69194e4ad85bb0ca506f60de8fd10ee51e1e138825a80e301c4172438b8ce2068c2614071871601c225cc4b70b3d015e1df8057003d11ce2dd84728123024c04886af09710e361c6801e8f03001c60482b10ced1dfe850801e874b30dc00f4245848a0e942924245813209123afc1510cd51cbe1ba801e8e4f1e640c3859a81d3126c00f408780420544220849723de1b3c369808701d110960f285890d3e19043728f9f062e19843bd877d10221f0c3f885bd0d0a18042a68417031b401400f4077a5e204e200ecef3031a39aa00dc01b003a01dc10d809285e30bc421243e585e20f92386c2f1159508ae178822a8deb0bc45cb452985e214a2378c2f11b6d1bae1788bbe8db70bc45e3441f85e2107a35cc2f10d711b1617889188d6b0bc4470468385e2210a336c2f1107d196e17888d68c9f0bc4466463d85e2210231dc2f110d118be17888dc8c3b0bc4568461985e227922edc2f1158d175e17889808ac70bc4566454b85e22a0a2a0c2f1119114861788ad689fb0bc456944eb85e2279a274c2f11305137e1788ae289530bc454344a185e22b7a238c2f111a1116e1788ae6886b0bc4575440985e22b3a1ccc2f113d50e0e178894686f70bc44f4436b85e227b21abc2f113e10ce617888e6860b0bc44c442ad85e225b212cc2f113090886178898a823f0bc44c6410385e20c1207dc2f115d903661788a8a81570bc4572404f85e22ba200ec21b003a10d403b836a8077195c0bd401d85e2147c0af85d7086a086c2ed801b00760d74223801d138a0dd424d8541055a2724375401d8036176c10d815f003a013c102401d8436006c2ed843502be00ec1ae85d7016e0bc408f801d002e147c0af85630d8a149407d830480ef1614178843500ee1854303875f09aa006c30c812d021602d40558143219a175c2678479045e051c7d0825d0de20c12055c0770c2a435c30c801b0d8a12a203bc077043618ba03bc0770dda182430e85d7086a161406c80850156088420684b50206132c2cf80b50a49040e21a8077186e002c3048221081a12b42eb861d0dda161405580d90b4e1adc268812d04b20ab431d848700b2040c06a82bd8f320952156c01309d6121a12cc2f10b0a169c15e82f904ba0ab40098b2a8443175c03b861d0dda161405580d90c1210d41bd8409057a088425b84fc8443102423d8475086a12e4268812d0c7902ae17881610f8e220c43480ab110d03661788585086a01dc61b801f0d6e015c37686090c3a104c2088c8706fa0dec25984b501b205843e38883058a21a206cc481090611d42c285a70b420af412c812d0272088426f824d0446036203bc43500620ce43048077067218249c289c480ef01dc873837d08250ce60e8862e8627196c35e42e5877e007a117c4ed02be0ce2108c69f03ca1b94290844281bb25a46c140c385e2084204ad12b003d023623887b3000501c63c3861b00ad013e94f84e90a76147c0bd401f80e2013c250804f003e01c4423808d0732265a046c01f009e01c404a85d701b9013e1178b0f092a0254027864b05ba007c4c980710042336406d83571621013e117801f13260c04038401f803e08bc0278b11012a2d0c587404f845e007c47b834500e1007e03885d70186098404a801f009e119c5a18af6809f025403885d7018602a493b87350e32098457c841d009e27f200fc0710bae04dc00f81e480e30bc4046826115f60b940388b1685cb02341178b1300162662117c2e5045e00840a8803907060b941178cd902a2) (ReplayFast.packedGroup 6 0x9841b043b5843600321d8c77d075b1c64065416f894a0c5c22f9084821b1cbc20940ad803e4a6c1cd400d801a054401080db0072038c80f864b02de02b4006816502c624bc086832d0e460c0c7dd92691269021e04382ca863f03a49c140ad801a196c3af404f8e5e103a006c00d04c21c32006c0ad009e2d44056800d022e0b7c18f8a1e81af049c06b438b87160e0a0a9c5f902a50cbe197853e869b18dc1a64357807a0d5a1d5c50b080d0ea6234861c874f042c1f3438182be144a1b1c38106c50d7e1c0835e873f0e042b2401f8786007a1cec3bb003d0e6e1de801e87330ea400f43938756007a1c6c3ad003d0de61cf801e86ef0e7400f435b8736007a1acc55b003d0cf61ac801e864b157400f42f58772007a173c3b1003d0afe1db801e85170e9c00f427b8932007a103c379003d04461bb801e81ff086c10340ab85da172a027c00d058a2d0c52c8de8801b03fc26c800d0c9626dc33480ad13720efc15f90070516007c3bd8a29135d003605689b910a6013c00f800d0cf202ac4d7835b133e12fc26c89b7250619042e9881f1036022c3e1821f12a102ae26c89b7015a26e4453806d12a1013e02780ab135d03fe05689b9058a1362055c9b7092e0e544a8404f80de136405689b9114e26da006c261015601bc00f806501fe013c0568a1f07fa0b1461b800d21ad02ae02780ab054e2d4c02780ab054e02b45a88111009e03fc502887910f6430419e92cf058a119c13d4111809e02ac15389b68157013c05582e70222267c02780ad137202ac94589b68223123c08842e7809e02ac24789bb022303c417a811081ff013c107806d054602ac24780ad01fe26e44dd86910dd6129207fc04f16da02ae07f804f809e02b422d84d90fb602aa07fc0ad01fe0b9c5a48b4707ca340a173c0f1015a4aac94180bd0692190486684171fde1cc43998b6b0f2a0b9c3d1801f00de124c1c6839308d64b3a173c3c5165a457c5a840ff815a26e44dd8797136d02b607f80ad076a03c40559069073102b607f83b50e462c7405690bf009d02b607f80ad0e1903fe07f83b5208a0b9c5a28b6d14390b9e0788261078903fe37282e70d7a16c41da8ff30d2e1bac07880ff11d20cec14a8325078b027c5218468864b2d141928a1c81ff0b9c7f98697076a1af42d880db01fe41141e282a314390f161da82e70d7a16c47f9869701fe1bac1e240ff81fe027c23443c5968a123c8d042e7876a0f1420c904516a62d14173843f04c22cb425d843121ae2cec1e485ca88632cb45a2801f22660d2c03792f888331904546809f07f3098436243c5876a187c1fc83c5013e24321e2c3c5075d0fe64978344876b214c1a289b709b20a9c4dd8bcd256d0ebe271808285930ed43ac41d383a617c40d484c084e310ec00f426f8c821a7a12dc437003d073e16481cf213d08ce2fd85ed1d4d01f603e83af07560e3c01b90a10e0210643cc8037071e08cc1d583af073e428438084190cb2427c257826f07f2096a137c27104dd106632c825d07f304b426842338466428495e43f79c42397473d87571a210fce0168788877f192c14c82a101550e3e5aa8cd311090e365a989bb255a013a1abc3f10e010c362148423163e1b144cd91750bb50bf61df838c857b1254154868c82ff10c400f417181ba3ada0b4c1bb00490326801860f21de0422059c0a9123e440c05987a9061a1c74064413380361ba45a0407f9a8e30e405d8ce880bb18ec162888280b7191c62a402589ee009402d80930b46139c808810680b713dc04985a3004a15dc2bc805b024e31e4484932d2602096a02dc4f7004a167c76f82bd004b09840b8806701320fdc27d802525e201fa012c3f9012600942d184fb04be15dc2bc817102d2016c2238c7880b7049c490809902720d7402d805d02662bd4564929c8267049c0018133024e248463c8ac91772305c3b0838f0a2e30420b4c3f90132009427d817125e204e41ae805b00ba05fc0018d731b0e378c6a78d63034205a20bfcaf50936194a012c0930b42024c1f985a309ee13bc27384fb0abe15dc2bc8171004a31e40c1820505fa02d40bf843c85fb13ec03b418381320136033813a804b13ec04985a30132019c273804d07e613dc277855f04be15dc2bc8171088e110409c82fd004a1d840c1924306ae0ff40c1820305b6085409e435789622ec45d38be517b6106428b838e827b13ac1c1813d06ad0ff65078399143e28142338950809b01341fcc5a101250136049817100ce026409d804d248642ba026c4ef009a1f1a1fbc13b040901ee229807b0e1e1cac63243d78a7214d420943c19bc2378c2f78d8687431f5479d42e985ba0ba41c1438b858a25520bec5ef02f90dd60bd814f8cf6053a1a8c5a90b4a06bc261432b8e061d343b1935903010c861e0801e84c718cc08285708393435c00f41538a0a054a0dec1f9012505fe05e9186820f1e644524011893601f2007c53103224712006c0110c2204b432f800d012e0264130844125361b24016850f0aca0e040078675044e1d0c3e4835107ba133433b40118aca126c27a8011020e098c39380132339041e2b2838100220264130800d012e4a6c373850f02fe1f2c8ce81bd0ce2009c2408107213a04a426887271dee097c33c85a51f1a1a241c785c1050a09e412b417f89ea05fa0dec5650742)))) (q (q (q (ReplayFast.packedGroup 6 0x57203fc07f1ae6026c15881891b0e37240b681eb1bc505b60ba8d4f006a375403f816d0e7635cc00281e31ac506260c4810b001a062c6ef85f31bc601fc0858d730136065405e82b10da906560ba8d4f006a375428b802f032a026a0c5c18902ea01fc10680930216353c01a8dd50a2e00bc04d82610316065635182c68317146414092010275062608582150019060e1fa8092806b09840c1807f02ea353c9048c4b005200d40498de10a220d94040c73b1f8e01fc6b9809b247202041588cf903d2372201ac1d10069060e01a821b03a237840068ddf0bd6378c03f8d73013607ac1588dc882eb072c01a41539bbe312c17e8dd48217086c01a407f838200d66c3801704c204ec03f8215001a00d426a80b10dd2282a01ac0170276098403f8427006901fe30c85bb0caa0dea01ac09b061e36ac00b8215001a098409d807f02a60b14004810b006a282411b82390caa290450c41538126005c04d8d4f1bc20c2c16285111b924c6c3a287090b2a15ac0fb8de280ff005c2c2807f02a6025c6d7830f027616146f08261084e18620a9c0170276052c0709018829717ec2138421001a098400d8a00827703a4268407f846a01fa05fc56d02a501fe2c2807f0386367404b82b51aed01fe03f81c3006a070c06080bf0e8e4e14044c43719dd01fe03f84c30c86026c282824b0492193406787930c9a1b9c3b283dd07e501fe12585850a3e33241248451138601fc04b86e70eca11b404d407f8386092c2c28035018202fc3a393851a0233f400b80bf0a3e09241258cc91386161484586a514120f749c28cf6806b35cc15a8d98802f005c044807f006a04ec11a8784802f00d40ca8017006a04ec03f80891aae170411a82b51ab501fe01a801700fe06540d58d5c80ff00d400b8d59033235fa01ac08902ea024c0a5807f001a00d40c1859d1dee0f0431f8d8d0bf637ba0c1c08902ea024c0a5807f001a00d462d8ef7095505d603f800d0426052c01880350a3201fc5c88ef71b0e05d417a8cbd0ac105d603f842b0019052e03f800d042630fa03fc089002e01fc61e814b0b4a30fc61d8193188608d415a8c4080ff022400b803500fe182c9c2820480ff005c40380890cde35ec03f823510e5022600b80890386052e32e813b8276063c0ca8d468277005c7268d58811300d49b88035011205d426840898386005c403407f802e20ea02ac7f3231d005e00b8c5100aa005c03f81f103f610ec11a871f0356169461e82b1188d01fe01a845700aa01fc3108e7c80ab00d400b853b0112015467684570b0a070c5c58d8b1ad236142b680810a1e48e43ad8709027616542f482ee827716a401a86a51b22363c310802680ab00d429d81f100aa4bea044c017006a48f40e180558b5235a43c282b104fa360a00bc0551a8e005c6bf81a522ce30fa00bc0550b5200d429d88ab011207c40f78d830296068c13681f30312005c142822b19ae1b82044c0350a76024c28c8089066209b497d84570c2e1582044c78500ab00d402a80890276115c91e818304da09cc1964183806a14ec02a80930a320584044813b08ae00940bd923d031608b40c1418b9ada067c6a2413b806a015404985190a7605840fd92fb065a00941368283051a05ea044c03500aa024c30b807f8426003202ac055011200d40f8809900fe04ec91e407f80fe06840cf8c4280ab00d40f8853b03de4d2c02a818b04da07cc0c480170472335c004909f00fe083c14281a10dc2311c3b886f4831701540f781f100fe1dac0d081a3188d01560448035247a00c409d403580aa00d40c58d4322ce27320c5c197031635420d1c2af083100d60d181ad006a06bc0e1832d03fa060c0038430835f06b402a835103861d1c0d781b0834701540d681a3053e065c6ad82b50386355a14fcd9b03864c8a0d8cd75056a366a0d6c2350069068e2e081970985015601a8d8900aa35640c88d47046a01546c48d590322351c0e1878480ab00d402a82350b5200d46be81a3055e09cc6c140558b5200d402a8798834735f42d481a3055e07bc6c1405584da09cc6be82af081d00d602a81ad1b1235fc0d88035187d015602a82c31b5a065c6ae40559b120aac6bf4035835a35241b985a91ad200d41588d82806b00d402a918f1ad236240fd81fd19da363414f8d870b0a1aac21ec27100190dce0e18d48835b352421e81ad06e600d40cb92451ab910f66a48dad0356064c6268c511ac910c603c84258b0a06162a1843083070cb40fd8785034609cc0c28183056a166c2bd842503561d1c4a180bf013510ee0fd832c884b166c0d684c283470cb40fd8425034615ec21bc2b519d5068e212832d0f0a068c05d8746834748f40d193230985068e0d681a3086e35b415a859a886f48f40fe8437056a18443448079053e026a21bcd45000e35e42c280790be610c6315800c884b0cb43c28d6b03f633bc5c980bb1882015491e924d1b36367c14f81ad1b3201e46c9418399de35f405d81832476310220cc1f122ce33bc6be80bb1881103e6e58d4d0346360a203c0e10e5e48d403a840f095a1fca1fed0a500190f9e374818d84e206321f2c39d00fa007a122c2ff0cf209121e2c72f02fe30ca1e1c215077e153c6ff42c18cf20b0201bc03706bd0efe3e19003146d0ef62b482db084a00321ddc055231d0ee62b4800c876f) (ReplayFast.packedGroup 6 0xfc1c9839903a50096034825b037e148c0bf8271051600fc3b0800903a2019c06b91ef004a02442a481291ff106fe220876080bf017c14189da81af1d84096812701ae3fe43588ac8836711042578462820304042438679017902462208091159100ae015809683530b141ff40498986012404b41a1846206ba05dcd83188e02ec67a419d8ec2024a023cf311e6a17ac79940299c22323c74a8d071c9600a4023800e83370ac419a8c59033a383a03dc07b02fb09e43cc40ff97c22e9c0d48b5c81db15cc2f083ae818300f41db408984c20d7a034c3f1007a0d841af85272505015e04d8222809317ac3444043899a12f201fc26116aa14ac021836104f60e3c01f815f250203ac11f80490746483c0bf827106b6015c03980ed09a612e42c281c3039612d405e80691fa60222034c2650da2161a02bc41701d64a0432b823f08a21334034815f0b0a072c09380810336121c7e9801300ad01a6010815f0396019c0a380130172015e0c38249255d01261308b550a56010c1b0827b250208fc1c7803f02be11cc0248057003e120c103814680af133c940865702be491403a92350fe6015c2e8821b0b0a18aa02bc0bd0da21b4c21281bf04150126295804304c22d541b0827b099e4a0432b845101d60e3c01f82e706ee015c0e5804880af18549ae4049899e1674010815f0092121c009818726ea0684006801b06b205ec0dd8489040901262ce823f090a14dc3e586e90c6a4bc412f86610042057c0e18139008a03fc143804900ae025c03480c104c501a62f480010b2616fc35d81930a6605f40348552809317a40d982b503f601240008c9118de07c4651404980da03041c587410ea24b3c02441fb800634dc0828ed6836707ec0d98e7b020a34ba0fdc5e90002320c6358c8d03e30c3c0c985548367030473881051a5903fe0af80fe833715f429e817a81131e143a380bb01121daa061c06d04260aa42a78495033611bc061419b80da084c154854f082a41a20c1c2a712a5052e0c38e4e818706cc169868a817f099405e40018002072c000821b000202fc0e08c84817f00340c18cb1018632cc2f68cad0bd632bc05f8cb50ade3174000820d16c22d8c5c58cab044e1cec1638fc707be0f6c51c80c505720adc38c87ba818700040f8856f0002078414040bf817e052c64240bf830632c40da856d03f6317428880bf0a4e030c3ac875b1f661c241148c3508aa3e2c1ab83d9195a165c91b85f719660bd465740c3830632c46788c2d0ade030c00040bf8ade0aec0c18cb11956066c1ee8cad03f600040ff80bf0a3618e47d0849705f1066e16181fb18ba32ac0178183196214442b680bf0486089c2f487430f920d542248fa1033507fe0cd8627196d066e6578c5d000200342f58cb303ce07b4638819b09ba30b20fdc1ff0add060e0e88000817f0a34000856f017e06fc0ff8c84817f32c405f8caf18ba052c6428261196e060c2f58cb300020bbc2b741f183d632a20c1c0bf195e14143518001001a3db431387dd06623ecc7c582291869052e0e0800081870ac40f48ca8817f32dc13680bf001a0004656842b01d2133c3598cb10bda32cc0f082f4817f00041068625031a15a4130801b195a109c2108b231402176c1528b1e8003000414f8cac800302fc0c18cb3192617d400682fd085e030c049800103e24efa000c0c3012610bc0f8814b018631746498cb1017e060c65985f5001a31c4000841d003613aa0a5c0c30126324c2b7842f061607d465440c3817e060c6598cb10ad6324c2fa800d082e18b421781c3190a052c638853303f600143a787d90eba1dd410b85c70b921afc20e84db0d46030a0fdcc930ade083c0fd8cb503ff08fc15d41fb8a1a1a9437f8f6c8297070c642856f03f60aaa05fc29f195a10bc05f807b0e2616140ff8184817f0a7c6498cad085e32bc1948cb1030a052c0de81c3190a02fc0ff8c70866332b46578cab07120b92194cc93195e0a7c65685fd001a310c2c28c5d0b5a16842d38099025a30d412e8255044614b4418838906c232aa17ec615196d0bd62b78c8503060bbe0f582aa858f15bc3a2870903a232c4352889c858715bc15dc2b519390aae1588ca88307060c14fccb704db13346214183992632b4136800d0bf632c42c28c5d03060f641fa82130856205c6554183992632b4136800d0bf632c428c8183196d0a363598cb683074834359818285030ac464241839926060c2c282808307324c65a856f18ba145414685190c0e00240068213042a10ac2148817065232ac351818324190a366498281996217ec006826d8c1632da124cd13017632da0d7c1af057508ce119812d068e0594196423382c60b2a0d8ce97055e3ad20d7c1af14b506b60b28163057606b40d7c2b1055e39e20d6c16502c6296c15d41aba5ee3bba0d1c0e9092e0d8a0d0ce3b04661274750418d8dda06320cfc4cd17bd065e074872f0159065600d800c8317081c03141898df61a9a0bac4cf179603a20b6c4d1006a10ac074416b83ee024a0a9c36706410446074800b07ce02c426789ad013e04ca085c2610bb602c41f38b228137044400f4081897a18a4006407f875605aa01acde702ea01fc01a808122ce445a040c10b073e04ea01ac07f002e042c0ba8d4f006a37540178c4b02a6063c6b1853b2466009c6f08de50102)) (q (ReplayFast.packedGroup 6 0x1ce374800c80e317a405e405f803202fc3f940599a4634842f58d24809b343475d8e1d08ee22bc769404980a242ec8c7404781d20e6a01dc5370ac10076130801b807a009400d836106be149c01d85ba8037006c00e81e9007a086c01280e9008e36a491a8049003e02b4220921b0a3a016478c85608093081c90d4047803a0094397840d096603a426783d3016a00f403a801f032e147400e801b03d200f410d84f5015e10e40ef88850179007601e8025003a104c208810d07a211d41be83d506be0d8427685270b7100760128da1008e006c00e81c104150076026801b0436003410682db00920074275805f07050076024801b03ba0134023821b001a009401f801d1c7234147028e0d0a66012c51c87590e96060412f80711c6a153c18280a90a4101c61cf82e7000606640384049803607740268047004a00fc024801d1c7234147028e0d0a66012c51c87590e96060412f829700e31e64710401d809a011c01e801b0436009400e851d073e0ddc0d182e70006063c0d28070803b00fc012801b008e01340ee821b001a059c00e8551034e0644074837900e32ee472e82750f3100760238025009a3d247358d1d003a3a34299804b14721d643a5818104be1e62024c01b041a012400d81dd05b60134023821b001a0834012803f00be01c43bb876d12ae0bfc3cc818707ed01c616d8183062d017e52380a90b990136023801b04360034106802508560434026820b05b6368400684230852017c030c2610bb5017e211805d04c201c202ec2a3062e1ddc3bd8b1d077e3fbc4d4404d8382006a024c94d26622842023c0490036086c023803d009a4914006842b004a018402e80e90a3a007a02ec025001a10ac0d18561003d012600d802504360034023842b007a49140748048808f006c0ed81e3007a086c006802503a2011c1dd82e700ad011e00d81d103b6078c10d800d004a015c28e853b2402009400d821b001a078c0ed81d100ae00f4023856080af1c9479482b11d1e3a342f58e90808f068c0244041841208140dc831d020500ee09688e8803700ec00d8203004a010400481848083009402080c1008e09840128041138600fc0b4801b064e4c5422080c106ee0e3401d82090cae05ec29b8057090e04e406a81df0fd5015e22080591fa6467413284910c69006e01d8025008200fc0b4801b0606019c02b844104c200f4060827b00be4e5410284f3021a10b4004805d18fa0614183858280bf04740a180728037006c02bc025008200f41308700803700ec0128041007e05a4033805704c20304904807d04f606141918009040a490c00d80b880af098401280410182011c4e1827b088200fc0b4805f0276433403d80930d6616cc30a805704a901ee13081f5021a31f4367834c80bf110401f8169004a0984060827b008e04ec4e1879905fe09d43bf81210e5e31f202ec12d024e270c31b9398807700f401d40498a76026a01dc0250082030401d8047825a04ea01dc261004a01044e18701018209ec0b0803f02d200ec29d924501350106291851d03090096034839904e200340128047099a01ec355807b008e133402f8067004a01a4138800d02fe096c1cc835b0516105c01f80410122012416d852905d2408c047805d2066091425c40418042407c1fd80411f1616ac27f81068123012470481e908ba02440f281b3020609d413f82571f160952048c38b015213ac5088b43142501ee02384cd00be019c012806904e2096c1cc835b07260a2c01f807b00c602440f681e114e20cb401e816505a202ec6b88dcd1b9635847ec8cf4817714a4174902325ba023c08081d8812300fc012806300f6011c266805f00ce01a4138835b07260a2c1478093007a0b2c0fc82d101760ba4294808f20460404160406383d605aa02fc02500d20e641c9803f00be01ec3e381eb00c501ee0f3829c80c71f1c128824703c2066a02fc06904e2003402384cd004a0e641c9803f04a600940348271001a0e641ad8393051600fc02f848d00f5017e02384cd004a01a4138800d0732078c0ed805f080a001c158861080bf011c26681e303b600f417b806906b60a2c196805f050a121a023c06907320d6c1c9828b007e018c02381d302fa05da023c063004a01a4138800d02fe096c1cc835b051600fc9c184d3008e05a414784bd012631f409381f7066e0f3c009808f05d21e640a5404780d209c4006802507320244091820d0516134c9c1817f04b600f409680d7008e03fc1c5811701a20cf409486df0886061c16d850309d6052450941298716045c294813d0a060b1450940ffa6121e32023c063004a01a4138800d07320d6c14580470dbe1e62023d3830a52011c13a810281af13b41ab831300b90246106806905164e0c0bf84170b7a07ac0f0809110663fa4438409180d20d6c14584d304b605fc031803f1ace09c40938337079e004c04884430d3a1e6429388a481230cdc1e78f8d09e2068406a81ae80c70244034828b088e11fc0128271001a0e641ad8393007e4e0c06b828f097a024c09c81f903e6018a06bc44108fa11fc012806904e200341cc835b07260a2c06b803d00ce0d5c27682d103d207b420288990a51035e257847d2542078c0f3852908090246012806904e200341cc8393007e084c07f809103c6076c0f38405000e0ac4091409180d2) (ReplayFast.packedGroup 6 0x9167e6800a84874d3c00542318e16002a112c2610815088e13086f0838b09840e2421f84c2359a10dc2610db6002a10bc401001508561308c7c8183002c13080c081df03bc0054213a222002a05dc0bb0015009e013800a816b02d4005420f849e002a106c6730015082e230800a841340c4005420384c24ca20ffc76d001502b613080ad001507ee392800a83e3098496e41e19026002a0edc3910015076613093168137026c005409184c20244005408f84c2023c00541c7a51a002a0dfd295001506e613091a883671fec005407d80fa002a0d2d2710015068e879800a8343002c130921c8337441c0054199a336002a0cad1510015064e109800a83230854005418f8b86002a0c6c58f001506162c5800a830717ac00541818b22002a0bec2611fd6002a0b0c2610c3905061308618827b0984599412f84c20502094c2610bad048613089a0823f0984425411384c2158a085c2610a95041e130854081ff106c00540e58852002a064c5ff001502f6300800a816710ac00540b18a9a002a057c261081102a6301800a80e301c4005407b8c0a002a039c2611345014e1308053153e098480f89a104c22ccc822822480a7002c15382150076014c0a88021023a036c11982db24f61dec3be90030e3249748f280c680a7002c130821500a601cc99889a280e70984005821521d6433c36240538016098410a933112e100ee005803b00a610ac20b815101d201cc39785e5003a04349c2839a80e7002c13084230852176c4cd8977163d00ee005803b0856105c0748071099d00ee005805308560544039872f00a609840058417085603a41f2815100e600ec02380af02c100ee04c800b0856105c20392350076013c28d85190a0101ce130800b084610a42ed8215061901a613085d722d2158a029c00b0856105c09d4049843e0e0a01bc0e5025a113200dc26122c90036070800280170984006801b006e0124005809f06820ea409080b10811002e13080490036003400580b10ac610d44ce81208017098402480370016006c00686c50de22d5c05981208093006c00686ef04c200dc00d800d01521b1405887d70ac500de006801b015201a40058195027a01cc210806f19b6012468f401b84c20034034800b0036175c4d080b107520ee409e8073134610841f4401b80d2002c01b8305092a014c267807b044201cc00d811e80a7003400580e9092e03fa00dc037020e002c182800d0d2212fc24a801b04b210fc1c182a922ae2ac41c3812f1005006e130806909a200dc083800d083a03240018691097e1ff402986a7102a1b042de801b2555014e0058037019201a4182810721860ab4006841d00060ed424a863d0b120e0c07080750552014c8ee85bd017a490c0948444820f1a8c0059287083d032601b800b00da0e0a01bc00b0162041c5e080b1020e002c01b8121138226fc06488a7136903260588107001600dc09089c1137e0a9c943915f103e206c04587c3116d00de034800b0162041c4df82a7001a107401a806f006e01ec26589c10db226d406481c710362f1201bc261219a336c4da80370225041e130800d083a01a400583b9027a01cc03790cd0ace336c01b8113058a26ca006c26100d2002c0ca810709d2266c058800d135a109c0378073219a336c4d3803725c1041e1308069032a042c2908b1f016200340838b41084e159c1dc82c5167d042e1308195013e042c7b285da80d3060c0c080b1087a002c0ca806f02fa26b41dc8073135626a40348679114e0b144d3860d0a8a125c3fe805480d306040ca818302fa002c05889ad13520ee44d5843d00de25cc8ae8069134d05f60c080b10306061404f819516820ee459f92cd053205f20c2c26103060604058800b032a2c8c4cd83b916422d0c58f418384c20604058843d0016060c0c289a500de0ee44d189a1031a229c0a0418d80d210f20c2c43d00d206141fe843d00de060c0c080b10016122c4da4185887a01bc0c081830162002c0c283b9031a25e44bd80690db225d2034c0eb00d1063621e806f0302060c24f829901e6400c33f877b06920d2c95583b90016401c4d94185937e25f415380f3218619fc320834906963d1c4da4183887a0da40c080a9030643d43d4873924ed060e130818101621b1421e910306820a641fe8a9e8303098421e800b032a06042eb85db0682158a0c0c00b032a0604274809f0a410606005843d0302247c249830501fe125c1ca838283031ea439c92190f4a1e5421e83690016124c037872d26062a1412c412f85662a6a034c49700d2116207fc2610bae096425d834b025e113c32080ff083d05f61fe8aa4807b098401e835f06c2149c474417b813e08820bbc17707d63aa20bbc3851c3a064c705416b81c201d4103839c82cf07b400e4001854601b40004161816a00720a5c1e100390526074839c8287081c190400f805e003a02fc5e900bd00ee2f4803a820317a408040bf8bd202fa088c5e918fd0036088800c827b0f9c00641338bd20e7a094c3250019042e085800c8243063400641078266003207fc3a70019035e2f484a6816302c4006400b80160032068c5e91e6d03062f48ac8817b292400640bb8bd21ae2013c5e9004d02d62f48fb8815f17a419940ad8bd24ea204dc5e907d902462f49310811f17a4986407d8bd242b203dc6ed0019))) (q (q (ReplayFast.packedGroup 6 0x14e02d830480a30384021c015006200640a886bf00a201bc038817500a61324012834b0085014602a805100b205fc02dc24f0a41016601886bf00e205d202ac051003205441824053899a00946684051802a00c400c81510d7e027c038822102ea084c264802509d205fc1048043a4e600aa018c01902a200c41828665070600f600a80e503ae064c03683ad101500c600a803100320544822802b097610fc072809f00a20dac0c9806d0006038439782ed01560db41444031803213340a89045005600c41828665007a05fc27483830326098a01ec06f002a06cc0ed820b01b6190414a833a806300540128019099a0544822802b013e01440bf806f0696038466840198062006401e8029016e01bc7c88479016e3e4407e848508fe03e4014800f027205940b1809d04ca328404b82b5191500f601880210072006407180670b561ad401e864e80631afc00c803100e2005404f91ef09a6088412c820901d100c600c86bf006203a403884d2807b005434884bf079209243cd8278806300c400c86bf022202ea018c305005203c400c86bf017600c401e80db0dad00f601e9279094100c600a806f08920d2c5c081c5173e010c6ee4019802a41140728019005612ec018848f0052014404f86650d0619b427483c90d2a03bc0e382490336045408d811906e20dbc3cd87ab030a06342cf8db301b60d3c96a919e80a3005418282170a4100c600a9045003200ac072809900de02241a58031060a05b46ee8b81173e010e2638707001d00c600a834b097606cc0ed88d503c100ae00a84a1013e096200cc015208a008406d8019005201bc01581b308e21e7a015c62f0f3d00a60bf813a80330054010823305b60474072809900ce00643178521028a063c05091b70f4e20ac60e4019802a008411982db023a026482280670cca006423884fd028a02840df4019892a008411982db0cd6005425d864f03fe1eac80b87990e6d0056014802b002a407c0854015805600a400a80af02a2019c083811d013205140508cd902c2044c332849505960b6c01080db01e60a8411880e90276105c012817f00c2090c0c788030e461b1c83a810f003220aa015c029005601a40b0402b8052041c00a8345015d00a600a805280331e9c032854702a6100a00ac019002a1a8c162802902a200ec09082a7048a20043bc800716d64a0c96b812e805300540c8875280370b142d440198032006c0b64019802a0b1400c812f0d4606440b68753082e048415386451002001c2f3401b802a009420b8019025e0b1412380210466064416d86a90dce16a418a864903961df43388719059a451200cc4970b7600949394015802a04a480f810b00320a840894019802a04a401080db020e0b2c16d801902c203cc88d88292006478408940198032006c00a81288037044c0838021010e0c0406d812f234a042a00ac113002a03c40ca81408033044c1548140802b19043229283025d003e0188054800f001c28d813300fa02d413d801d24e5001e003824d047200843cc801500e20064007822f10de0d0a00cc06700e2077c3cc84cb099a01e4093803b0006006406b831117be06c409c806f040e09d200cc08f03820bfc02b878103e100560ef8799049a008411c824b000e005403c8019035e09cc0e9832f011e07a40f580290246021402c82b50eae396200cc1c1193607040b18009010204e400981f303f201bc0c5401589a647bc07481d900b5003e17d80250b75001e1268011000e08e400780710cf21e62007c799049600440038277035e038401084cf02fe01e402881c1001d001e018824b0f320bac03a9245049a08e422084b1002a00641498091003605ac2cf800700c6010a003c1c110de07ac0038071185200ac0c18c20812b05fc04a40c580620baa042ce3f1c86060c72040798322064c1b58141013e0e0a002c0930b1239d470e80651cae05dc3ab803b1d8a031403c871d20fe1fdc39d8005017901e676592471d76019470e8417128601ec72b81770fea137409f4051810a01449c180b8801f343403c8e5700960afc7658e1d0726003c75d40799a1a38741c98ebb005e0afc765850900f207cc004808080f3387429f8be91cea01e475481a71ebe1cec7e38a391da607f41588eb682df064401d8d7d1d2e133474d412383f6133409141559da63b042668d8c827b05fc0cb409b8a46026c0d08094823f0644151806d02dd020e074817f0e5e09c2039c083075e16242de80bc80bf336402f81550ef6400c340802080bf047416e819102a20084033803900be0a6418b405f80761ddc3be8fbb0e324024063893b01420512029c28100be014c0c88299027a01cc08f8121042212541de413d8502014c66c8021027a036c1cb81548503014c0c885df07f1017e029829901ee0644960400b80be002a02cc0590015017602e800a80af015c00541018202002a0d4c1a90015010e021800a817f02fc00540c38186002a13fc3bf001509e636e800a84c30f0c005411180160984088417582ea002a0b6c16d001509c613083e4826704cc005426d84c20e3a0cbc261032d099613087730015098e15e800a84b7098414d41238246002a12bc261059d035e005826101ad094e148800a82ab055400540d181a2002a0ebc1d70015094618c800a849f1da4005424985c6002a123c26114d9) (ReplayFast.packedGroup 6 0x1e6417f80dd046a015415780a919210306054824f00c2011a05fc17f0015003e0b7800e8173047c007405f80be003a02ec05d001d0006000800e8037006c133800e816f09fc00740b584c2003a058d0eb001d02be00d82568153006c26b40a784d2003a00ac72d0029027e2518014813b2c9c007409b842e005204bc8f50029025634c800e8123006c382408f9fde003a046c01b0ca1022e5c08014811307540074087a56e003a042d2c1001d020e70d801481030d2c00a407d87b6005203cc4bb002901d6151800e80d30c240074063854e003a02dc299001d01660c8800e80ab0b7c007405387be0052027c18d002901260c28014808f006c59f404380362d2a01cc01b117100de00d8882806b006c511403185c2003a015c01b127d00a618b800e804f006c4d9401f80362552008c01b1379002e005802b0016009c00f872f029200fc04d801d03da06f2005c00f002a006c0148011004e216c00f813b025a03a40e4872f01ca0644086804f0b7a12b41e383d300620e940a48065069200fc06587150f3a0f8c25d89b31ff20cf400380bf0016089409c80d504a900c600a801b001e00440148027003e04ec096872f01ca06442a380a90fea1fbc38d87c3019601940238203137a19041538684804f007c0418031021a009c0274031803e020c015c00f002a007c07281910a8e0284063871d0fee02a42de872f270a00740234029816e3682013c3d723ee009c2804011802a039401a812d005600440e5800f002a03940c885dd17ba3afc699803f1d720cfc1ed83df005a070c739800f02b6131408b82b900521e3c05380a30e6248e43ff875901ea1bf2015c585002100a600784c5022e49dc15c9130802300440e880288023005400780e5006a00ac0968029002200740b381e700c60b7c7338f2b1d0e3464717831b1a7900ae014814b002100a600a800f0022039401a819100520b7c75a8063003900a6004800f002a148c0728191033a125c09681270d4203043598ec48023003c00a80e50322131400885dd1d72385c19f851702ae00bc01480091ce6089c39d87431f8e1f2416f81170572119405186f7036e03d41e587ff0e621cd44e7871909460d4a014c015001e03940c880111d72385c0178157067e00d475f828f013204b469982290e760b7c08b8eb508ca018c37b80cd06b9004601481d1002a039400886e30bb21b0c04b80a3030a07042c682c9036d004600a80e5006a00447198d1b1e76028c00a8185025a070469f92151d150046007801501ca064416f811708ca00ac00a800f01ca38dc0178157067e089c39d86f701ea1ffc39a87f10e323f1c0c880cb03820194018801114720322015c00f05be00ac0ee8015001e0f7c1ed80a305be0394018923905721d647d9822717560eca018c015001e039401a812d01320b7c015833f1c1a34bc0ab802f044e1cec37b80cd019e39dc0b28063171d00ae00a80e51a3238bc79580a3044e1cec7e381c124723a1a014c00f002a0394050819105be045c232401b802a039400a800f0352003c162800f00361a8c04781910bb9006e007802b0322006c01481d10621006e00a800f032205fc01282c5034a083c40f85470e36006c03280ca8037019c074801b028602e40e8876a8057003c162806f01c20232014c2c5001d006e00a800f0352003c35181510322023c00d40118a8e0e84172400f802a003c04f8028801f00ac00880fb219e0054029803102fe004407d802b02621334037867923ce12bc263800f1702128425b8435030203046274031802203ec0158053078a007e037801e80570054018802b0c8200a406c801101f618bc88987311f0e23d4250849700f900c601580d9002a190400880fb005204dc02980e902fe1ec421a8031097e444c349930a8057036401b84350072010c06d8029026e03dc02991130e66400c94180e7005604f42478f7c808700540298029026e12fc00880fb098a23a4015843f022e444c34987310f1e0f1c2f28094807300a406c91790926037c1b5403780221a7c07d4029802a014c0088043044603ec19c802102a2036c01c8029016201bc0cc84df00ce00da021c01500920c14021849701d200ac10481db04de0882024c053004233640a8830101b600a40758015009210d4250818104a5012600a806f036612a415086690461010e00a8053060a18f402181e50d3e1b943d885af0c8205fc07681db0055010e00a83050c7a014c110821b097e1a4c021841f0d4e207c40d808b0f860122021c015097e49cc82392830cae0d2432082d901ca1a9c40f881b0f42068c02183e080a700440298055044601d402d806900b218f4110821b00f2096403ed273208e4a0c32b8a4f003901e600a84bf079203fc3228693031101d602a8053060a10d429086ef002901a600a80e9092e015402980610442082412c4061813e005202dc015013e13a202cc01500b2005402a805302f610d202cc09f0dde148202ac0210466014c1818151017601c4088831e80a70044029802119b2054401c8067067216da029c01500a618f404f862e80a700441a2822280a30904126821c80870f1c04a401f802a03940064019803e0094190401180320544008805102fe014a018c0150436060404f843480231afc018807100860044267405380a60054018801902a2027c110821309d1)) (q (ReplayFast.packedGroup 6 0x23c007885701622182007c00100b208640e88139013e437c1bf80e911e100360058003000a078c028812d09a5002e000823b0009002600080050012090411d4009800205941a28001208a05940028003020609ac11681eb03d2077419d801d047e196410c800900c601d450b8a2512a610fc03c824f015628441e39340801338947788eff1a2639fc28b8d410fbd001600080110016002402c800d001e000c01d8005068a040a002c001146209ac13e92c30676041411f800519350046000800b00120164006803b1462000c372810304be09ac13e9045258611dc0318075020a00441008017009605e43a4873d00260064136819c8033016401d912e802f016401d812a80230b6c02c803b040a02841448006801700040048059001a003c01d8003036a07bc008847702060bc412f92c303ee07d4822806300ea00740aa85330e421d2439e800b225e004e01d80591462089c00991fb1d85004e00080590d6608fc04184cd1a8d002e000803b00b24b0c03a8a311d760cec016823f009900260008059001a003c01d8a3100060b6c00b81b50022040c12f81ef037607dc0fa8477003a002c0048d9117d201ac75d84c9089600b433d81c3018a294402640098002007401d8059146213342638d85172235f46c680910012070c009820d1d86467416a400b82b2016401d800b1d2e342c75c80cf00960cfc016832b014a028c02e894c802f016401d83ef065e1e14266814c801f00040b2816307020a3c359832e801b0164006816502c604b43c2400d8002036c02c803b0006003402d8075001e090434f8ec3020609f411e847700ce149402281790e921cf42708e171a8e133470e400f8002016401d83ef01b6003414a8003001e0ad4008810301ce0bcc2f180170032016426684c700ce2e443c2831d03760dd200bc0010022040c14a8ec501122fa473a8219099207d40f781f70082053a008c0010dca0ebc0fb8e74801b000400182db00b200ec01480a70eee1df40368b1d0fe2023c00386e500e5001e02c89570162254a001c0590076004400183ef000e01a415792c3046e3a6c0d884cd1af9000e0088003001a04b46e9400d8002000c0d682110022036c02c803b0a5201d40368109075a1ca2001c00100761b9400b8589039a000c00f80b50a51000e00086b30b121b9400880db00b200ec00d80f100c2000c04780850e661cd414a90030fe2173c822900b00f602f42ea800d0a8e141c29785590fa61cf403f8a7a8037000401d85890dca006c4df80b512ad006e02c80b10d2a02e44a9401780021b94008801b004a13340e0832d048208dc84f80170d1e018c03a801f173a371c6e6805300fa0ecc4a9401f80021b940188055137d006e0088019825a05b2008c0010022016401d801907de28c4003803100aa0abc00d8ec5035a3a6c012821124f226d411c87b68037000402a803100761b944df886310be14a405a80c3007a012402782290cce198c3e7401983a20004008801900761e640ef801b0702427c84584af099a132c0e58013027204d424387f32036081a00dc0010022006401d86ad0472006c00f84cd03820cb200fc12702d9006e0009035099a07040058781043e085406880568033074400080110d7a070411c81ae8023000402c803b079a084400892c31002005c0e081aa802f00ec02c8da7006201544df8957016e01b400b401180020f3403a806304224114006864104ba061c0b982f3002620d40e7400d92a6023c3988f87142e025c05f8a2501362842003c059007605c2001c0f1032601d40424001800202cc0378003004a0032001c011000201bc059801901c2000c2668cd10102001a00cc011025a49e2008c00100de05b401280112556001a008c00101c2022a003c007004e0184021400780b2000480f8151004208cc16d8303017604443cf8095007100060008059000e0544010801900ce00cc06b85ab024a034c3c24007803e001c008800100ca016401d80b7002f1c5c0654007817e0184023800100ca01641284001802e006400f801b00b200ec03a800100da001c0018025099a032c38b9003016e0424668808d19cd006e00b80190036007e00f80610069006e00b81d10276009401f8059007601b404e8075189e30e462480cb000e1c5c62990030df2042200cc15100420fec0338233013216ac16d8303005600dc34a80b8802f00fc07480d702d2019c0118019015a024c04c801702a2049200bc071007e05a40748023003202b40498099005e02fc12d806701ae016401d801b257e0374027810303ea07dc0f786cf05a211dc63c8aab1a4e351c00b8d8d0b6a33b2038c0e9004600bc02c803b00e204040cf8b908047081c038803f0046081c24180bf02d2035c09c81b90132019c02c8df10e7e05f40a38093024a08aa011c207005e00fc05f816901ae016401d802300e2006c06e86cf037204e2038c0d700ed00be01f80e9099e009426980590076326c75d8e1d025a28c401781051d86001c754402f805e10cc0ae403f807e01c40e580590076021c05481872585021e07480712706072c02c80bf015e030464d403f81d201c49c181cb007e01640038799015202bc75d8ed5052a0164043808d13a102a60af817305ad01c60e58059007601c41f780a9258601a406e82ff030d02a603881cb007601640af802307de) (q (ReplayFast.packedGroup 2 0x1b94822800300c601d450b8a2512a6093c96790c1142211ac3c88015017d000e0008003000a1b9416d8059007600a43bb8b1d011e0ec40368006800b000400280030012040c0e881e48013000417992f1001200140058659001a003c0e58254801f00040018005219e0b6c02c829500521ddc3be8b1d0e32) (ReplayFast.packedGroup 1 0xc04c815100ce008407185ab00020014001805f19b2054408e90fb11790016000800300be054402c811d000a02c487d88b4800b1d7c001c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29889 : (runProg 6 (evenMask 217) (s29889,get4 s29889 0) p29889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h29 h64 h70 h76 h78 h84 h87 h90 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1194 87),(R Z5390 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2020,Z6582,Z2020,Z2020⟩,⟨(R Z2864 u64 64),Z7402,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4304 u84 84) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1399,Z5663,Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R Z6805 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3067,Z7599,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z558 107),(R Z4612 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1617,(R Z5799 u124 124),Z1617,Z1617⟩,⟨(R u113 Z2520 113),(R Z7066 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3324,(R Z7768 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R Z962 u23 23),Z5269,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z7334 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5414 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2056 8),(R Z6686 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2883,Z7447,Z2883,Z2883⟩⟩,⟨⟨Z300,(R Z4366 u22 22),Z300,Z300⟩,⟨(R u12 Z1423 12),Z5685,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2307 45),Z6835,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3153 u93 93),Z7646,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4664 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1660,Z5821,Z1660,Z1660⟩,⟨(R u113 Z2553 113),(R Z7166 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3418,Z7792,Z3418,Z3418⟩⟩,⟨⟨Z1001,(R Z5289 u124 124),Z1001,Z1001⟩,⟨Z1869,(R (R Z6289 u16 16) u64 64),Z1869,Z1869⟩,⟨Z2764,(R Z7351 u16 16),Z2764,Z2764⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4214,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1343 90),(R Z5469 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6768 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R Z7485 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z372 8),Z4553,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1490 29),(R Z5758 u124 124),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6853,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3232 u64 64),Z7675,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z750,Z4732,Z750,Z750⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5851 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7277 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R Z7826 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u70 Z1124 70),Z5312,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1887,Z6406,Z1887,Z1887⟩,⟨Z2790,(R Z7367 u16 16),Z2790,Z2790⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4250,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R Z5487 u22 22),Z1362,Z1362⟩,⟨(R u43 Z2214 43),Z6785,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7530 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4582,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u29 Z1576 29),Z5777,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2499 49),Z6876,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3263 u111 111),Z7735,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5215 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z5989,Z1780,Z1780⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7312 u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3553⟩,⟨⟨(R u87 Z1178 87),(R Z5362 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1964,Z6474,Z1964,Z1964⟩,⟨Z2830,(R Z7384 u16 16),Z2830,Z2830⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1199 87),(R Z5395 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2035,Z6606,Z2035,Z2035⟩,⟨Z2868,Z7408,Z2868,Z2868⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4312 u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1407,Z5668,Z1407,Z1407⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨Z3076,(R Z7611 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4620,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1626,(R Z5804 u124 124),Z1626,Z1626⟩,⟨(R u49 Z2525 49),Z7109,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,Z7778,Z3328,Z3328⟩⟩,⟨⟨(R Z986 u84 84),(R Z5274 u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1849,Z6214,Z1849,Z1849⟩,⟨Z2734,(R Z7338 u16 16),Z2734,Z2734⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1278 u26 26),(R Z5445 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2065 8),(R Z6706 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2888,Z7456,Z2888,Z2888⟩⟩,⟨⟨(R u8 Z309 8),Z4478,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u12 Z1433 12),(R Z5695 u124 124),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2311 45),Z6840,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3181 u64 64),(R Z7651 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4684 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1665,Z5826,Z1665,Z1665⟩,⟨(R u113 Z2557 113),(R Z7179 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3436,Z7803,Z3436,Z3436⟩⟩,⟨⟨Z1005,(R Z5295 u124 124),Z1005,Z1005⟩,⟨Z1875,Z6314,Z1875,Z1875⟩,⟨Z2774,(R Z7355 u16 16),Z2774,Z2774⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4220,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1347 90),(R Z5473 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2155,(R Z6772 u16 16),Z2155,Z2155⟩,⟨Z2963,Z7496,Z2963,Z2963⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4558,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1556 90),Z5762,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u112 Z2479 112),Z6861,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3237,Z7679,Z3237,Z3237⟩⟩,⟨⟨(R Z774 u111 111),(R Z5199 u84 84),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1731,Z5859,Z1731,Z1731⟩,⟨Z2633,(R Z7297 u16 16),Z2633,Z2633⟩,⟨Z3500,Z7834,Z3500,Z3500⟩⟩,⟨⟨(R u70 Z1131 70),(R (R Z5321 u22 22) u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1892 45),Z6422,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2810 u23 23),(R Z7371 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3765⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4274 u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1385,(R Z5492 u22 22),Z1385,Z1385⟩,⟨(R u43 Z2221 43),(R Z6792 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3009 43),Z7541,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z503 78),Z4587,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1584 29),Z5785,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2508 113),(R Z7053 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u112 Z3298 112),Z7742,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5220 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u43 Z1789 43),Z6005,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R Z7320 u16 16),Z2681,Z2681⟩,Z3575⟩,⟨⟨(R u87 Z1182 87),(R Z5376 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1969 u6 6),(R Z6490 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2840,(R Z7388 u16 16),Z2840,Z2840⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1219,(R (R Z5400 u84 84) u124 124),Z1219,Z1219⟩,⟨(R Z2046 u111 111),Z6630,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2874,(R Z7422 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z239 65),(R Z4346 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1411,Z5673,Z1411,Z1411⟩,⟨(R u43 Z2250 43),Z6818,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3108 45),Z7620,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4640 u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1646 u16 16),Z5812,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2529 49),Z7131,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3341,Z7783,Z3341,Z3341⟩⟩,⟨⟨Z993,Z5279,Z993,Z993⟩,⟨Z1858,(R Z6246 u16 16),Z1858,Z1858⟩,⟨Z2748,(R (R Z7342 u16 16) u64 64),Z2748,Z2748⟩,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3934,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1306 u93 93),(R Z5450 u22 22),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u112 Z2080 112),Z6742,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2892,Z7463,Z2892,Z2892⟩⟩,⟨⟨(R u87 Z343 87),Z4498,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u29 Z1468 29),Z5704,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6844,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3189,Z7657,Z3189,Z3189⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z4712 u124 124),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1670,Z5834,Z1670,Z1670⟩,⟨(R u49 Z2579 49),Z7229,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,(R Z7811 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z1009,(R Z5300 u124 124),Z1009,Z1009⟩,⟨Z1879,Z6354,Z1879,Z1879⟩,⟨Z2780,(R Z7359 u16 16),Z2780,Z2780⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1351 90),(R (R Z5478 u22 22) u124 124),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2177,(R Z6776 u16 16),Z2177,Z2177⟩,⟨(R Z2972 u26 26),Z7503,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4566,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u78 Z1561 78),Z5767,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z6868 u64 64),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3242,(R Z7684 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),(R Z5204 u84 84),(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1754,(R Z5869 u124 124),Z1754,Z1754⟩,⟨Z2647,(R Z7302 u16 16),Z2647,Z2647⟩,⟨Z3512,Z7844,Z3512,Z3512⟩⟩,⟨⟨(R u70 Z1137 70),(R (R Z5326 u22 22) u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1918 109),Z6438,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u87 Z2817 87),(R Z7375 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3793⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4286 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1390,(R Z5497 u22 22),Z1390,Z1390⟩,⟨(R u43 Z2225 43),Z6796,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3019 43),Z7568,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4596,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u87 Z1603 87),Z5789,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2512 113),(R Z7058 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u112 Z3306 112),(R Z7753 u64 64),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R u90 Z926 90),Z5250,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1802 43),Z6102,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2700 49),(R Z7324 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3601⟩,⟨⟨(R u87 Z1186 87),(R Z5381 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1982 70),Z6514,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2846,(R Z7393 u16 16),Z2846,Z2846⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1229 87),(R Z5406 u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2050,Z6666,Z2050,Z2050⟩,⟨Z2879,Z7429,Z2879,Z2879⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4357 u22 22) u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u12 Z1419 12),Z5679,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2270 107),Z6824,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3137 109),Z7640,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4648,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5816,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z7146,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,Z7788,Z3395,Z3395⟩⟩,⟨⟨Z997,Z5284,Z997,Z997⟩,⟨Z1863,(R Z6257 u16 16),Z1863,Z1863⟩,⟨(R Z2758 u22 22),(R Z7347 u16 16),(R Z2758 u22 22),(R Z2758 u22 22)⟩,Z3660⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4196 u22 22),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u90 Z1337 90),(R Z5464 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u112 Z2089 112),(R Z6764 u16 16),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨(R u113 Z2928 113),Z7476,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4506,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u29 Z1475 29),Z5753,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6849,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R Z3208 u110 110),Z7667,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4724 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1675,(R Z5840 u124 124),Z1675,Z1675⟩,⟨(R u113 Z2604 113),Z7248,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,Z7818,Z3467,Z3467⟩⟩,⟨⟨(R u87 Z1071 87),Z5308,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1883,Z6378,Z1883,Z1883⟩,⟨Z2785,(R Z7363 u16 16),Z2785,Z2785⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4244 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1356 90),(R Z5482 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R Z2203 u110 110),Z6780,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u90 Z2990 90),(R Z7521 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z455,Z4575,Z455,Z455⟩,⟨(R u78 Z1565 78),Z5772,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u49 Z2490 49),Z6872,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3258 u111 111),Z7693,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5210 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z5962,Z1771,Z1771⟩,⟨Z2652,(R Z7308 u16 16),Z2652,Z2652⟩,⟨Z3521,(R Z7848 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z1143,(R Z5357 u84 84),Z1143,Z1143⟩,⟨Z1943,Z6458,Z1943,Z1943⟩,⟨(R u87 Z2822 87),(R Z7379 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4297 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1394,(R Z5505 u22 22),Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z6801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R Z7587 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4608,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1607 87),Z5794,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2516 113),(R Z7062 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z7762 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z957 u23 23),(R Z5255 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1819 107),Z6142,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R Z7329 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3615⟩,⟨⟨(R u87 Z1190 87),(R Z5386 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1996,Z6554,Z1996,Z1996⟩,⟨Z2853,(R (R Z7397 u16 16) u64 64),Z2853,Z2853⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1196 87),(R Z5391 u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,Z6586,Z2021,Z2021⟩,⟨(R Z2865 u64 64),Z7403,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4306 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1400,Z5664,Z1400,Z1400⟩,⟨(R u107 Z2239 107),Z6806,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3073 u64 64),Z7601,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4614,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1618 87),Z5800,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2521 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R Z7775 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u87 Z979 87),Z5270,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1840,Z6186,Z1840,Z1840⟩,⟨(R u113 Z2725 113),(R Z7335 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R (R Z5415 u84 84) u124 124),Z1254,Z1254⟩,⟨(R u8 Z2059 8),Z6690,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2884,Z7448,Z2884,Z2884⟩⟩,⟨⟨(R u8 Z302 8),(R Z4368 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u12 Z1430 12),Z5686,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2308 45),Z6836,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3158,Z7647,Z3158,Z3158⟩⟩,⟨⟨(R u109 Z657 109),Z4668,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1661,Z5822,Z1661,Z1661⟩,⟨(R u113 Z2554 113),(R Z7169 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3432,(R Z7793 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z1002,Z5290,Z1002,Z1002⟩,⟨Z1870,(R (R Z6291 u16 16) u64 64),Z1870,Z1870⟩,⟨Z2769,(R (R Z7352 u16 16) u64 64),Z2769,Z2769⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4215,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1344 90),(R (R Z5470 u22 22) u124 124),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2949,(R Z7487 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4554,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1519,Z5759,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6855 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3234 u64 64),Z7676,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R (R Z5193 u22 22) u84 84),Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5852,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7293 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R Z7829 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u70 Z1127 70),(R (R Z5315 u22 22) u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1888,Z6410,Z1888,Z1888⟩,⟨Z2795,(R Z7368 u16 16),Z2795,Z2795⟩,Z3741⟩⟩,⟨⟨⟨Z139,Z4251,Z139,Z139⟩,⟨Z1365,(R Z5488 u22 22),Z1365,Z1365⟩,⟨(R u43 Z2216 43),Z6787,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3002 43),Z7534,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4584,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1578,Z5778,Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R Z6877 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3292,Z7737,Z3292,Z3292⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5216 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z5991,Z1781,Z1781⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7314 u16 16),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3560⟩,⟨⟨(R u87 Z1179 87),(R Z5373 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1965 u6 6),Z6478,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u87 Z2831 87),(R Z7385 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1200 87),(R Z5396 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2038,Z6610,Z2038,Z2038⟩,⟨Z2871,(R Z7410 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4334 u22 22),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1408,(R Z5669 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2244 43),Z6814,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3077 u64 64),Z7612,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4624,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1627,Z5805,Z1627,Z1627⟩,⟨(R u49 Z2526 49),Z7112,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,Z7780,Z3335,Z3335⟩⟩,⟨⟨Z990,Z5275,Z990,Z990⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨Z2737,(R Z7339 u16 16),Z2737,Z2737⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1283 90),(R Z5446 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2068 8),(R Z6732 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2889,Z7457,Z2889,Z2889⟩⟩,⟨⟨(R u87 Z340 87),Z4480,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1440 90),Z5697,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),Z6841,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z7654,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4688,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1666,Z5827,Z1666,Z1666⟩,⟨(R u113 Z2558 113),(R Z7184 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,Z7804,Z3437,Z3437⟩⟩,⟨⟨Z1006,Z5296,Z1006,Z1006⟩,⟨Z1876,Z6325,Z1876,Z1876⟩,⟨Z2775,(R Z7356 u16 16),Z2775,Z2775⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4222,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1348 90),(R Z5474 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2174,(R Z6773 u16 16),Z2174,Z2174⟩,⟨(R Z2968 u26 26),(R Z7500 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4560,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5764,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u112 Z2480 112),(R Z6862 u64 64),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3238,(R Z7681 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R Z775 u111 111),(R Z5200 u84 84),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1742,(R Z5860 u124 124),Z1742,Z1742⟩,⟨Z2640,(R Z7298 u16 16),Z2640,Z2640⟩,⟨Z3501,Z7837,Z3501,Z3501⟩⟩,⟨⟨(R u70 Z1133 70),(R (R Z5323 u22 22) u84 84),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1898 45),Z6426,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2813 u23 23),(R Z7372 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3767⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4276 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1387,(R Z5493 u22 22),Z1387,Z1387⟩,⟨(R u43 Z2222 43),Z6793,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3011 43),Z7552,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4588,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u29 Z1585 29),(R Z5786 u124 124),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2509 113),(R Z7055 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u112 Z3300 112),Z7743,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5221 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u43 Z1792 43),Z6006,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2682 49),(R Z7321 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3591⟩,⟨⟨(R u87 Z1183 87),(R Z5378 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u70 Z1973 70),Z6494,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2841,(R Z7389 u16 16),Z2841,Z2841⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z1220 8),(R Z5401 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2047 u111 111),Z6638,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2875,Z7424,Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4348 u22 22),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1412,Z5674,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6819,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7623,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4642,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5813,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7136 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z7784,Z3392,Z3392⟩⟩,⟨⟨Z994,Z5281,Z994,Z994⟩,⟨Z1859,(R Z6250 u16 16),Z1859,Z1859⟩,⟨Z2751,(R Z7343 u16 16),Z2751,Z2751⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4190 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1334 90),(R (R Z5451 u22 22) u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2081,(R Z6747 u64 64),Z2081,Z2081⟩,⟨(R u49 Z2902 49),Z7468,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z344,Z4500,Z344,Z344⟩,⟨(R u29 Z1469 29),(R Z5705 u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6845,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z7659 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4716,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1671,(R Z5835 u124 124),Z1671,Z1671⟩,⟨(R u49 Z2588 49),Z7232,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3463,(R Z7814 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1015,Z5301,Z1015,Z1015⟩,⟨Z1880,Z6358,Z1880,Z1880⟩,⟨Z2781,(R Z7360 u16 16),Z2781,Z2781⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4238,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1353 90),(R Z5479 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R Z6777 u16 16),Z2178,Z2178⟩,⟨Z2978,Z7506,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4568,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5768,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u112 (R (R Z2484 u110 110) u111 111) 112),Z6869,(R u112 (R (R Z2484 u110 110) u111 111) 112),(R u112 (R (R Z2484 u110 110) u111 111) 112)⟩,⟨Z3244,(R Z7686 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u112 Z813 112),(R (R Z5205 u84 84) u124 124),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1755,(R Z5870 u124 124),Z1755,Z1755⟩,⟨Z2648,(R Z7303 u16 16),Z2648,Z2648⟩,⟨Z3515,(R Z7845 u64 64),Z3515,Z3515⟩⟩,⟨⟨(R u70 Z1138 70),(R Z5353 u84 84),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 Z1930 109),Z6442,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2818,(R (R Z7376 u16 16) u64 64),Z2818,Z2818⟩,Z3794⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4288 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1391,(R Z5498 u22 22),Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z6797,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z7572,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4598,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1604,Z5790,Z1604,Z1604⟩,⟨(R u113 Z2513 113),(R Z7059 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u112 Z3310 112),Z7754,(R u112 Z3310 112),(R u112 Z3310 112)⟩⟩,⟨⟨(R u90 Z927 90),Z5251,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1807,Z6118,Z1807,Z1807⟩,⟨Z2705,(R Z7326 u16 16),Z2705,Z2705⟩,Z3602⟩,⟨⟨(R u87 Z1187 87),(R Z5382 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1985 70),Z6518,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2847,(R (R Z7394 u16 16) u64 64),Z2847,Z2847⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1231 87),(R Z5407 u84 84),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2052,Z6674,Z2052,Z2052⟩,⟨Z2880,Z7430,Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4358 u22 22) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1420,Z5681,Z1420,Z1420⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6828 u64 64),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R u109 Z3139 109),(R Z7642 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4652,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1656,Z5817,Z1656,Z1656⟩,⟨(R u113 Z2550 113),Z7152,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3397,Z7789,Z3397,Z3397⟩⟩,⟨⟨Z998,Z5285,Z998,Z998⟩,⟨Z1864,(R Z6258 u16 16),Z1864,Z1864⟩,⟨(R Z2759 u22 22),(R Z7348 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3671⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4206,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z1338 90),(R Z5465 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u112 Z2092 112),(R Z6765 u16 16),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨(R u113 Z2934 113),Z7479,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4508,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1477 29),Z5754,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6850,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u110 110),(R Z7672 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4726 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1677,(R Z5847 u124 124),Z1677,Z1677⟩,⟨(R u113 Z2605 113),Z7259,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,Z7819,Z3488,Z3488⟩⟩,⟨⟨(R u87 Z1072 87),Z5309,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1884,Z6386,Z1884,Z1884⟩,⟨Z2786,(R Z7364 u16 16),Z2786,Z2786⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1358 90),(R Z5484 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2204 u110 110),Z6781,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u90 Z2991 90),Z7522,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨Z1572,Z5773,Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R Z6873 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3260 u111 111),(R Z7704 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5212 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,Z5978,Z1772,Z1772⟩,⟨Z2660,(R Z7309 u16 16),Z2660,Z2660⟩,⟨Z3525,(R Z7850 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u87 Z1175 87),(R Z5359 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1949,Z6466,Z1949,Z1949⟩,⟨(R u87 Z2823 87),(R Z7380 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4299 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1395,(R (R Z5506 u22 22) u124 124),Z1395,Z1395⟩,⟨(R u107 Z2232 107),Z6802,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),Z7591,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4609 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1608,Z5795,Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R Z7063 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,Z7763,Z3320,Z3320⟩⟩,⟨⟨(R Z958 u23 23),Z5256,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),Z6162,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3616⟩,⟨⟨(R u87 Z1191 87),(R (R Z5387 u84 84) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2006,Z6562,Z2006,Z2006⟩,⟨Z2856,Z7398,Z2856,Z2856⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1197 87),(R Z5393 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2022,Z6594,Z2022,Z2022⟩,⟨(R Z2866 u64 64),Z7405,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4308 u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1401,Z5665,Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z6808,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3074 u64 64),(R Z7604 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4616,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1621 u93 93),Z5801,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2523 49),Z7076,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,Z7776,Z3326,Z3326⟩⟩,⟨⟨(R u87 Z980 87),Z5271,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1843,Z6198,Z1843,Z1843⟩,⟨(R u113 Z2726 113),(R Z7336 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1266 29),(R (R Z5416 u84 84) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2061,Z6694,Z2061,Z2061⟩,⟨Z2885,(R Z7452 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z304 8),Z4474,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1431,(R Z5690 u124 124),Z1431,Z1431⟩,⟨(R u45 Z2309 45),Z6837,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3176,Z7648,Z3176,Z3176⟩⟩,⟨⟨(R u109 Z659 109),Z4672,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1663,Z5824,Z1663,Z1663⟩,⟨(R u113 Z2555 113),(R Z7171 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,(R Z7795 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z1003,Z5291,Z1003,Z1003⟩,⟨Z1873,Z6298,Z1873,Z1873⟩,⟨Z2771,(R Z7353 u16 16),Z2771,Z2771⟩,Z3683⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨(R u90 Z1345 90),(R Z5471 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6770 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2958,(R Z7488 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4555,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u29 Z1523 29),Z5760,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6857,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7677 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z772 u111 111),(R Z5196 u84 84),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5857 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R Z7294 u16 16),Z2626,Z2626⟩,⟨Z3496,(R Z7832 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z1128,(R (R Z5317 u22 22) u84 84),Z1128,Z1128⟩,⟨Z1889,Z6414,Z1889,Z1889⟩,⟨Z2801,(R (R Z7369 u16 16) u64 64),Z2801,Z2801⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4252,Z141,Z141⟩,⟨Z1371,(R Z5490 u22 22),Z1371,Z1371⟩,⟨(R u43 Z2217 43),Z6788,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3005 43),Z7535,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z492 78),Z4585,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1579,(R Z5783 u124 124),Z1579,Z1579⟩,⟨(R u113 Z2506 113),(R Z6880 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u112 Z3293 112),Z7738,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5218 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z5994,Z1782,Z1782⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7315 u16 16),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3572⟩,⟨⟨(R u87 Z1180 87),(R Z5374 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1966 u6 6),Z6482,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u87 Z2833 87),(R Z7386 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,(R Z5397 u84 84),Z1201,Z1201⟩,⟨(R Z2043 u111 111),Z6614,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2872,Z7417,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z232 65),(R Z4336 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,Z5670,Z1409,Z1409⟩,⟨(R u43 Z2245 43),Z6815,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3078 u64 64),Z7618,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4634,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1630,Z5806,Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z7117 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,(R Z7781 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z991,Z5276,Z991,Z991⟩,⟨Z1853,Z6226,Z1853,Z1853⟩,⟨Z2742,(R Z7340 u16 16),Z2742,Z2742⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1284 90),(R Z5447 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u112 Z2077 112),Z6738,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2890,(R Z7460 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z341,Z4484,Z341,Z341⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5702 u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6842,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3185,Z7655,Z3185,Z3185⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4692,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1668,(R Z5832 u124 124),Z1668,Z1668⟩,⟨Z2575,Z7215,Z2575,Z2575⟩,⟨Z3439,Z7805,Z3439,Z3439⟩⟩,⟨⟨Z1007,Z5297,Z1007,Z1007⟩,⟨Z1877,Z6326,Z1877,Z1877⟩,⟨Z2776,(R Z7357 u16 16),Z2776,Z2776⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4224,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 Z1349 90),(R Z5475 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2175,(R Z6774 u16 16),Z2175,Z2175⟩,⟨(R Z2970 u26 26),Z7501,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z406,Z4562,Z406,Z406⟩,⟨(R u90 Z1558 90),(R Z5765 u124 124),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u112 Z2481 112),Z6863,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3239,Z7682,Z3239,Z3239⟩⟩,⟨⟨(R Z776 u111 111),(R Z5201 u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1748,(R Z5861 u124 124),Z1748,Z1748⟩,⟨Z2645,(R Z7299 u16 16),Z2645,Z2645⟩,⟨Z3505,(R Z7842 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1134,(R (R (R Z5324 u22 22) u84 84) u124 124),Z1134,Z1134⟩,⟨(R u45 Z1899 45),Z6430,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2815,(R Z7373 u16 16),Z2815,Z2815⟩,Z3773⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4280 u84 84),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1388,(R Z5495 u22 22),Z1388,Z1388⟩,⟨(R u43 Z2223 43),Z6794,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),Z7558,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u90 Z505 90),Z4592,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u29 Z1588 29),(R Z5787 u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2510 113),(R Z7056 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u112 Z3304 112),Z7744,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R Z906 u22 22),Z5248,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1793 43),Z6007,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2688 49),(R Z7322 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3595⟩,⟨⟨(R u87 Z1184 87),(R (R Z5379 u84 84) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1975,Z6506,Z1975,Z1975⟩,⟨Z2843,(R (R Z7391 u16 16) u64 64),Z2843,Z2843⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1221 8),(R Z5404 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2048 u111 111),Z6646,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2877,Z7425,Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4354 u22 22),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1413,Z5676,Z1413,Z1413⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6820,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7626 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5814 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z7139,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3393,(R Z7786 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z995,(R Z5282 u124 124),Z995,Z995⟩,⟨Z1861,(R Z6253 u16 16),Z1861,Z1861⟩,⟨(R Z2756 u22 22),(R Z7344 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4192 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1335 90),(R Z5452 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u112 Z2083 112),Z6754,(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨(R u113 Z2921 113),Z7474,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4502 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u29 Z1471 29),(R Z5706 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6846,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3199,Z7661,Z3199,Z3199⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4718,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1672,(R Z5836 u124 124),Z1672,Z1672⟩,⟨(R u113 Z2602 113),(R Z7237 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,(R Z7816 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z1042,Z5302,Z1042,Z1042⟩,⟨Z1881,Z6366,Z1881,Z1881⟩,⟨Z2782,(R (R Z7361 u16 16) u64 64),Z2782,Z2782⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4240,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1354 90),(R Z5480 u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2201,(R (R Z6778 u16 16) u64 64),Z2201,Z2201⟩,⟨(R u90 Z2979 90),Z7507,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4573,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1563 90),Z5770,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u112 (R (R Z2485 u110 110) u111 111) 112),Z6870,(R u112 (R (R Z2485 u110 110) u111 111) 112),(R u112 (R (R Z2485 u110 110) u111 111) 112)⟩,⟨Z3246,(R Z7687 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u112 (R u78 Z819 78) 112),(R Z5206 u84 84),(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨Z1756,Z5871,Z1756,Z1756⟩,⟨Z2650,(R (R Z7306 u16 16) u64 64),Z2650,Z2650⟩,⟨Z3517,Z7846,Z3517,Z3517⟩⟩,⟨⟨(R u70 Z1140 70),(R Z5354 u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1931 109),(R Z6446 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2820 87),(R Z7377 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3800⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4290 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1392,(R (R Z5503 u22 22) u124 124),Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z6798,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z7577 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4600,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1605,Z5792,Z1605,Z1605⟩,⟨(R u113 Z2514 113),(R Z7060 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u124 124),Z7755,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),Z5252,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1815 107),Z6126,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),(R Z7327 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3613⟩,⟨⟨(R u87 Z1188 87),(R Z5383 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1988 70),Z6526,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2850,(R Z7395 u16 16),Z2850,Z2850⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1236 87),(R (R Z5412 u84 84) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2053 8),Z6678,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2881,(R Z7433 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4359 u22 22) u124 124),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u12 Z1421 12),Z5683,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2299 45),Z6829,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),Z7643,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4658,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1657,Z5819,Z1657,Z1657⟩,⟨(R u113 Z2551 113),Z7158,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3399,(R Z7790 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z999,Z5286,Z999,Z999⟩,⟨Z1866,(R Z6261 u16 16),Z1866,Z1866⟩,⟨(R Z2760 u22 22),(R Z7349 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3672⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4208,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u90 Z1341 90),(R Z5466 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2098 u72 72),(R Z6766 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2937 113),Z7480,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4510,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1483 29),Z5755,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6851,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3210 u110 110),Z7673,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4728 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1678,Z5848,Z1678,Z1678⟩,⟨(R u113 Z2612 113),Z7266,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,(R Z7822 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z1093 u93 93),(R Z5310 u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1885,Z6394,Z1885,Z1885⟩,⟨Z2787,(R Z7365 u16 16),Z2787,Z2787⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4248,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1359 90),(R (R Z5485 u22 22) u124 124),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2206 u110 110),Z6783,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u90 Z2992 90),Z7525,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4578 u124 124),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1573 29),Z5775,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2495 49),Z6874,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u111 111),(R Z7711 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5213 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,Z5982,Z1778,Z1778⟩,⟨Z2666,(R Z7310 u16 16),Z2666,Z2666⟩,⟨Z3545,(R Z7851 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u87 Z1176 87),(R (R Z5360 u84 84) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1955,Z6469,Z1955,Z1955⟩,⟨Z2827,(R (R Z7382 u16 16) u64 64),Z2827,Z2827⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4300 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1397,(R (R Z5507 u22 22) u124 124),Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z6803,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3047 u124 124),Z7593,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4610 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1615 87),Z5796,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2518 113),(R Z7064 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R Z7765 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z959 u23 23),Z5257,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),(R Z6166 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),(R Z7332 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3617⟩,⟨⟨(R u87 Z1192 87),(R Z5388 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2017,Z6574,Z2017,Z2017⟩,⟨Z2859,Z7399,Z2859,Z2859⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1198 87),(R (R Z5394 u84 84) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2025,(R Z6598 u64 64),Z2025,Z2025⟩,⟨Z2867,Z7406,Z2867,Z2867⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4310 u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1404,Z5666,Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u111 111),Z6812,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3075 u64 64),Z7606,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4618,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1625,Z5803,Z1625,Z1625⟩,⟨(R u49 Z2524 49),(R Z7106 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7777,Z3327,Z3327⟩⟩,⟨⟨(R u87 Z981 87),Z5273,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1847,Z6210,Z1847,Z1847⟩,⟨Z2731,(R Z7337 u16 16),Z2731,Z2731⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R u29 Z1267 29),(R Z5417 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2062 8),(R Z6698 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2886,Z7455,Z2886,Z2886⟩⟩,⟨⟨(R u8 Z305 8),Z4476,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u12 Z1432 12),Z5694,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2310 45),Z6839,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3179 u64 64),Z7649,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4680,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1664,(R Z5825 u124 124),Z1664,Z1664⟩,⟨(R u113 Z2556 113),(R Z7176 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,(R Z7796 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z1004,Z5292,Z1004,Z1004⟩,⟨Z1874,Z6302,Z1874,Z1874⟩,⟨Z2773,(R Z7354 u16 16),Z2773,Z2773⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4218,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1346 90),(R Z5472 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2960,Z7489,Z2960,Z2960⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4556,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5761,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u112 Z2478 112),Z6858,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R Z3236 u64 64),Z7678,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z773 u111 111),(R Z5198 u84 84),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5858,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R Z7295 u16 16),Z2628,Z2628⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩,⟨⟨(R u70 Z1129 70),(R (R Z5318 u22 22) u84 84),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1890,Z6418,Z1890,Z1890⟩,⟨(R Z2809 u23 23),(R Z7370 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3763⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4268 u84 84),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1383,(R (R Z5491 u22 22) u124 124),Z1383,Z1383⟩,⟨(R u43 Z2218 43),Z6790,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3007 43),Z7540,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4586,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1582,Z5784,Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z6883 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3294,(R Z7740 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z883,(R (R Z5219 u22 22) u124 124),Z883,Z883⟩,⟨Z1784,Z6002,Z1784,Z1784⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7319 u16 16) u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3574⟩,⟨⟨(R u87 Z1181 87),(R Z5375 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1967 u6 6),Z6486,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2834,(R (R Z7387 u16 16) u64 64),Z2834,Z2834⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1218 8),(R Z5399 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2044 u111 111),Z6618,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2873,Z7418,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z233 65),(R Z4344 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,Z5671,Z1410,Z1410⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6817 u64 64),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3105,Z7619,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z589 12),Z4636,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1636,(R Z5811 u124 124),Z1636,Z1636⟩,⟨(R u49 Z2528 49),Z7128,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,Z7782,Z3339,Z3339⟩⟩,⟨⟨Z992,Z5278,Z992,Z992⟩,⟨Z1856,(R Z6242 u16 16),Z1856,Z1856⟩,⟨Z2746,(R Z7341 u16 16),Z2746,Z2746⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1290 90),(R Z5448 u22 22),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2078,Z6739,Z2078,Z2078⟩,⟨Z2891,Z7462,Z2891,Z2891⟩⟩,⟨⟨(R u87 Z342 87),Z4488,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u29 Z1467 29),Z5703,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2323 109),Z6843,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3186,Z7656,Z3186,Z3186⟩⟩,⟨⟨(R u78 Z709 78),(R Z4710 u124 124),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1669,Z5833,Z1669,Z1669⟩,⟨(R u49 Z2576 49),Z7221,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7807 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1008,Z5299,Z1008,Z1008⟩,⟨Z1878,Z6350,Z1878,Z1878⟩,⟨Z2778,(R Z7358 u16 16),Z2778,Z2778⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4228,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1350 90),(R Z5477 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2176,(R Z6775 u16 16),Z2176,Z2176⟩,⟨(R Z2971 u26 26),Z7502,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4564,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u78 Z1559 78),Z5766,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z6864,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3241,Z7683,Z3241,Z3241⟩⟩,⟨⟨(R u78 Z806 78),(R Z5202 u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1749,Z5862,Z1749,Z1749⟩,⟨Z2646,(R Z7301 u16 16),Z2646,Z2646⟩,⟨Z3506,Z7843,Z3506,Z3506⟩⟩,⟨⟨(R u70 Z1135 70),(R (R Z5325 u22 22) u84 84),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u45 Z1904 45),Z6434,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2816,(R Z7374 u16 16),Z2816,Z2816⟩,Z3774⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4284 u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1389,(R (R Z5496 u22 22) u124 124),Z1389,Z1389⟩,⟨(R u43 Z2224 43),Z6795,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R Z7560 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z512,Z4594,Z512,Z512⟩,⟨Z1591,Z5788,Z1591,Z1591⟩,⟨(R u113 Z2511 113),(R Z7057 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3305,(R Z7747 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5249,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z1801 43),Z6022,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2694 49),(R Z7323 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3599⟩,⟨⟨(R u87 Z1185 87),(R Z5380 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1979 70),Z6510,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2844,(R Z7392 u16 16),Z2844,Z2844⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5405 u84 84) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2049,Z6662,Z2049,Z2049⟩,⟨Z2878,Z7428,Z2878,Z2878⟩⟩,⟨⟨(R u70 Z283 70),(R Z4356 u22 22),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1418,(R Z5677 u124 124),Z1418,Z1418⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6823,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u109 Z3134 109),Z7637,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4646,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5815 u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z7141,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3394,Z7787,Z3394,Z3394⟩⟩,⟨⟨Z996,Z5283,Z996,Z996⟩,⟨Z1862,(R Z6254 u16 16),Z1862,Z1862⟩,⟨(R Z2757 u22 22),(R Z7345 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4194 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1336 90),(R Z5453 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u112 Z2086 112),Z6758,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u113 Z2924 113),Z7475,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4504 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u29 Z1474 29),Z5707,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2327 109),(R Z6847 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3207 u110 110),(R Z7666 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z724,Z4720,Z724,Z724⟩,⟨Z1674,Z5837,Z1674,Z1674⟩,⟨(R u113 Z2603 113),Z7242,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R Z7817 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5307 u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1882,Z6374,Z1882,Z1882⟩,⟨Z2784,(R Z7362 u16 16),Z2784,Z2784⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4242 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1355 90),(R Z5481 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2202 u110 110),Z6779,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u90 Z2982 90),(R Z7511 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4574,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5771 u124 124),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u112 (R Z2486 u111 111) 112),Z6871,(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,⟨Z3248,Z7691,Z3248,Z3248⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5207 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,(R Z5872 u124 124),Z1768,Z1768⟩,⟨Z2651,(R Z7307 u16 16),Z2651,Z2651⟩,⟨Z3519,(R Z7847 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R u70 Z1141 70),(R Z5355 u84 84),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1939,Z6450,Z1939,Z1939⟩,⟨Z2821,(R Z7378 u16 16),Z2821,Z2821⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4292 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1393,(R Z5504 u22 22),Z1393,Z1393⟩,⟨(R u107 Z2229 107),Z6800,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z7582,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4606,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1606 87),(R Z5793 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2515 113),(R Z7061 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7756,Z3317,Z3317⟩⟩,⟨⟨Z936,Z5254,Z936,Z936⟩,⟨(R u107 Z1818 107),Z6134,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R Z7328 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3614⟩,⟨⟨(R u87 Z1189 87),(R Z5384 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1990 u110 110),Z6534,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2852,(R (R Z7396 u16 16) u64 64),Z2852,Z2852⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1242,(R Z5413 u84 84),Z1242,Z1242⟩,⟨Z2055,Z6682,Z2055,Z2055⟩,⟨Z2882,Z7444,Z2882,Z2882⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4360 u22 22) u124 124),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1422,(R Z5684 u124 124),Z1422,Z1422⟩,⟨(R u45 Z2306 45),Z6833,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3145 109),Z7644,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4660,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1658,(R Z5820 u124 124),Z1658,Z1658⟩,⟨(R u113 Z2552 113),(R Z7162 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,Z7791,Z3417,Z3417⟩⟩,⟨⟨Z1000,Z5288,Z1000,Z1000⟩,⟨Z1867,(R Z6266 u16 16),Z1867,Z1867⟩,⟨Z2762,(R Z7350 u16 16),Z2762,Z2762⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4213,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1342 90),(R Z5467 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,(R Z7482 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z363 8),Z4512,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1489 29),Z5757,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2337 45),Z6852,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7674,Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),Z4730,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5850 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7272,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,Z7825,Z3491,Z3491⟩⟩,⟨⟨Z1122,(R Z5311 u124 124),Z1122,Z1122⟩,⟨Z1886,Z6402,Z1886,Z1886⟩,⟨Z2789,(R Z7366 u16 16),Z2789,Z2789⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4249,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R Z5486 u22 22),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z6784,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2993 u124 124),Z7526,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z474 12),(R Z4580 u124 124),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1575 29),(R Z5776 u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2496 49),Z6875,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3262 u111 111),Z7723,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5214 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,Z5986,Z1779,Z1779⟩,⟨(R Z2675 u124 124),(R Z7311 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3546⟩,⟨⟨(R u87 Z1177 87),(R Z5361 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1960,Z6470,Z1960,Z1960⟩,⟨(R u87 Z2828 87),(R Z7383 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3814⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4302 u84 84) u124 124),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1398,(R Z5508 u22 22),Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z6804,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3061,(R Z7596 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u107 Z557 107),(R Z4611 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1616 87),Z5798,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2519 113),(R Z7065 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R Z7767 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z960,Z5268,Z960,Z960⟩,⟨(R u107 Z1830 107),Z6178,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),(R Z7333 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3618⟩,⟨⟨(R u87 Z1193 87),(R Z5389 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2018,Z6578,Z2018,Z2018⟩,⟨Z2863,Z7401,Z2863,Z2863⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29889 ok29889)
