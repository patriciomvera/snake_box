import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 882782497342455820) (lf 57349)) (node (lf 1315106069458231330) (lf 100066497314862) (lf 8560118009296671146032) (lf 1315106069458231330)) (node (lf 12953575607) (lf 8264979098121896673304) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 116560446980150) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454791) (lf 3359035) (lf 8781713106670514438158) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 927851487487967304) (lf 1071961172301299772) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 8855256897381701435422) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 116562057609292) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955783) (lf 3375473) (lf 13153894460) (lf 113810124955783)) (node (lf 132504104607913) (lf 837761899331797032) (lf 132504104607913) (lf 132504104607913)) (node (lf 12396716465226540220488) (lf 954865386858692648) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488510795824) (lf 1062965522885083192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 8781587017975575740452) (lf 31337759285257)) (node (lf 31339772715033) (lf 116562058149966) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 116561655726152) (lf 15101272265) (lf 15101272265)) (node (lf 13872496542763149099064) (lf 7231916385199915925512) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335435) (lf 3178773) (lf 1153049057351761932) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 900819991971561526) (lf 8707746005082144538672) (lf 88859811120685952352403462)) (node (lf 1441187619047669808) (lf 1008889885857775640) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 9150449853951027707962) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 3293509) (lf 101166076067876) (lf 7379454313395251101828)) (node (lf 97318390292645) (lf 14228676684) (lf 140753461166140) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 900806791993557022) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 950357387037261832) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559497) (lf 3187075) (lf 134154378182736) (lf 114910844559497)) (node (lf 16308986035) (lf 123156846215264) (lf 16308986035) (lf 16308986035)) (node (lf 1080987069898621072) (lf 9150485872852442087464) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 140753326932051) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972878684850667668) (lf 107213927727134) (lf 1153018272770555942) (lf 972878684850667668)) (node (lf 101717107875993) (lf 7379409281792660979736) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810643) (lf 900819985864507438) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 8560226073697495678984) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 17181032462) (lf 13221568645)) (node (lf 57727649128487) (lf 107214866579514) (lf 8560226096787239862322) (lf 57727649128487)) (node (lf 1630403) (lf 7084306415907579953182) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 9150593969139103825978) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 129753513033766) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 1080987068958376032) (lf 1153052360450097232) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 1117009266424610846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957302050988) (lf 1728572) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10268876947) (lf 83572547936280) (lf 8781397866791225835556) (lf 10268876947)) (node (lf 134152768077972) (lf 100065222426678) (lf 134152768077972) (lf 134152768077972)) (node (lf 729159) (lf 105564659515438) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 114358336749576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 1116999920575774750) (lf 8707745999584586399782) (lf 12550627467)) (node (lf 33539064487979) (lf 9150341748868272947224) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 927851479636181038) (lf 1843421) (lf 1843421)) (node (lf 17249034479) (lf 96766418878476) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 7231916388498450808846) (lf 13355786375)) (node (lf 92919941079177) (lf 927848738507571264) (lf 7674728341350577111096) (lf 92919941079177)) (node (lf 15503843527) (lf 1080958479173025822) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 1117009268706312256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3309923) (lf 130853695766576) (lf 1171471)) (node (lf 61027123585039) (lf 1116976280136253464) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071971074416656582) (lf 837761893560336424) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 950357389721616432) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691192343) (lf 113262785069134) (lf 1153022670682914852) (lf 3691192343)) (node (lf 135802505339063) (lf 927847086018904128) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 900822191598796858) (lf 1728663) (lf 1728663)) (node (lf 2040055) (lf 6494001586253917896712) (lf 2040055) (lf 2040055))) (node (node (lf 87421510402190) (lf 107214598930486) (lf 1044928579018129450) (lf 87421510402190)) (node (lf 1564735) (lf 83567984361496) (lf 1564735) (lf 1564735)) (node (lf 140752589619408) (lf 837769591349788726) (lf 140752589619408) (lf 140752589619408)) (node (lf 17248952513) (lf 6789149493632830849036) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 1071933684510588940) (lf 155659)) (node (lf 95119098552453) (lf 109962102112302) (lf 1153022671488221232) (lf 95119098552453)) (node (lf 12819325087) (lf 7600923333064909127704) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 954876382914658358) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111943) (lf 3244349) (lf 104463537258516) (lf 110512261111943)) (node (lf 10994736881380318601250) (lf 1008916280780783688) (lf 1044942872669356092) (lf 10994736881380318601250)) (node (lf 128107132035269) (lf 837756397210255390) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 136353669906508) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927828394321764490) (lf 3482023) (lf 15972810812) (lf 927828394321764490)) (node (lf 1080961228892078224) (lf 116559508013096) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353743) (lf 7379562412976084877352) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 116011630624828) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988180) (lf 900827138058944536) (lf 1153049058962374692) (lf 10330573028832560988180)) (node (lf 66524816023593) (lf 123159530569824) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564270233) (lf 14228488268) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283609) (lf 828737102253850632) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 872488965) (lf 3375385) (lf 1153055654421626892) (lf 872488965)) (node (lf 819747502366670982) (lf 116560447692854) (lf 8781587024572645507120) (lf 819747502366670982)) (node (lf 141300197744817) (lf 8265069170114444247064) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 8855337977568157040698) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3424585) (lf 114360215797796) (lf 1138699)) (node (lf 130303739125925) (lf 136352529055820) (lf 1153052359242137662) (lf 130303739125925)) (node (lf 7181279307) (lf 8855337962174994251806) (lf 7181279307) (lf 7181279307)) (node (lf 16846250155) (lf 1098994316682887176) (lf 16846250155) (lf 16846250155))) (node (node (lf 936845489248256140) (lf 3416479) (lf 17181769832) (lf 936845489248256140)) (node (lf 12416606373) (lf 102264245534766) (lf 12416606373) (lf 12416606373)) (node (lf 1728707) (lf 1080956277062467624) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 8707493781512778776584) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 837759151492251678) (lf 7231952430489609371686) (lf 1269787)) (node (lf 12953526425) (lf 8855148807692109463576) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 864793387331960878) (lf 1728715) (lf 1728715)) (node (lf 2056379) (lf 1153049057083326472) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 7010501416418004992014) (lf 11074183301)) (node (lf 31339370061861) (lf 1008908577555374138) (lf 1153049059901898802) (lf 31339370061861)) (node (lf 11953940559313576148996) (lf 8264898036627138740254) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 8265042170506912530496) (lf 16040911015) (lf 16040911015))) (node (node (lf 1207006482449645572) (lf 3391835) (lf 101166478721066) (lf 1207006482449645572)) (node (lf 34637904994343) (lf 756688309945958424) (lf 1153055660595642472) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 94569274654760) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929871) (lf 15838576723) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10268876933) (lf 92369916657704) (lf 6789194542823244169252) (lf 10268876933)) (node (lf 31339772796967) (lf 1080963975791640630) (lf 31339772796967) (lf 31339772796967)) (node (lf 974931) (lf 14228488238) (lf 974931) (lf 974931)) (node (lf 1675405039932162148) (lf 134149546344456) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 120956615032972) (lf 107213658374184) (lf 8707908129171172032550) (lf 120956615032972)) (node (lf 94905178124557991190806554) (lf 864785696656195608) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778271) (lf 113254932774958) (lf 778271) (lf 778271)) (node (lf 17248936127) (lf 130851279847436) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 1153022669206519822) (lf 11208417415)) (node (lf 101716168335497) (lf 1008911880586788928) (lf 8707800052675719594040) (lf 101716168335497)) (node (lf 57729259986953) (lf 864777994169073694) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 927851479636213832) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43432789794823) (lf 3228009) (lf 114361155321906) (lf 43432789794823)) (node (lf 62126769446959) (lf 819742003264143390) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071970524325265550) (lf 1008898681950552104) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 950373882396278832) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 14228676752) (lf 1044925280483246116) (lf 10671562903)) (node (lf 100617327796375) (lf 1116998270368809024) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004269683425430) (lf 1008908582655885370) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16577880247) (lf 7010510420318724866056) (lf 16577880247) (lf 16577880247))) (node (node (lf 855771350710796430) (lf 107215270019136) (lf 8707718980185845383210) (lf 855771350710796430)) (node (lf 35738356211759) (lf 6863008534118911098904) (lf 35738356211759) (lf 35738356211759)) (node (lf 942187) (lf 9150422830154240180278) (lf 942187) (lf 942187)) (node (lf 141303956119745) (lf 8560054939110678544396) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1153025967607234572) (lf 1204357)) (node (lf 11611185285) (lf 14228676654) (lf 1044931877553012784) (lf 11611185285)) (node (lf 35738356260921) (lf 9150449835259330035736) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315726437) (lf 8855446061760190873654) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 3375425) (lf 738671706776043540) (lf 92919001325701)) (node (lf 102815948431499) (lf 1080973874818842696) (lf 1062963868517138492) (lf 102815948431499)) (node (lf 128106595131529) (lf 9150422816960100646942) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1080980472626806862) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 3252619) (lf 129755123646526) (lf 97316511015053)) (node (lf 11289668611578869858322) (lf 11543904302) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085524113) (lf 8265006128515753967656) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 130856044576828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 765703200144965670) (lf 84122774184073)) (node (lf 11511308765289750265880) (lf 1117015862554853472) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007709) (lf 123159530799200) (lf 1007709) (lf 1007709)) (node (lf 141303956185273) (lf 1153022668803866632) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 93468018163726) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1080963977066709046) (lf 8781695110963702595632) (lf 1035927981061849222)) (node (lf 140750441922744) (lf 1080980469002928152) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 1080966172667117626) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3440973) (lf 17181212708) (lf 9597722763)) (node (lf 130304007577741) (lf 123159530725472) (lf 9003056050843736145988) (lf 130304007577741)) (node (lf 1053955576127045770) (lf 1008893184392658974) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194667) (lf 116007872462860) (lf 7584194667) (lf 7584194667))) (node (node (lf 3422724115) (lf 3539325) (lf 17181818990) (lf 3422724115)) (node (lf 16443138213) (lf 113259361976366) (lf 16443138213) (lf 16443138213)) (node (lf 121510330671253) (lf 9150512894450206359592) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107209818288) (lf 639585917903945736) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1302683) (lf 900809546275553310) (lf 1153022670817132582) (lf 1302683)) (node (lf 16711622809) (lf 6715371531134182948888) (lf 16711622809) (lf 16711622809)) (node (lf 1663131) (lf 1008908577555300398) (lf 1663131) (lf 1663131)) (node (lf 7315628093) (lf 1153055654153191432) (lf 7315628093) (lf 7315628093)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8781388847497343172622) (lf 1105927)) (node (lf 57728185999397) (lf 1080971125435793466) (lf 936849882932019256) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 819749700785061918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 116561118068800) (lf 1908841) (lf 1908841))) (node (node (lf 9731940491) (lf 3440993) (lf 97868346441776) (lf 9731940491)) (node (lf 61027123601455) (lf 837753103238774808) (lf 61027123601455) (lf 61027123601455)) (node (lf 100948774286038799349235726) (lf 900814494748966952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995246) (lf 950356289538883622) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108257235077) (lf 102265521307706) (lf 8781442902787499622436) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 102264245682234) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974871) (lf 837769597792239670) (lf 974871) (lf 974871)) (node (lf 16712114389) (lf 6789140484234552836104) (lf 16712114389) (lf 16712114389))) (node (node (lf 14765162636) (lf 116561320149032) (lf 1153051258119880742) (lf 14765162636)) (node (lf 855786745484361882) (lf 116559776514072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457348696) (lf 123159530176558) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140754267586750) (lf 738667308729532428) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 40133852209157) (lf 3277107) (lf 1071934784022216718) (lf 40133852209157)) (node (lf 128104447385737) (lf 1080969474624847936) (lf 1153049060304551992) (lf 128104447385737)) (node (lf 57729796874249) (lf 1008893184392413214) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 8265069196502723313736) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593105864873598986) (lf 3244397) (lf 104465953177656) (lf 9961593105864873598986)) (node (lf 1369155863667154984) (lf 86871082893342) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434573) (lf 7084369471799921393704) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 950360688390766642) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 131954482741360) (lf 140748494700580) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1008916277358231624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 105564659613760) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 1153012773199069192) (lf 2039929) (lf 2039929))) (node (node (lf 352291) (lf 14228676780) (lf 1153035865225297962) (lf 352291)) (node (lf 34638576148511) (lf 7600878297068635340824) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 8265006136212335362102) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 8781442889593360089100) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 9002947933666353479692) (lf 1204359)) (node (lf 30239724216359) (lf 837769597188259894) (lf 8707718983484380266544) (lf 30239724216359)) (node (lf 11806208975238779568176) (lf 8855337958876459368472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 7600923351756606799930) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261177481) (lf 3522881) (lf 1153035863748902932) (lf 110512261177481)) (node (lf 1053944578930204834) (lf 1117002671837872200) (lf 1071984262045827132) (lf 1053944578930204834)) (node (lf 8560262142083443769540) (lf 954868684722536478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 1117015867118256224) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559503) (lf 3449251) (lf 17181474884) (lf 114910844559503)) (node (lf 12550856883) (lf 109962706681928) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 7600959370658021179432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419347177) (lf 1062957271447396420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280490633) (lf 1116999920173121560) (lf 792724797909237798) (lf 119307280490633)) (node (lf 16711622839) (lf 711652307095502872) (lf 16711622839) (lf 16711622839)) (node (lf 1007691) (lf 1117015864433901664) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812229816) (lf 1071931485487333384) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 104463134605326) (lf 4630814725)) (node (lf 22542605918217) (lf 878307492936286266) (lf 8707691962986127622194) (lf 22542605918217)) (node (lf 1597507) (lf 774711505487986718) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 9150512904345811009594) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3440975) (lf 11140562982) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 131955623329859) (lf 8781695128555888640080) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 8265069173412979130398) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144652) (lf 14161362986) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7748434236364146507923) (lf 100066497421366) (lf 747687702123823140) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 136349106503726) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834406036) (lf 9150593959243499175976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 96766150443016) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 116561320067102) (lf 1071947978161750054) (lf 10671579283)) (node (lf 9150449853405433495704) (lf 756688305382555672) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 6510321741) (lf 116561117970478) (lf 6510321741) (lf 6510321741)) (node (lf 1711434935858593852) (lf 639588116927201292) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 765690006005432334) (lf 2617368583)) (node (lf 57727649128457) (lf 900827140743299136) (lf 140749836877880) (lf 57727649128457)) (node (lf 5302198343) (lf 94568603811870) (lf 5302198343) (lf 5302198343)) (node (lf 66527500738633) (lf 954876383585747008) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95117487743109) (lf 3539297) (lf 107763951239216) (lf 95117487743109)) (node (lf 61026049810471) (lf 927825095786348568) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 1008900885806055464) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 950367284655325222) (lf 16175194347) (lf 16175194347))) (node (node (lf 1745045) (lf 105562780491840) (lf 7010591500505180471332) (lf 1745045)) (node (lf 105015777091763) (lf 1080966174814896186) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 1008906383632629814) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 8707601867903835865096) (lf 8121147507) (lf 8121147507))) (node (node (lf 10551960982613777399822) (lf 1116999921246863400) (lf 828755793951522858) (lf 10551960982613777399822)) (node (lf 1126002723126591642) (lf 819738698689396760) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214430691536) (lf 1117015860944044078) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 17249018097) (lf 8707601870102859120652) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 8707745986390446866446) (lf 79791760605869319544422404)) (node (lf 6789194545579406164104) (lf 1116999922857476160) (lf 1153052358839484472) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 7379517371482252951582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 1080980472224153672) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87420906365063) (lf 3211631) (lf 130854232637496) (lf 87420906365063)) (node (lf 106114751766673) (lf 1116979578671136798) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 9150404808059149271080) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 116010825252920) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6715326495144419672198) (lf 878294296514854936) (lf 8707745998485074772004) (lf 6715326495144419672198)) (node (lf 1515577) (lf 14228258892) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 1080969475228827712) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164280) (lf 8560054936911655288840) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1400995) (lf 136350985551907) (lf 7231925414389403238448) (lf 1400995)) (node (lf 106115691405495) (lf 9150404799263056248856) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 7600959378354602573878) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 7674674273965792755724) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 936825693676208140) (lf 90117)) (node (lf 10773348921001831055364) (lf 107214597963822) (lf 8707691961886615994416) (lf 10773348921001831055364)) (node (lf 12953575583) (lf 8855274908481676066840) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1008906378532192310) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 3391803) (lf 1153052356020912142) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 116561655652424) (lf 1098982770468175932) (lf 8560118009301034107016)) (node (lf 114912455614601) (lf 9150404802561591132190) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 1080977167783411788) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 711647915559436422) (lf 3408241) (lf 13959299132) (lf 711647915559436422)) (node (lf 132503030800529) (lf 864783497096069160) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085573321) (lf 8264979106917989695528) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 1071972722139840568) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 48932092846089) (lf 878301993096364056) (lf 8707908128071660404772) (lf 48932092846089)) (node (lf 66524279136297) (lf 1008919575893114958) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950553) (lf 1008916279237279816) (lf 16711950553) (lf 16711950553)) (node (lf 141303956300009) (lf 7674638242969750470664) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1597579) (lf 3277077) (lf 8781713105571002810380) (lf 1597579)) (node (lf 100616656707719) (lf 107214598144054) (lf 1153029268558086192) (lf 100616656707719)) (node (lf 1441187618913452080) (lf 1080947480969445400) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 900822185156345914) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 11006345252) (lf 7379454317793297612932)) (node (lf 97318390292621) (lf 123156241842252) (lf 1153029269497610302) (lf 97318390292621)) (node (lf 8560262142083443753096) (lf 7600959365160463040542) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 950360685572194312) (lf 16846282987) (lf 16846282987))) (node (node (lf 792713258540826760) (lf 3219847) (lf 17181573200) (lf 792713258540826760)) (node (lf 102816619585683) (lf 131952939237488) (lf 102816619585683) (lf 102816619585683)) (node (lf 942163) (lf 927833887450169384) (lf 942163) (lf 942163)) (node (lf 141303419314385) (lf 6051162634893771505672) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7969822186296669536392) (lf 107212987285534) (lf 7010564480006927826982) (lf 7969822186296669536392)) (node (lf 136901614297257) (lf 711652309108768792) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810635) (lf 116560446799918) (lf 1810635) (lf 1810635)) (node (lf 1007675) (lf 1153035862943596552) (lf 1007675) (lf 1007675)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 6125057700878335901710) (lf 10000375941)) (node (lf 31338833174537) (lf 927848738104918074) (lf 8707800049377184710706) (lf 31338833174537)) (node (lf 1663171) (lf 7379454321087469649950) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 9150666026733141884986) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3424599) (lf 130853024677926) (lf 1155085)) (node (lf 34637904994347) (lf 1117015865977405536) (lf 8781713156148537688168) (lf 34637904994347)) (node (lf 100344827885064449117683724) (lf 8855446048566051340318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833233580) (lf 13154017348) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268876947) (lf 107212585435160) (lf 1153012775078117412) (lf 10268876947)) (node (lf 134152365310100) (lf 927841588460765238) (lf 134152365310100) (lf 134152365310100)) (node (lf 974937) (lf 109962706092078) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 10403094669) (lf 94569275613224) (lf 8560226090190170095654) (lf 10403094669)) (node (lf 34638576115755) (lf 94568200912920) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810645) (lf 116561654906926) (lf 1810645) (lf 1810645)) (node (lf 17249034431) (lf 9395732492) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 10134610055) (lf 3326251) (lf 801718803024461838) (lf 10134610055)) (node (lf 128104447402149) (lf 116561118781504) (lf 8707746009480191049784) (lf 128104447402149)) (node (lf 13893165191) (lf 1116987276192055326) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 8855446067257749012544) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 25840603750411) (lf 3342691) (lf 134152230699056) (lf 25840603750411)) (node (lf 1450033) (lf 756691608480841758) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 864783491727212584) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040943823) (lf 950360688256548912) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080563219) (lf 14228258851) (lf 855774093315112996) (lf 2080563219)) (node (lf 101717107859607) (lf 116561118625856) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 102266124730426) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 6567788562548890320904) (lf 16712130791) (lf 16712130791))) (node (node (lf 104464276209814) (lf 102266125443130) (lf 1062942977796046890) (lf 104464276209814)) (node (lf 35738356244535) (lf 116558433468440) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 954865387798216758) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 747674507984289804) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 140746884087820) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 109964249595950) (lf 855780690384879664) (lf 125905692598437)) (node (lf 12819292319) (lf 954868684319883288) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 8265069186607118663734) (lf 1597603) (lf 1597603))) (node (node (lf 84122371432581) (lf 3277117) (lf 114359142055956) (lf 84122371432581)) (node (lf 10994736874783047434250) (lf 1080973869248479267) (lf 1071964470836232252) (lf 10994736874783047434250)) (node (lf 114912455598217) (lf 7600896314765679738910) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 1117015860944044108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927828394321764486) (lf 3506545) (lf 2097212) (lf 927828394321764486)) (node (lf 1080969475564863632) (lf 1008898685172187176) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085573265) (lf 864783492532666408) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107185) (lf 116012436029500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252196339615170568) (lf 107212584878104) (lf 8781713118765142343716) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 131955623592048) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711884953) (lf 123156845822028) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283577) (lf 8560117987306438590472) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 666610814203101198) (lf 1409359877)) (node (lf 1035927981128999074) (lf 116561320263734) (lf 9002947953457562779696) (lf 1035927981128999074)) (node (lf 141300197695665) (lf 8855364980474223640600) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 9150485882748046737466) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3457353) (lf 127554355527716) (lf 1006739467)) (node (lf 130303739125901) (lf 116562058567758) (lf 1153035866970128452) (lf 130303739125901)) (node (lf 5167996939) (lf 9150485867354883948574) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 950350790235832332) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845489248256136) (lf 3441021) (lf 130857722298476) (lf 936845489248256136)) (node (lf 12416606357) (lf 105562780467246) (lf 12416606357) (lf 12416606357)) (node (lf 1990867) (lf 1116985074618302504) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014928) (lf 1152998479547695112) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080595987) (lf 878304192522305566) (lf 8560118003799113007142) (lf 2080595987)) (node (lf 16711688377) (lf 9150296712871999160344) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 900822184887795758) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 8781713103371979554824) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 7231862345302922264590) (lf 13221666949)) (node (lf 26940786647049) (lf 1008913531397734458) (lf 1153051258925187122) (lf 26940786647049)) (node (lf 11953940561512599404548) (lf 8855193846986918133790) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 8855337980866691924032) (lf 16577781927) (lf 16577781927))) (node (node (lf 147339658502154) (lf 3318163) (lf 114360618450986) (lf 147339658502154)) (node (lf 26941189316623) (lf 94568201715736) (lf 1153052362329145452) (lf 26941189316623)) (node (lf 1695823) (lf 819749701456150568) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 2097235) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1253525) (lf 107213659177000) (lf 792723698397610020) (lf 1253525)) (node (lf 34638441930791) (lf 1116992772810670134) (lf 34638441930791) (lf 34638441930791)) (node (lf 679959) (lf 123156845821998) (lf 679959) (lf 679959)) (node (lf 16712114419) (lf 17180983304) (lf 16712114419) (lf 16712114419))) (node (node (lf 14765211796) (lf 819747502097350696) (lf 8781695105466144456742) (lf 14765211796)) (node (lf 105015911276715) (lf 900814493675225112) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 14227701806) (lf 1843297) (lf 1843297)) (node (lf 16846282943) (lf 17181016076) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 882783596854083598) (lf 13356032135)) (node (lf 128105521160359) (lf 1008911876090257472) (lf 1153035866164822072) (lf 128105521160359)) (node (lf 57729796874309) (lf 900806791724908574) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 116561654939720) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863667727) (lf 3309929) (lf 129754318340146) (lf 43433863667727)) (node (lf 62126769446953) (lf 837756401773658142) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 1080956277062221864) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1062965522348212272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 123156242235488) (lf 1062939679261163556) (lf 10268893319)) (node (lf 105015642742935) (lf 109960827076680) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1080966176693944378) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 8560036922513145774088) (lf 2023655) (lf 2023655))) (node (node (lf 1335331) (lf 13087637580) (lf 8560172049193664806954) (lf 1335331)) (node (lf 35738356211743) (lf 7084369463003828371480) (lf 35738356211743) (lf 35738356211743)) (node (lf 942115) (lf 864791189114060854) (lf 942115) (lf 942115)) (node (lf 141303419248833) (lf 792710504258076684) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 8707745985290935238668) (lf 1335429)) (node (lf 15369347237) (lf 123158389325870) (lf 1071953475719888944) (lf 15369347237)) (node (lf 35738356260913) (lf 900803493458673688) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258181) (lf 9150593966940080570422) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 3408193) (lf 7674638249566820237332) (lf 110511187370117)) (node (lf 129205167038635) (lf 1117002666804314147) (lf 1071971067906097212) (lf 129205167038635)) (node (lf 128107668971721) (lf 7379562407478526738462) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 9150593980134220103758) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 3375481) (lf 134153170223166) (lf 114908697059469)) (node (lf 11289920815357227327522) (lf 100067102031926) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178546321) (lf 8855301938875533361192) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 17181597756) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094462613) (lf 1080947480969109528) (lf 7010528451209908797478) (lf 101715094462613)) (node (lf 12953526455) (lf 1117024658647875696) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 131955623821424) (lf 761883) (lf 761883)) (node (lf 141303956054201) (lf 882780298319200264) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 96766553096206) (lf 4630618117)) (node (lf 1384489) (lf 1080971125167358006) (lf 8781713125362212110384) (lf 1384489)) (node (lf 140750441922736) (lf 1117009266021957656) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443547813) (lf 1116994970222952506) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3490125) (lf 93469628776486) (lf 10403029131)) (node (lf 130303739076749) (lf 123159530176579) (lf 1153049061109858372) (lf 130303739076749)) (node (lf 42336231399437) (lf 1080950779504328734) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 950357387439915022) (lf 7315742797) (lf 7315742797))) (node (node (lf 10134659219) (lf 3383707) (lf 17181868148) (lf 10134659219)) (node (lf 16443138197) (lf 14228258862) (lf 16443138197) (lf 16443138197)) (node (lf 134704470204565) (lf 1008922876038610984) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464106941382832) (lf 1152999579059339272) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269907) (lf 900827138461597726) (lf 855775192826740774) (lf 1269907)) (node (lf 136902151184553) (lf 6862945483724127797272) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056347) (lf 1116994970222805038) (lf 2056347) (lf 2056347)) (node (lf 1711434936395595868) (lf 78074720927756) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1153011674090078222) (lf 1006706695)) (node (lf 57727112224777) (lf 1116994973108994106) (lf 1044936275599523896) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 837764099294576670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 1008911876090331200) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95117487743115) (lf 3473761) (lf 101166881374256) (lf 95117487743115)) (node (lf 61026184060943) (lf 864774701003046936) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 94569274900520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 950357389050527782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295441557) (lf 107214867136570) (lf 1153018272636338212) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 927843787484020794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 864791195556511798) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 738665109706276872) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 792726996932493354) (lf 1302559)) (node (lf 1126004372998078634) (lf 1008900884732313624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348688) (lf 131955623329838) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140754267521214) (lf 7010501415318493364236) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 1098956382189092878) (lf 40134926082057)) (node (lf 101716705222793) (lf 1080971125838446656) (lf 8781713129760258621496) (lf 101716705222793)) (node (lf 57730333745161) (lf 1116979577059917854) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803301) (lf 8855365006862502707272) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593105864873598982) (lf 3309933) (lf 114361557975096) (lf 9961593105864873598982)) (node (lf 106114751766697) (lf 116558836924446) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 7379517376979811090472) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 1044951123972915250) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546503) (lf 136350381768824) (lf 1153025969217847332) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 1080973871396290632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 927847087897952320) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295481) (lf 6494019600652427411464) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 417827) (lf 123156846370912) (lf 8781695107665167712298) (lf 417827)) (node (lf 34638576082975) (lf 954863186761662488) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 8855301946572114755638) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 1153018271025725452) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1153035863212032012) (lf 1335431)) (node (lf 56628540203047) (lf 878304194132918326) (lf 1153025970023153712) (lf 56628540203047)) (node (lf 11806208975238779568176) (lf 9150485864056349065240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 954868686601584698) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261243017) (lf 3547567) (lf 1153049057888632852) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 113262784528460) (lf 140753058463804) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 8265006123018195828766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 1117024663211278448) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 3473785) (lf 127557308317776) (lf 97316510998665)) (node (lf 12282388627) (lf 11543904332) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360086160) (lf 954873083440201768) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 140751650029648) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007061) (lf 756694358199435294) (lf 7010555472807673069606) (lf 119309428007061)) (node (lf 106115288719529) (lf 6715326495137909162008) (lf 106115288719529) (lf 106115288719529)) (node (lf 614427) (lf 1117024660526923888) (lf 614427) (lf 614427)) (node (lf 9187586568371679461560) (lf 140746615652360) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 114358739402766) (lf 9463472261)) (node (lf 57727112241189) (lf 900822190994817082) (lf 1153022671622438962) (lf 57727112241189)) (node (lf 565315) (lf 756691601904173086) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1008922877246570554) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3457359) (lf 104464745218086) (lf 13624270987)) (node (lf 1062946280693907596) (lf 131955624009840) (lf 1153049061915164752) (lf 1062946280693907596)) (node (lf 51132458639373) (lf 9150512888952648220702) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873069) (lf 14161412144) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 136352529055779) (lf 7674593222366639472676) (lf 1220629)) (node (lf 16443023509) (lf 837769595913191478) (lf 16443023509) (lf 16443023509)) (node (lf 9002984002601856041108) (lf 9150666016837537234984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 101164197019656) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 140748628918310) (lf 10671579275)) (node (lf 1531963) (lf 954855490180153368) (lf 1531963) (lf 1531963)) (node (lf 794717) (lf 1008911876090232878) (lf 794717) (lf 794717)) (node (lf 14020074998952721350716) (lf 1152999579327774732) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 8560054940210190172174) (lf 9597689991)) (node (lf 57728185999369) (lf 105558217064483) (lf 8560145035292481929272) (lf 57728185999369)) (node (lf 98531217785703672605851654) (lf 927836091842150430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 8265069192104676802624) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11611021453) (lf 3162467) (lf 114361021104176) (lf 11611021453)) (node (lf 34637770743823) (lf 116558434271256) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 1080958479844114472) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 950373881725190182) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 107215269789760) (lf 7674674287159932289060) (lf 14295408773)) (node (lf 101717107957927) (lf 1116994971833925690) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 1080963977670688822) (lf 1777815) (lf 1777815)) (node (lf 8121147495) (lf 8781388844198808289288) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960982613777367054) (lf 11544059950) (lf 8707691958588081111082) (lf 10551960982613777367054)) (node (lf 9224227823600260169882) (lf 837753097467314200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709823844560) (lf 1117024657037197358) (lf 123709823844560) (lf 123709823844560)) (node (lf 17249018081) (lf 8781388846397831544844) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740205152083657170950) (lf 3178809) (lf 8707908115977032499214) (lf 9740205152083657170950)) (node (lf 8560118009301034123428) (lf 109962102145096) (lf 936853181466918972) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 819741998700740638) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 1117009269243183176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431687) (lf 3244399) (lf 134152767569976) (lf 113809185431687)) (node (lf 132504104607917) (lf 94569275457576) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 7084387486198430908456) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 950367285863284792) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 94568939978776) (lf 8781532974780047196196) (lf 1253401)) (node (lf 35737953558569) (lf 123154966773836) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 1116998272247857216) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466033208) (lf 6789194527430081380360) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1466531) (lf 136350985904248) (lf 7674647272159237783600) (lf 1466531)) (node (lf 106115691405471) (lf 7379535382582227583000) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 954873084379725878) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1044912086343712780) (lf 155653)) (node (lf 1315106069256880132) (lf 107214866432046) (lf 8781478938181588418608) (lf 1315106069256880132)) (node (lf 105015911309471) (lf 9150422813661565763608) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 1080963973643862070) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 3522875) (lf 1153055654555844622) (lf 92919001325703)) (node (lf 1400875) (lf 116561655914568) (lf 140750239547452) (lf 1400875)) (node (lf 128106595147913) (lf 7084387480700872769566) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 123159530176588) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600770206283894702214) (lf 3441009) (lf 15570108476) (lf 7600770206283894702214)) (node (lf 132504104607889) (lf 900812294115098664) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595529) (lf 8855274917277769089064) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 1098994319904112696) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330428896601853558792) (lf 878304192119652376) (lf 8781695104366632828964) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 1080977169931173966) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272217) (lf 1080973873275338824) (lf 15101272217) (lf 15101272217)) (node (lf 141303956299961) (lf 8560081958509419560968) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1597587) (lf 3293461) (lf 1153051256375050252) (lf 1597587)) (node (lf 127005875314855) (lf 927841589735833654) (lf 8560226095687728234544) (lf 127005875314855)) (node (lf 106115691389105) (lf 1116976278525280280) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 7600959380553625829434) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399558) (lf 3342663) (lf 104464611000356) (lf 7379454317793767399558)) (node (lf 130304007577771) (lf 123158389325900) (lf 8560226103384309628990) (lf 130304007577771)) (node (lf 1663051) (lf 954873082769113118) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 116007604027400) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 3375485) (lf 129757942218856) (lf 936828446616682632)) (node (lf 133603213631667) (lf 136350985748600) (lf 133603213631667) (lf 133603213631667)) (node (lf 679955) (lf 116559507456040) (lf 679955) (lf 679955)) (node (lf 141303419314353) (lf 630578718649188360) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878684850667656) (lf 819744752982736926) (lf 8560090982201348735014) (lf 972878684850667656)) (node (lf 136901614297241) (lf 954849992621932568) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056413) (lf 1008906378532012078) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 8707908112678497615880) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 6493992582353198022670) (lf 11074117765)) (node (lf 57728185999399) (lf 116561320296506) (lf 8707908135768241799218) (lf 57728185999399)) (node (lf 1613893) (lf 7600815249972386922526) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 7600959383852160712768) (lf 15638257863) (lf 15638257863))) (node (node (lf 147335430619140) (lf 3490135) (lf 17181229094) (lf 147335430619140)) (node (lf 26941189349391) (lf 1117024662070427760) (lf 9003074085033454960744) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 9150593953745941037086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957302001836) (lf 13959323728) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1220755) (lf 89620802043934) (lf 765702100633337892) (lf 1220755)) (node (lf 134152767963284) (lf 116560447537206) (lf 134152767963284) (lf 134152767963284)) (node (lf 729111) (lf 11543347246) (lf 729111) (lf 729111)) (node (lf 8121131123) (lf 129751499767816) (lf 8121131123) (lf 8121131123))) (node (node (lf 14832279693) (lf 107213927809064) (lf 8707800042780114944038) (lf 14832279693)) (node (lf 94905178124558541550665754) (lf 819749700382408728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1080973869248479278) (lf 794719) (lf 794719)) (node (lf 17249001711) (lf 104463000387596) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 8560090969007209201678) (lf 11208351879)) (node (lf 97318121824393) (lf 116561320345664) (lf 1153029269094957112) (lf 97318121824393)) (node (lf 15503777927) (lf 819741997224280094) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 9150593972437638709312) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789794827) (lf 3178857) (lf 17181311024) (lf 43432789794827)) (node (lf 35737416622121) (lf 94568604368926) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416656526) (lf 92364077383720) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 116010288382000) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691241495) (lf 14228414608) (lf 882795691481989156) (lf 3691241495)) (node (lf 135802102669479) (lf 1008911879311720512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 927843789363068986) (lf 1630359) (lf 1630359)) (node (lf 16712130743) (lf 6789149491433807593480) (lf 16712130743) (lf 16712130743))) (node (node (lf 104464276209806) (lf 107214867365946) (lf 1071950177185005610) (lf 104464276209806)) (node (lf 35738356244527) (lf 1008889885857529880) (lf 35738356244527) (lf 35738356244527)) (node (lf 876645) (lf 8264979114614571089974) (lf 876645) (lf 876645)) (node (lf 141303956250849) (lf 8707610877302113878028) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 7231979437793722482700) (lf 1106053)) (node (lf 11342749829) (lf 13086851118) (lf 882802288551755824) (lf 11342749829)) (node (lf 864796144299327646) (lf 8265006119719660945432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 1008922876978135094) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 3277119) (lf 127553281785876) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 1080973872671359048) (lf 140750642249788) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 954865386187603998) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 1117024657037197388) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927828394254614662) (lf 3539313) (lf 114361960628286) (lf 927828394254614662)) (node (lf 1080969475564830864) (lf 1080956279210246184) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132505178595473) (lf 7600923341861002149928) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363561) (lf 127557509644348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560988168) (lf 927848735823216664) (lf 1153051257985663012) (lf 10330573028832560988168)) (node (lf 66524279021593) (lf 136353670103160) (lf 66524279021593) (lf 66524279021593)) (node (lf 9150593986187708924056) (lf 116562058379342) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641238713) (lf 8707691939896383438856) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483101701) (lf 3473689) (lf 90169483231246) (lf 2483101701)) (node (lf 1035920284480454790) (lf 1008906383028650038) (lf 1153035865627951152) (lf 1035920284480454790)) (node (lf 106115624272048) (lf 9150512885654113337368) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 116560715415610) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3375437) (lf 129753378816036) (lf 2885787659)) (node (lf 97318390243469) (lf 1008919579315667022) (lf 8707908145663846449220) (lf 97318390243469)) (node (lf 15772278987) (lf 927828389892030494) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 950356287794053132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248239752) (lf 3473789) (lf 134156257230956) (lf 936845489248239752)) (node (lf 16443187379) (lf 109960827043886) (lf 16443187379) (lf 16443187379)) (node (lf 1728659) (lf 954876381975134248) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 6051171642093026263048) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080595979) (lf 864780749256523806) (lf 8707691956389057855526) (lf 2080595979)) (node (lf 12416524441) (lf 774711505085333528) (lf 12416524441) (lf 12416524441)) (node (lf 1728667) (lf 102259682132014) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 1153051256106614792) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 8560027918612425900046) (lf 13221798021)) (node (lf 57727649128485) (lf 1080966172666970147) (lf 855785088431390776) (lf 57727649128485)) (node (lf 117111478853765) (lf 9150341752166807830558) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 9150485886046581620800) (lf 15503777959) (lf 15503777959))) (node (node (lf 1207006482449645572) (lf 3375457) (lf 130853293113386) (lf 1207006482449645572)) (node (lf 61026184060967) (lf 83572547764248) (lf 1153055660864077932) (lf 61026184060967)) (node (lf 61028331806735) (lf 837764099965665320) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 2097363) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295441557) (lf 13087408174) (lf 7231916400593078714404) (lf 14295441557)) (node (lf 34638307680295) (lf 864793392700719162) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 131952938975278) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 6125057697579801018376) (lf 16443662549) (lf 16443662549))) (node (node (lf 14765211788) (lf 878304193193394216) (lf 1153049059096592422) (lf 14765211788)) (node (lf 105015911211163) (lf 94568201158680) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 123151745384494) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16577847487) (lf 6125057699778824273932) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 936826793187835918) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 1008913531800387648) (lf 8707908139066776682552) (lf 97318121808009)) (node (lf 44535120437257) (lf 86866519244830) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 1080973869248512072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961448981879698046982) (lf 3342697) (lf 17181327410) (lf 9961448981879698046982)) (node (lf 1369129474381430824) (lf 864777999537930270) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 44535523156041) (lf 1116985074618056744) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 1098994319367241776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 123158389719136) (lf 1071946878650122276) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 927851484065415240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1116994973712973882) (lf 6510288969) (lf 6510288969)) (node (lf 2023607) (lf 8707610875103090622472) (lf 2023607) (lf 2023607))) (node (node (lf 303139) (lf 113262785298510) (lf 8560226092389193351210) (lf 303139)) (node (lf 35738356146207) (lf 7379517368183718068248) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 7600923349557583544374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157561459784024256) (lf 8560081960708442816524) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 9002893890470824935436) (lf 1597573)) (node (lf 8412490009117514285188) (lf 131954482479150) (lf 140749300006960) (lf 8412490009117514285188)) (node (lf 35738356228145) (lf 7600959361861928157208) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 9150666024534118629430) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 3440961) (lf 882786895388966932) (lf 92919001391241)) (node (lf 129204227498123) (lf 1117002669690388552) (lf 140751447654460) (lf 129204227498123)) (node (lf 119311039013001) (lf 864777994974527518) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742795) (lf 9150666037728258162766) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316511015049) (lf 3408249) (lf 17181425726) (lf 97316511015049)) (node (lf 11289920813158002606098) (lf 102266125287482) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353681) (lf 9150449844055423057960) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 140750239719486) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715094462601) (lf 1080947480969371672) (lf 8560054953404329705510) (lf 101715094462601)) (node (lf 12416639145) (lf 6198817661073102192664) (lf 12416639145) (lf 12416639145)) (node (lf 680011) (lf 136353670332536) (lf 680011) (lf 680011)) (node (lf 9445854497302812360920) (lf 936823494652952584) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 101164599672846) (lf 2483200005)) (node (lf 26940786663461) (lf 1116999922186387510) (lf 1153051258790969392) (lf 26940786663461)) (node (lf 1153027620231119024) (lf 9150593950447406153752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 954876383183093818) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3359055) (lf 96768163708966) (lf 11476770955)) (node (lf 792728653582860428) (lf 123159530987616) (lf 1153051260133146692) (lf 792728653582860428)) (node (lf 59928820162629) (lf 1116979577060163614) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 140751649488910) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 13086605347) (lf 6494001601647080685604) (lf 12013707411)) (node (lf 12416491669) (lf 123154966773806) (lf 12416491669) (lf 12416491669)) (node (lf 9003002018649834406084) (lf 1080980470076669992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818463007429755056) (lf 91268592222216) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269899) (lf 107212987531294) (lf 936839987327369254) (lf 1269899)) (node (lf 136902151184537) (lf 7084306412609045069848) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126020867216195738) (lf 105558217064494) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 1711434936395595836) (lf 6051171644292049518604) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 747675607495917582) (lf 2617319431)) (node (lf 31339370061833) (lf 1116999922454822970) (lf 1062950674377441336) (lf 31339370061833)) (node (lf 1026937276495052932) (lf 864785697058848798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 1080969471202000960) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988683) (lf 3490145) (lf 11811651632) (lf 11610988683)) (node (lf 34637770743847) (lf 900803498022076440) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 927836092513239080) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666798638) (lf 950360687585460262) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220741) (lf 105562780467235) (lf 8560090981101837107236) (lf 1220741)) (node (lf 93696104703966975552176150) (lf 116560715972666) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777875) (lf 100067101474870) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 7231862342004387381256) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960965571011592206) (lf 1080956280485314600) (lf 7231916403891613597738) (lf 10551960965571011592206)) (node (lf 1126004372998078618) (lf 1080958478770372632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 136353669906478) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140753999085758) (lf 7231862344203410636812) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 140747018305550) (lf 9740061028098481635332)) (node (lf 128105521225897) (lf 1116998268757737507) (lf 1153051259327840312) (lf 128105521225897)) (node (lf 99135754527527676485877828) (lf 6863008537417445982238) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 9150512912042392404040) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365067) (lf 3342701) (lf 127555697705016) (lf 87420906365067)) (node (lf 97318390276241) (lf 1008893187614048286) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843434569) (lf 954863187835404328) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 1062965522482430002) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 136352529252472) (lf 7674728330355460833316) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 1117002668415320136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 116561118855232) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077753) (lf 765686707470549000) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351843) (lf 123158389948512) (lf 1153051258388316202) (lf 1351843)) (node (lf 34638307647519) (lf 8264961083723387158552) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 9150449851752004452406) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 828739301277106188) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 8707908114877520871436) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 864791194952532022) (lf 7674728336952530599984) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 927825091357147160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 8265006138411358617658) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 91270471270436) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 14227701795) (lf 1071986461069115452) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 8855301933377975222302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 9150666047623862812768) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697043081) (lf 3506553) (lf 129756331606096) (lf 114908697043081)) (node (lf 16308953267) (lf 113261241565262) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898670224) (lf 8265042157312772997160) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856689) (lf 1062977069569114216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828746454143238280) (lf 878294296917508126) (lf 7231916401692590342182) (lf 828746454143238280)) (node (lf 106115288719513) (lf 6862900447727854010392) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007643) (lf 837769590141796398) (lf 1007643) (lf 1007643)) (node (lf 9445854497302006923448) (lf 1153025967338799112) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 129751902421006) (lf 10000343173)) (node (lf 31339370061863) (lf 900827140340645946) (lf 1062947375842558002) (lf 31339370061863)) (node (lf 581699) (lf 6715371534432717832222) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1080980471284629562) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3490127) (lf 114360350015526) (lf 11476885643)) (node (lf 1062944631225090188) (lf 136353670520952) (lf 8781713142954398154832) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1008922875367522334) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 14161477688) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243006692703223812) (lf 83572547674136) (lf 8560036937906308562980) (lf 1243006692703223812)) (node (lf 101167016476820) (lf 864791193677463606) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002017000365523092) (lf 100067101294638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 9127297032) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550660251) (lf 1080953531370700830) (lf 8707718977986822127654) (lf 12550660251)) (node (lf 34638710399027) (lf 8264898033328603856920) (lf 34638710399027) (lf 34638710399027)) (node (lf 761933) (lf 1080969471201902638) (lf 761933) (lf 761933)) (node (lf 1711431637323710524) (lf 90169349013516) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 1153014972625010702) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 105564055633984) (lf 8707718987882426777656) (lf 89464347826477860678582280)) (node (lf 13893181639) (lf 116559776563230) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 1008922877649223744) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988677) (lf 3195235) (lf 127555160834096) (lf 11610988677)) (node (lf 61026049810447) (lf 1008889889079164952) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 1116987276863143976) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 1062965521677123622) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 109964250185800) (lf 8560118002699601379364) (lf 1237015)) (node (lf 105015777091751) (lf 900825488254632000) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 1116992774689718326) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 1153011673687425032) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572064459407374) (lf 13087637550) (lf 1153022671085568042) (lf 86441664369572064459407374)) (node (lf 4362575931) (lf 864774695634190360) (lf 4362575931) (lf 4362575931)) (node (lf 140752589652184) (lf 7084387493895012302902) (lf 140752589652184) (lf 140752589652184)) (node (lf 17249018049) (lf 1153011673955860492) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205152083657170948) (lf 3211577) (lf 8781695092272004923406) (lf 9740205152083657170948)) (node (lf 8560081976655523119240) (lf 109964249628744) (lf 1044939574134423612) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 954863187164315678) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 9150593976835685220424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124972175) (lf 3285391) (lf 17181376568) (lf 113810124972175)) (node (lf 132503030833297) (lf 92368640786472) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 7379535391378320605224) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1044951124375568440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13745439023113) (lf 107213927677976) (lf 8560226089090658467876) (lf 13745439023113)) (node (lf 35737953558553) (lf 131951059927116) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 109962706124872) (lf 16711885013) (lf 16711885013)) (node (lf 113643491687329514818043960) (lf 792708305234821128) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351717) (lf 136350985551939) (lf 828759092486406192) (lf 1351717)) (node (lf 12953575611) (lf 837753098675372056) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 8265042165009354391606) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1153022669072302092) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 1062926485121630220) (lf 90119)) (node (lf 11611218085) (lf 107215269134382) (lf 9002839867066505691184) (lf 11611218085)) (node (lf 12819325111) (lf 864774696439644184) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 1116992771199696950) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3178813) (lf 96766955749396) (lf 110511187370119)) (node (lf 10994520702000933650442) (lf 1008916278633300040) (lf 936856480001851452) (lf 10994520702000933650442)) (node (lf 119311039013061) (lf 7379535385880762466334) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579048063144) (lf 131955623329868) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927820697673220230) (lf 3457393) (lf 15838576700) (lf 927820697673220230)) (node (lf 1080969475564863656) (lf 92368641032232) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912858284177) (lf 9150422822457658785832) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363565) (lf 140751649833016) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573011789929414664) (lf 900809545872900120) (lf 9003056033251550101540) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 1117005966950203470) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711885001) (lf 1117002670294368328) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 8560090965708674318344) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 1153052355886694412) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 927848737836482614) (lf 8707800048277673082928) (lf 127005875298439)) (node (lf 141300197744825) (lf 954876380901392408) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 954873084648161338) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399556) (lf 3408201) (lf 107763145932836) (lf 7379454317793767399556)) (node (lf 95119232770189) (lf 131954482479180) (lf 1153049060707205182) (lf 95119232770189)) (node (lf 5302231115) (lf 8265042151815214858270) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1062965519663857672) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 130857453863016) (lf 7674638247921714299016)) (node (lf 8929061901273685835922) (lf 100065222246446) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 1008898681950797864) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 7231754255613330292744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972878684850651272) (lf 878301993499017246) (lf 828753594928267302) (lf 972878684850651272)) (node (lf 12953526441) (lf 8264852997332330070040) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 1116992771199516718) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 8781695088973470040072) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 738668408241160206) (lf 13221601413)) (node (lf 57727112241161) (lf 1008908577555300387) (lf 8781695112063214223410) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 954855490582806558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 954873085050814528) (lf 15638257831) (lf 15638257831))) (node (node (lf 1207006482449645572) (lf 3359067) (lf 96768432144426) (lf 1207006482449645572)) (node (lf 61026184060971) (lf 711652313672171544) (lf 1153051262549065832) (lf 61026184060971)) (node (lf 100344827939107644646129676) (lf 9150666011339979096094) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 14161674320) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 107212988088350) (lf 8560054952304818077732) (lf 14295408787)) (node (lf 1499191) (lf 1008906381753581622) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 113261241024558) (lf 680007) (lf 680007)) (node (lf 8121131109) (lf 130851011411976) (lf 8121131109) (lf 8121131109))) (node (node (lf 10335977612) (lf 92369915854888) (lf 1153035864956862502) (lf 10335977612)) (node (lf 94905178124558541550600218) (lf 837764098891923480) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1117002666804314158) (lf 778319) (lf 778319)) (node (lf 17249001663) (lf 114358605185036) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 828740400788733966) (lf 13355835527)) (node (lf 128104984289447) (lf 1008911876090232867) (lf 8560226100085774745656) (lf 128104984289447)) (node (lf 1646665) (lf 837756396002197534) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 9150666030031676768320) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603750407) (lf 3211625) (lf 104465550524466) (lf 25840603750407)) (node (lf 62125695688745) (lf 86871082647582) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074416623758) (lf 116559507210280) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1080995317913796814) (lf 950367285326413872) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893331) (lf 14228258883) (lf 936838887815741476) (lf 10268893331)) (node (lf 105015642841255) (lf 1080969473349779520) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 116560716202042) (lf 2023575) (lf 2023575)) (node (lf 2023667) (lf 747672308961034248) (lf 2023667) (lf 2023667))) (node (node (lf 104464276177038) (lf 105564660326464) (lf 140748897353770) (lf 104464276177038)) (node (lf 35738356244511) (lf 1116976278525034520) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 8855274924974350483510) (lf 876647) (lf 876647)) (node (lf 141303956250817) (lf 1153012773467504652) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 7674701295563557027852) (lf 1138821)) (node (lf 15369314469) (lf 113262784528430) (lf 936845484885508144) (lf 15369314469)) (node (lf 1581121) (lf 8855301930079440338968) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1080980471016194102) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 3350935) (lf 17181081620) (lf 110510650499205)) (node (lf 90068884532267569981440010) (lf 1080973869248479299) (lf 1044949469739221052) (lf 90068884532267569981440010)) (node (lf 119310502109321) (lf 8264979101420431556638) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052578913616040) (lf 1008922878588747854) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 79724190736521) (lf 3228021) (lf 127556100358206) (lf 79724190736521)) (node (lf 1466419) (lf 1116985076229275688) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 954868685393625128) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 129756532932668) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560971784) (lf 116561320017944) (lf 1153052357497307172) (lf 10330573028832560971784)) (node (lf 11511308769138242404392) (lf 1080987065535823968) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761931) (lf 1008919577772163150) (lf 761931) (lf 761931)) (node (lf 141303956185305) (lf 8781478916191355863048) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 91268994875406) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1008913531129298998) (lf 8707908134668730171440) (lf 8486322021408760414342)) (node (lf 1153027620231119024) (lf 1008922874964869144) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 1008908577555447866) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3391821) (lf 130852890460196) (lf 2885804043)) (node (lf 130304007577765) (lf 123159530176547) (lf 8781695121958818873412) (lf 130304007577765)) (node (lf 13893197963) (lf 116558836367390) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 950360685840629772) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3506557) (lf 17181802604) (lf 1204243)) (node (lf 12013838485) (lf 9664299054) (lf 12013838485) (lf 12013838485)) (node (lf 134705007206597) (lf 8265069178910537269288) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 6493893499862860808200) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3959676955) (lf 878307491057238046) (lf 8781478932684030279718) (lf 3959676955)) (node (lf 16711622825) (lf 756688303369289752) (lf 16711622825) (lf 16711622825)) (node (lf 2056395) (lf 116560715268142) (lf 2056395) (lf 2056395)) (node (lf 7852630077) (lf 1153052355618258952) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 8707601871202370748430) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 1080966172667043898) (lf 882806686598266936) (lf 31338833158153)) (node (lf 954873085387358340) (lf 94568603566110) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 927847081589702720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 147339658502148) (lf 3408225) (lf 17181261866) (lf 147339658502148)) (node (lf 34637904994319) (lf 819738704729260056) (lf 1153055660998295662) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 864785697729937448) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 116009483075620) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268876933) (lf 107214598701110) (lf 8560081973902582349860) (lf 10268876933)) (node (lf 93694038668630720082395158) (lf 900822189719748666) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 581655) (lf 136350985551918) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 6493992579054663139336) (lf 16712114405) (lf 16712114405))) (node (node (lf 120956615032972) (lf 900827139132686376) (lf 8781713119864653971494) (lf 120956615032972)) (node (lf 138001260109995) (lf 927836091439497240) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 1008919572671741998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140754267586798) (lf 6493992581253686394892) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 1122313) (lf 3227955) (lf 1044913185855340558) (lf 1122313)) (node (lf 101716168319113) (lf 1080969471201902627) (lf 8781695115361749106744) (lf 101716168319113)) (node (lf 57729259970569) (lf 116558836121630) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 954876384122617928) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593105863866925062) (lf 3195245) (lf 12348522552) (lf 9961593105863866925062)) (node (lf 1369155862660497448) (lf 900806796556959774) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53331750412365) (lf 6863008542915004121128) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 140751649767472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 131951059927075) (lf 1098968476816998436) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 116561655496776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 900825490133680192) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 8781397851398063046664) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 14228488355) (lf 8707800044979138199594) (lf 319523)) (node (lf 34638576148527) (lf 819738700165857304) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892581) (lf 954868686333149238) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8707655913298387664908) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 1153029266142167052) (lf 1138823)) (node (lf 1368103) (lf 136352529055790) (lf 7231979457584931782704) (lf 1368103)) (node (lf 35738222010417) (lf 954873082366459928) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852630117) (lf 864793388137316410) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187435657) (lf 3506497) (lf 140747420958740) (lf 110511187435657)) (node (lf 837764100167843978) (lf 1117002666804314179) (lf 1062977062656868412) (lf 837764100167843978)) (node (lf 128107132035209) (lf 7600923336363444011038) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 1080987070099226720) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059465) (lf 3424633) (lf 114362363281476) (lf 114908697059465)) (node (lf 11289920815357025861650) (lf 105564660170816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1080987069898670280) (lf 900812289551695912) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 140751649882174) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094446217) (lf 1080971123154092056) (lf 6789194543922755797030) (lf 101715094446217)) (node (lf 12416639129) (lf 774706007527112728) (lf 12416639129) (lf 12416639129)) (node (lf 679963) (lf 1080987067414872160) (lf 679963) (lf 679963)) (node (lf 9445854497302812360888) (lf 1044909887320457224) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 9529950222) (lf 4630683653)) (node (lf 31338833174565) (lf 864793393975787578) (lf 1153052358302613552) (lf 31338833174565)) (node (lf 140750441873584) (lf 9150666008041444212760) (lf 140750441873584) (lf 140750441873584)) (node (lf 9003074085041038983332) (lf 8265069188806141919290) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3408207) (lf 101166210285606) (lf 13624254603)) (node (lf 1062946280693907620) (lf 131955623747696) (lf 8707908152260916215888) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 954876381304045598) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 9932791828) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 107214597963811) (lf 6789149506826970382372) (lf 12013756563)) (node (lf 16443187365) (lf 131951059927086) (lf 16443187365) (lf 16443187365)) (node (lf 8117540287063797563540) (lf 8855446054063609479208) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 93467615510536) (lf 1990771) (lf 1990771))) (node (node (lf 1532059) (lf 927848736225869854) (lf 1044926379994873894) (lf 1532059)) (node (lf 136901614182553) (lf 7379454317788934766616) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810525) (lf 927847081589604398) (lf 1810525) (lf 1810525)) (node (lf 1711434936395464764) (lf 6493893502061884063756) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 4764803079) (lf 3522857) (lf 8707610878401625505806) (lf 4764803079)) (node (lf 57728186064937) (lf 900825489529700416) (lf 1071957873766400056) (lf 57728186064937)) (node (lf 1630279) (lf 900814494077878302) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1116998268757835840) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940485) (lf 3514795) (lf 104465416306736) (lf 9731940485)) (node (lf 25841409253391) (lf 83572548010008) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 116559776645160) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143398363182) (lf 116009617293350) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408773) (lf 105564056191040) (lf 828752495416639524) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 1008908580776837178) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777863) (lf 116560447766582) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 8560027915313891016712) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 1080971124227833896) (lf 8707664936990316838954) (lf 10551960982613777399830)) (node (lf 1126004372998013082) (lf 1116987275789402136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345441489) (lf 1080987063388209198) (lf 141302345441489) (lf 141302345441489)) (node (lf 137455464202430) (lf 8560027917512914272268) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 9740205152082650513412) (lf 3473719) (lf 1153025967741452302) (lf 9740205152082650513412)) (node (lf 128105521160329) (lf 1116998268757762112) (lf 9003083065844430651448) (lf 128105521160329)) (node (lf 99135754527523827993837576) (lf 7084369466302363254814) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388457) (lf 1008922878186094664) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113809185431691) (lf 3162479) (lf 129754720993336) (lf 113809185431691)) (node (lf 132503030833321) (lf 1080950781652107294) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192783) (lf 8264961092519480180776) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 1071972721737187378) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 878288798956634136) (lf 8560172045895129923620) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 113259361976396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 1008911881190768704) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164312) (lf 7010528434717234380808) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1368227) (lf 131954482970736) (lf 7010564485504485965872) (lf 1368227)) (node (lf 11732417495893935570990) (lf 8855256894083166552088) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1876131) (lf 900819986133090358) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 7231952416195958210572) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3326223) (lf 8781695091172493295628) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 878307492667850806) (lf 8560172052492199690288) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 116558433714200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 8855301948771138011194) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 3227973) (lf 96768029491236) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 14228414540) (lf 140753326932028) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 9150449838557864919070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 950350789967396872) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559501) (lf 3539321) (lf 130855843250256) (lf 114910844559501)) (node (lf 12550824083) (lf 14228488336) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906933904) (lf 8855337967672552390696) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 1099005866588143720) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 972861642219094152) (lf 94568940027934) (lf 8560081975002093977638) (lf 972861642219094152)) (node (lf 136902151184567) (lf 7084261376612771282968) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608356753915930) (lf 864791188308672558) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854496202495295672) (lf 8707745983091911983112) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 130851414065166) (lf 11074084997)) (node (lf 26940786663433) (lf 102265520750650) (lf 8707718984583891894322) (lf 26940786663433)) (node (lf 1614019) (lf 6862945487022662680606) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1117009268303659066) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3293521) (lf 127554489745446) (lf 13624500363)) (node (lf 1062946280693858444) (lf 1080987066810892384) (lf 1153051260938453072) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 1080980469405581342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957302051044) (lf 12348809272) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 151734014066692) (lf 89620399390744) (lf 8707610890496253411364) (lf 151734014066692)) (node (lf 134152768077988) (lf 900819990696493110) (lf 134152768077988) (lf 134152768077988)) (node (lf 729171) (lf 102266124582958) (lf 729171) (lf 729171)) (node (lf 16846315699) (lf 104462731952136) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 1080971123556745246) (lf 1153025969352065062) (lf 12550627475)) (node (lf 34638710399019) (lf 8855193843688383250456) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305045) (lf 1116998268757737518) (lf 15101305045) (lf 15101305045)) (node (lf 17249034487) (lf 91268860657676) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 11208302727) (lf 3260715) (lf 792711603769704462) (lf 11208302727)) (node (lf 97318121824421) (lf 107215269232704) (lf 1153025970560024632) (lf 97318121824421)) (node (lf 13490512007) (lf 1008900885134966814) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 1080980471687282752) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774698310208405636) (lf 3228003) (lf 129754184122416) (lf 774698310208405636)) (node (lf 61026049777679) (lf 1080947483117223960) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 819747494782418984) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 1098994318696153126) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080579607) (lf 13087408204) (lf 8781478931584518651940) (lf 2080579607)) (node (lf 105015777091735) (lf 105562780565568) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 864793394579767354) (lf 2023635) (lf 2023635)) (node (lf 16712130803) (lf 6272640657369000624136) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014031999119) (lf 100067102187574) (lf 936842186350624810) (lf 105014031999119)) (node (lf 173727132655674) (lf 900803493190025240) (lf 173727132655674) (lf 173727132655674)) (node (lf 140752589652176) (lf 7379535399074901999670) (lf 140752589652176) (lf 140752589652176)) (node (lf 17248952545) (lf 6494001588452941152268) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 84122371432583) (lf 3277113) (lf 1153049057485979662) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 927851485340483656) (lf 1062953972912341052) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 8264961087021922041886) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 9150666034429723279432) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955787) (lf 3342703) (lf 12751192124) (lf 113810124955787)) (node (lf 106114751733905) (lf 819747500822282280) (lf 106114751733905) (lf 106114751733905)) (node (lf 62128917192777) (lf 837761894768394280) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 1062950674377629752) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759301641) (lf 107212584632344) (lf 8707800041680603316260) (lf 31337759301641)) (node (lf 66524816023607) (lf 136349106503756) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 927851485944463432) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543862660726840) (lf 7010555456314998652936) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1315073083908046852) (lf 136352529481848) (lf 7010591507102250238000) (lf 1315073083908046852)) (node (lf 106115691372703) (lf 954865385784950808) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 9150485880549023481910) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 855760899175579660) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p35346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f433986e10e1e1c4466893a719923354295874106b208aca0285e119b1501622c856d09e6171c2dd85d1238e48b446682cb126622d426a5401a7fe16942ee8cd90b7617143d48ccd07ba16ac9e087610f320de4a008ccb07c6107444b88d711aa17442b88cd7175a500e0a68538a8034f043b083990f314ffe2be8cd687a70f4c0c453fd82be4eba053c45f0ad10296052800d014d4fee1be841ca7f319cc9d353f786fa10829fac5450ba14fce1f48cc8a7e31d2c3a7860ca7734ee421053ef85d210829f6c1d707e633229f5c5830fb64eda9f4c31907a14f9e3d183dd0f6d4f9618c83d4a7c71b6436e860ca7c3162c0d053df926623329eec83303ad0ffe1ff817503c54f6e2c593a4a61b05cc98641bb837603d40f053d98b82072a9ebc41d27ab23549e9c8d7112d4f462c3867d0f394f3e0b3816b004d1fa62c187e8a79b1d940ba831907320dc29e5c13b03954f2607a80d7004d4f1e0a581caa78b05340e553c3880a05d496f53c18ea2335a9dfc5710ba14ef64998891083905260a48141004d4eee0ba92d4a7730ba466453b78b8217729dac45d09414ece97b87b6a76324a449353af8b920f9c0d781d68fd317043f485dc914f24a445353ad8f521d843ee83fd0fa14eae0b481a0a7531edc2e892f7a5ee249a9d3c7610cd218343d386d90f9d4e960b681a0a747235c41d53a191aa235c48e539f883a4e76419893311214e6e0b6876d06e14e661f5837f21e14e5e18382e921c9080e01c8202a72b15ec2e18536a7270e2c2bb818ca72302d4992484b80ee212c4908808a71f19343258568a71b1ea49c5c76d0fa11e7e0fb864d0f3d4e2630285f900be08b29c3c91d270b235c4175383906220fa9b2c6230d0d08163128686800b07b4188800504094d3e9a78840a6bb191c9b240bd817a16d2446c88d11fa217a421d35d10854e062c38568a6731924353933904614dd638e86230c8e099c343485b8ec21e6a426c69905ba02bc14545e58c8e099c9a845e380b20b5c0f685e5043a178c2f3820126ea4dea2f2c1ed109621344908923107e216c10085e526f54dfe081937d80c615a2445c8fd11154dee05782d7051508861a58220a6f307ec1b3822aa6ef02e414d537590b220fa450c8cb11414dce427883e8ccf07b410242878c7a199a110c2d5077e0a2414385e7000e088214ec2a305394dc622f8026819b02b4066536f83da187c100536d815603129b5c41307bd2226421891111120f7a9b4c6e90d7d23a62bd85688f3f01ac11746a580961a923cbc7970ab21e7a434c869122223a29b3c1c1037e009a9b2c0650461204e4918812a6c724cc489536190ba1fd49914887910e0f7a3f7c7ef00154d7e16782ec90cb212c490886505d91fc63f8800aa6bb2444444535b83be040a9acc6a90b694d5e487891111e121ae21d861d089520c6490886a900f06344038830a6ab21bc488885c88ab10fc22a53538c821a1a9a8c06504594d3e4918866a69b08a411580170bf20a7a47ac41707bd200640088f4909f248442547f58fea213a9a5d34b0d2e218c471c5ed1002238a9a5c69705114d2635f869d0d3e16d29a3c84b124221929a2c17706e94d0e42693419246216a99dc25f03ea4d0410a85ef0be24cea9a0c00d001e08b42fc829a90e31a8414d47f98ff221c299fc0ad07be0a1c42c888690f721ac490887a904b10fc026863508a11ff63fe882490b3248442c486d909a248c436533d816a0a6a99dc22d2673005c14d5337a5fa073a99ac8f3102f232c40b53338af64cc62e18538a65f205444fc911113d4cb60fa804d0c6a0852995c8f12653244442153278c3600d410248df8fea237c2f653258d4e0a6a362c5bf0af2176a360c6c10be21b12991c1f100b20b5c10e4f7f926620ca085c7a91c3d0426084801702152e169918f7f09f613b45c253239efe2dcc2788b6ca6430e241bf838b17614c7e1c1838d17d53da67b492c8a59f13ec32d92b69eff2ddc5be84f516d53dde02a863d04393dce66e865f1b0d3da696686eb259d0b0e1618f5f1ee60b247bb42c39efe3da41618f609eff0b541608f7ea63b02fc2da531b8e7a18943aa5319874e10da98bc0bb0b694c560da81cea62702e4350829ea623108448b89191129201617e80db02511a3e3478c43195619746544803923624744018805115620bc23c854f03154c3e2c085110bb54c3607c848c8d1f1a3c626865b18951a3e32f8661198d1a3634785ef0d194c2e394830ca613090411a8f56891b06c40f0447d891a11f42b453078d4e1b9a982c6a905354c0e1ec93018f5a1eac30652e3a5c607a4251c1bb004d1276251855709391a9621f85330c621152351c6a50d4616d297fc58903454bf60d981b5004d4bee2c481a4a5f306ec06052f79252233a97ac4af09d14bce0fa81f704fd22f640288bca5e30eb40a981a2a5df140c976c45d09cd4bae3d487d2a5d33d847bd82451f094b9e353829e87a720cc4998828834f0a5c14d81b70d521aac2da419d834e156c0ce43d187a616cc1e852e585fe0854007829aa5c705bc0dc81e8a5c3189434252df837a078a96ec577070a1dea96dc3eb25a54b6637886ed252d4b5e2b385590136052c1d681a2a5ab06c40f152d382ca075a968c5710b9902ce05980b70b693f560f682029e4f3f54018802d1e4d3f567ea80291ea9) (ReplayFast.packedGroup 6 0x1d743bf538b88164e2aa3bc0c3098951d62c285dc99b7172466d54738b5215a2a38c5510efd51be32e86611b0911e622c8478a8db11746b9546b8e0a245ca34c9191209519e1bd82eb084151960fa833ea8c71d843cc546189fa35c23fdc00b11961fea66cc40719b150c62e4943083830704992c1f92649517e0af8188a8bb030c093545b84b63d72969c5c907ea4b4aa2cc45d2839515e2b2819ea8a71a3489454519f4e3d6c11d8f6e916b24cc45a4f9d80e63e72438c2eb1645063e0fc8870830b063c2a28184858701cc161544d8f2a50549fc544b8b0e360aa24c87311215116a168894a853226421153e585ca0fa420c49079212241a9dcc55b0ace1e6266cc31919b14e7e3b087d0a73b05a40f081a5034203d49ce52e9a33e096c974539d82864ea29cdc21906ad4cf628292ec99bb17249cf4cd9872e4e6a493c77b06df0dbc4934ccd87ce057c20e939d275d33269d8889282b7056ca144c3982ea2eb60de81e895f70d141ad8342938b1ea40db93e49387149c2e193b886b30d6457d8cc9267a20ce3f1839308610dbe494891486db0db42b3836e86b3332457d835919ba33644e18ccd0b7615bc2e285d107fe30e40d788cd126620cc4e28baca7db1f842185035829a40d299ecafb080233224e1cafb1992270c1fc81b706320f4466883d5039a1eb499e4bad975a057c9f6503582da335e2bf81a099a316942d383d4999f0f7420e4afb999e2bec2bc8cd695f740d466785db19a22bea9c6c40727194f1e2c29438999f333c66c4cd3836e072a667c35919ba333c2b785c528a630e44e28bad02be4f1c66693af106624cc4668cd2a78f514c61c89c5175a057c667835919ba0e2c2b785c5206a06dc0e5813b031220ac48c88d119a717442dc8cd2938b33244e189c5072e052c9e3819d036a06cc9d48afaa87305b41cb9438a78f40d49e34cdb83ae4e742104cd186b23374987851519a21a3466d8cd30d82196c35a9124a7e71fac9f953a9811601fc01353338b8a15bc2dd93a89997149c9994cc99992332c66c85c12896072c2d687e3289a442ca2491329997514c61c85c906b233742b785bb0ba223344998833206a51442e48ccb035206dca2254558b82507c3f1855b0bb9514e0d8903528a3512c0e5544f8b120682441c929110551362e087432896335c2bc853890e724cc439544b82b2335a9e2c5c3278951264e181b7036a06cc6668297219e0f04876873d064d508619c81caa6c74d8c43948c1926623042a954078ece1dac30653bd87d64ef4a035403861e0d4a9e9d3d508414cc62939330a77305342bf8538a733143c66ac5810bb13326665835919ba333c1bf93b9077243f466485c10fbe0d6466e8cdb15f64c3c668868d0cb643d2664cccb06b23374667837f27720ee487e8cd518724e645d6857707d605942e48cd9284a10842dd87c90ba243e44668933199220cc16981daa77b20cc1ee93bca7730d649e98cd90b0a17046658ccf19aa30e42ed942119b6500c66e837f0eba4ee43bd857319a2144457d53b987d60d6466e837f122e246444a93b8a843145457d53d39996333c66a8c3907d605942e4835919ba0dfc2b79425083a0f74666814b036e072c81ac5c319ad3afe0db93c699ab332c1ac8cdd199e0dfc66a8ccb06b23374667837f28420ee475f8bad0aee33642dd90350ba2333446a83e327a5226644d8898a84350842bf8cd6a88f23549e9c3dd27a5500e3a194029177242445d4cd595f617041ac8cdd19961d749878cd119aa1b1466b4cd586b233742b984eb0a2a142c66d8cd519a6196c2e38459094e1dfc4898933116a133c3668cc8a88b33341f892d2a8670ea40ce53f38a2a177a81acccb199e510c9f98ccb06b23374667837f138605a40b983b921e243f40ef8cc9045250cc81a90b705be0b2c87c871521a54a5e32d86b5252d510e20492dea883196c3bf543f87f210b21ffc1b107fd17362b684ff0b9950f63238688a807335c2939402a87702cc013543982960682a1bc567286b0fec96f53f59122225c49988d7106623549fa81d6a86733246678cdb060e0ba48695431a77e057c46c81d7107b226c41e4875923221d2a17c8d1285b2464415542b8b82502aa14c147004d4e7e9cf81d6a7a74f4c20e54279252249c3dc54259122225c49988d7106623540eb85930ba1508e2c193b6921f244448754219386271457d81b102d2078498680f50292067c08781c686b30d64669541d8dc21382a0dc40303c616cc3e853c182c20fc4a0d435986b2333c9d68ccd0fba1d849e087e919b216e466494210f321e5c2ad856b0b1650745d693dd283e30e29eec5c5035e173c466893302be0fcc9ee542186b20eac667541f88064b52a0ec4fd09f2336c33e8cd0a7bf4f7c419541b8ae217140d783d303ad506626e86e6a82f1e9c3d2860ca82b14ac3d28740a827188c344483b90764f4c20f541185ba484aa07c7a908121f5aa06c0fd09c5502e293853886b30d643ec93c119b6103ca058cc9060e0ba487187af0d82437aa05ccdb081e332418382e921a9502687090c705b242d2a03c165275d50162dd85c511222334492841f0ba61bec3dc5401a1e2105c86b53ff80de06329cbc5270a690d661ac9396a74f235c46a539799b6103c9cb8cc886b31d849e093ff0f2a50043e786410d8e1f443cc89c3138a)) (q (ReplayFast.packedGroup 6 0x534630a8fd4a98b53145e454cf8c9208c2a66c0e109a1532e23b83af21e54c9e993853ca9931fec462545d88d223029a2c22326895096a128776a7f30c0c467888f119a22d42bd868122b6128424e8d731ae2115c22284a709a21304070945ca7bb22bc9ee93f9088a1d0c29e54c78fde2082a62c9111a8151669d085d4a84b153423a53f98cb61e029facf7f119a17529eed48d115e196c23a854d0efd4dee2bb85d4a69b129c267534b865e098c1b9533f86320db299cc7f310294c9e41283448fe301dc3f8880aa63f00f40208536a61305dc978c0610ad14b9635a911c9eef1d0c09d853a926716fc2ec492982e2009a417c7d9105d07c60f8934a924f16ec49349238b8a5092490c5c527e908860f88220900715d4401491983e24cfa48bc2f925c9069e0fc81a6922315c49ee49098fb24fe247fc50528b1080e310820291fb07e49a6429d83f20a7247bc1ef26f523be0fc933891db0e2498f48e1847e4c2246ec2471eed235e0f69326913715fc97841d98b9207622eac5c50ba90c560f98314862707cc189431783e60c5a188c1f3062108760f7821c851707c4145428d83e20a32144c1f105110a3e0f8828e888f10ec223444988761122225c43b089508060f6820089a3171c26845d38b8a174a0eec5c903b907562e481d483b717240ed44d78b8e135a26ac5c709a9133e2e384ce89a7171c26941ff83da07fa442c89b1109215e44d88568fff235c3ff47f392221fca406c9111019230e49188c28fe3248c3f848419246210246dc92311dd215648488548aa724642a948af9232245a452c9291149223e49488ae8b3f24cc2cf48819266220222dc88f08b5232e44788fe9193223c47648a3911e228a45fc8cb117d2076465881c901f232c407487f91fa21fa411c8fd104517b649085ec8fdf24843f748c7924223da40cc921103117b646d85ec918b23842f648c391ba17b22cfc8c70b3d2296464859e8aa7230c2a947ff918a154a22dc8a508b5002e3ff800a8fef1fdc00547f38fe6002a10fc1ef043d17362e285cca98705940ebc5c903ad173e2e285cea90b06c40b481e2a5bb1d7496e52db8b924b6aa40c58b29014f6e2c49484874b0e949ed53958a4e4e52435c03710d54d760fb935c909b07c4426537783f24dda9a8c1f726a14e460fc9390a62707e498954c18c924c1a982c1f926094b9e0fc92e688a710fc22947418a561d0209cc52d027108560fa8214845f07dc117423183ee08c214bc1f9052d08b60fb822c845707dc115422983ee08a229ec5270a7914de29385368a77149c29d44b1888612c2227c43f089d114621f8450853f07e414f429983f20a6214dc1f905350c9e0fd83269873101461c54158ece50522f2c1f70bc94cee150933aa97f035c06885d1804e05240b3819e88ef174423b8b17297b170428a87df0bbd11de23b85c10bba15e46ba4477962e0d642e0930f1ade4fac3468d7b1af2197423b85d7223613ec6b84477a61e35bc1ac8d790cba2f2423b8d74a9771f6c2ee54b98b0e19f43cd54b782760722902c2e70d9a48122e8d4b30ba152d63d387a50dba4fe49f88796a96735d429cc57d0a7152c636086b524e952be0d783e1292114e62e1852702b214e2a56c6c10d6a43daa54c02725a305bc246515b88ba141c2504f078d82235635a912e8a731d4429c482d8ae217140c6942f25a1201e40388d8905719f43ca45d19aee2f241ac8d7b1e0e16ec41685bb071a15c42e2915b2952174441588d51af2235c32e891d0f0152a66ba8527295120ae8ad85bb071a15c42e289e713d2174446a88d11aea235c48c85270b86056448e882b0a6e52a429c87810ef6113419686510aa206340378b170a2612842b2845f25fa4cdc09c949aa94b16e46b8546d88164eea783c359179235ec6bb8f0722b635bc2dd8534a2b715ec6ba4f07979235ec6bb94a51e0e1fb42dd8d750a4e170ca54852706b20e342b885c50ba2235446888d712322474415877b0f0215443288189031a04ec03782530a6e2c5c6b8932d0a26456c25084ef28d93c1e7838d7aa95718943aa85fb0d0d3c1e1ac838d1e0e16ec2b885c50ba2235446888d7123224744158d750b8652a43bd87810aa206240c6813b04a614dc9969160a953170c3a181590a71529e0b08356a94b0d645e48d7b1ade19846ba85c308ed528e2e180d702ae0722a50c5c3039607340ab81472935527e3308476a93b1a34938549b81a2009aa34c45d0ad14efe3a1879a890b12142b448a98e0651a4454491b925e22ce46b88b2914f229c45748ab8c521a22417c7990f3a1d2c9fc482d9ade14d62e293bf11aa234446b8919123a20aca3844778a4e01cc2bb838d123615442a6818d105a20bc48488d71156247423b8781088a1d0c29a40f981ea03e401354718aee0e34039866128e152660b49442a92f17142e849278ade249aa4ac3830eba1dea48dc5270aee0e3433093870efe153c48d891d1212235c455882f08ee0614222813b0a6d4e1e2bb838d00e619840c693870efd249e49387b6a9270e5c81a54918b92057c0eb548f8276502aa46c9191151522ea178184a91315d40c654879056246444a841ca8e351c40c6548582d2025c0cf53e586f64f92437c91110dd520e9d0877ea9031d941d2879ca8ff1b346a0547d8eda1032a06c45d0a0e5032a3dc38328f3) (q (ReplayFast.packedGroup 6 0x156c2b2849eab7f118c07d84e2ab270264ac9549b81ae526aaded539088d56ee289812c82df05bca1a55b98ef60dbc3de55b782de4b52adac1b1039523ae40788eaab671ea4a1b87d0ab6313bcad7c4a709a553660b994d8ab5b142c2ef55ab8ae6305aad4c2f30d81506e2ac855b283553a62d385a5080653a4ad3c4030fa156962c085110bc1568e32d9128ab4322bc3bf559f8d6a1e8c3dc48858b02143c2f047bb910a1eeaacec7e322655576aae81dcab37036c15f43d3835e0fc40b283d3298556663d387d6ab2f4ca440a5595856a4c4c15f55938d02144c24e5591826605e2ac7c0990939124e2b78492ab1b057c1e99490ab17012c22a558982ca05845d544938aee30ba240c493090215a2322c6450c8615a2ac3cc330ae23a62ac2c88f0989210e4218200ab0705840c455818ef655fe9d085ceaafb15dc457942d0efe15440c4530587aa4c141e842ab8a12177a0c7c2ab031d55ee149860caaf3238c42455778b021772abad34110cd55ce0db9540aa935524a4b5571889a055c9ca5559aab21262ab7c3f906323342ab6c4a701d6535233ec5870cfa1262a5ac7610fa252d43ea556b8c8e08c2ab4d3b11069559e007809eaacb0fcc6a455638966167aab0c0b9004d557e0448026a9931874a6445ed8bda22720e0c3190f52550c3b683d103821f5aaaed4cd09a9556e05a829aaab3010422a5557888616d2aaac6330ea919ee33d8796aaa73dfca7a55518c82505aaa7c39f0fa21f54aa3879d0f4e1e9432086250c195536a0b87ce88b73dfc969400b88b6002aaa5c69b0c1955269d092dcaa8f1f74a31554587ea352299dc36d067e4cec1e85543863255063d483d4aa7f4cbc223553d871a19743c0553b91a250b4466887302c206240c6813b00de0d04140830f042e0d52a9cc8a3109154de33f8796aa6b1b94371860caa6718b422855318d9a1c02a80c92b0f6553de49287b2a9971e8c2cf4885878a2214498483d907a247a6bad3a7292d279e1d6819c82fb279c6ba817d13d315fc0a689e9162f05342bf94ca93d3170ca7b853693cf35d40be814d13ce549c58b49e79aea05f42bf814d0b8614dc22695011aea05f42e1857f029a502c4f389e9033e05ac97e9420aa5f1ea43eb552d88ba1382a95c08502d6067aa12c8af291a5092a70c6b529c212faa94c92f274e174aa93c09703395496253859eaa471d7c3a055218ab2159c0cf551f8c6e5476023844eaa37159c0d0551988b24d32a8bc0fb004d54560328230aa271984a3d5511a5fa072aa87c58b076220baa86c7d90ec21e72417c761105d542e04a819caa1305a40dd930d0291541e3b087ce864b0c943a055058aae15940d155038cf6183231ac63508a9540604b8b16a9ff446c85e823b21514c6e19e931b068953f645d88d2a9f7153c26854f989de4d32a7bc04703a153d61f894f3835e530a2e8c16b0ba153c62228743272d53be22284c0a9db011c22854eb8b820732a74c56703c5539e1f087d4a9cb143c2e085810bb5538e26294e18b321eca3b7c2250ede193aa6fc76d08161f5aa6ec6830cf61142a6dc40929af1ea43e854d58fa21f3c1f086c703b6134ca66c8bb1071029e03180a6a96f15443bd54a98ed20c743a0548f8166037a499c579126551fe34986110cca1ae446d88e6a8f300f404f54618f5216d29dfc5fb0ea905c60b894d4a6f702e4992417d82fa2c5a8adc743291d137e35184df096142361c294789d6f11742714d79846209ea6bbc161070a06326b9c45909a135c69df87b288ef0104227417d82fa52f423b4d6f8b061f942f0417d88ee05f46b88d7909f635bc6afc5c1261d24a60bb892888ef05f427584771aee357c1818d7109f213bc6b78d7301321a048ad849d0af604b4095804701f611542f7863504fa0a0c1ca82309af706a4a5b4d5f9aee05f4a308d7891ab02642c3868322b51dcea66848c82fb05f43b988d50a2a35e42888d6f1af6196c2858d7308b235c425386b528fe354e26786ff117b22f44854c5582b21d525e4c0d703a1229e23a88a7097d23560be87730a2a35c436087db11aa35e243ec5c1266d1dce5e48d7710fa4dec46688b50ee605742a7816102be354c62a840b0eda079c0f180e101fa16cc6b994d70fad1dce5e4887d1aee15c40be937b11a250b46af8189030e23343b88d770b8a35d40ac8eb7211e1fb43918513211a35bc3b9945c9abf04ec0be89e713d235d42e18d5f18aa4c340d894a30392044c06894a8a9b305bc01354d78d8e1352a69c5710ba952ce2ad848c90fb52cc6bd42d1902621f20bec2d11aea2f240be847713ce27a409d81811e820204046809929a60e146a985c325fa532c0e4855b01a2009ca6ac31b0271534e23b8bc902fa060409d8f41013202346ba8d7b0afa532e2e194c58a6e502ca52c63108a14fe620581e2a117200c3bf4ec581c2116426a426f8b82176a0bec17d0d8a35d20bec2d102fa532c6bd8477046643cc7a0827704de09cc04c911b2152436c6b78659006a196c178cfd5269e0bc26a0c4a709a105f60be82d19aea0564845417d9aea01bca658bc91aee15c423b817d21e6357c62a8ec51af635dc2e285bb0b9e448c46687ed116a0c0c9fc90db025635bc07080fd1ae6350422c88c109aa1d7416882cd1aa644341ae90bc9abf04ec6ba8d770b86334c6af94a52989) (ReplayFast.packedGroup 6 0x15c455a56cf887e469400a86070bfa17d40a581c7033a549ca8596490236085421b83452d9e5c0c3aa47e78fce10daacdc2f92b355c3e2fe85f50d165b9434349f78b7a1ecc2cc84c50186071a4f5c9eb0d6a27dab86c1b707fa5502b85c3a908590e960a583a4ae134ec43d951a58b864692b83c5790b7e4e5ab82c43f088217f42fa85810a225bce24c849b01321a1aa28d6f328a2091c1299140ae070ed43b087dd06a15c069339225047a470ab7fc43f23495bf61da858b2a8d5bee0a581c6adf34adc91286ef25715bde1368214adeb266432d8988ade73e9c8e582392309588e2dc962293b3276456056e58a265bb2470cf4f2dca238489e824b1ed55bc621f84410b12127ab77c2f9086d5b86b1682b695371db4b704a81953613bc27c8a8095372a6c2798a7ca34b15fc8d256ed887e110404b858909355bae28696e988861104a0e56e78a260272b72cf4f1f0a453c11c919e8cfb10fc220867cadc7162c29484410eca5b860b68568adbf05d41ba56dd840e0bcc14156dba75a5b662008326853b02d414e56d78716579ab6ac207067d5b4e07b84af09c5540e3ec95068f7b58fc35f869d0f9d1ed62df85368ce319c4a8145918f6a16443de54758b8251d258ecb1d01d62c42b68d625067d5b3e31287870d155b3602396cb8c5a1152b64c00d001e0432b63c32f07a95b160fd81f907b1063e05a818ead871d0430648dd83de2372b60c05f01395afe4918420ad7b17c410a56bbad463f52b5cc6292d6f011410a56b590620c5ab59c64704555ac639c8316ad5f00c4b4e56ad8c8e0d7411556ab835e5242b54c62904e200fc10a56a7918e239203ac847101e01d2b52c0772d47203c42356a18e324d92b4fc03101565a76b3d8666ad3700cc9b6538386224e0c33356998c9208aab4bc0db03995a5619483d4ad27019411456918d261ae2b47c03d01415a3619e82a7039d5a2e02f822cad13017c114568780be5a16323822cad07014c03b56818f0e1d52b3fc4670a2d59f69b9966eacf7211c40b80c4acd70154b35567984ca017cb3bc64904590b6e16d80af0515087e02a821eaceb1a6414555cd8c2a1bcc31c95cd040159ce37996718c721992b37c05905be59aab36c05f004d59ae31f821cacd31ba4b1f566781724b9ab32d3df03b555d605782c52aea0bb2b31c14b2c9159863249350acbf00c40ff565d8172019408643518b161e721a7c3510aa20d3ab2dc5870b16028a0c8c1912b214cbe19f85330679031e0198447265e031ab2cc02d1fa9595e31782a90d85595635082a526ed594e30d964f2ca34cac35c564d815a5932a0cc69b0c921c24a0c564f80623f52b26c699058e0bbcabad57505154d1e02c863d05960bbc9a3821cac9702b4160828aac93036c0e3564788b213cc268564595422a7c01356418ace1f3c3e8864906d608c2741d6411cda13cc741564389fa13dc27f8e68ac8313bc27c8e72ac7f1a6c35f563d80ba0644b14563b8dbe118427056398c4618ac3ca56378ada13cc2e756358ada1752b19c0652be558c62a0854f0b9e4f7c0eb477d8eba19843be562f8ae6196ca12408b8afe022c0a8819ea94705342e1857f0a6e502c31894a30392034422880970ba2067ab16c299053e02d415f562b8082189c2488450a257197432d8d1ca1c344ac87086f9224d58361938342a8df0ea421851a5829a14da7c3cf8722ba44f41218f569f0f3e1c11b824f1ed53e1e7c5823923553dce18284329ec3119c3424f4f9e9e093412082591e993d3e7a7825304763d827a7d60d1e9d1cd637085190e693d0e7a190bf047242aa6cdc35928de3dcc6cd4f639f0e094c11d8f629f0f469411c8f86ac5300f40515627868a589609a8326ac4715bc27e9580ac431dac115561f847609048a5561d878235aa4eccac30cb62a224e7c651003a005421f89d713b2027424f865b139d586e00d801d280d58661d382f3085d585eb0b9619152213f453e561989fe13e4553561795822a2427a8aacac2b0e0ca4156139432286c9f15611aafe1dfab07c6a7053158361239134a90715bc32e9483292d54563249514ac1716fc2bc85dcac132b7c27e8ad6ac0f134cb02c58f0b9d580e3e987d50ed6505ab00c5b90b9d57fe20180f8abfb16e427e85ce81ff040407f8026abf707dc0fa827cabf301240268536abef17f430186e6abeb17c437355f384621dac32487d6abe3170c9cb55ef805652440ed8597035a06ac0298553027e10f4a63515b915e50b48ad54598ade13fca2c9440abdb07bc0f98354ab0b561446747fd8caa1ff2af5c5c319a557a6411813eabcf15dc0c455e5836e07328adc57725ba456c0c455e38b4a169c1eb55e1a71e08c2aefc4af004d57763f084030865576e02180470a6d2f262e18157179156de0d881cc81f356dc07c54a1a5fa528207cc0f9094756dc0f381e502e6128aaecd4070fa9575e2e192d52b6e06c42ad817303ca072429b80b1008e009a0e8c08d0102009a0e3c1c70b4e0742aeac7a30f6d574e0588106a79306c498695b703ca4f240e347338a0a1b8439945ed898a132425485ed089157462b894968ffb13e42dd85710b8a20b40c4802b08d211bc46085950a4a12fc35988c50ffa04faae7c7e10fa1573633295cb91922122ae4c3fb0865571e07a92e6ab8b434486a83c1218d570e0de81e4ab83)))) (q (q (ReplayFast.packedGroup 6 0x53458b8445263e50940d186610742344a70fc16d0eda5d6c72f410b8ffa29bc3be87710fda398c64e8e1f02151df696b857f1cbd042e2b785b91c9613e42e788d1115e23347bf875d0efa1dec3bb8d131cbe0de432891a5162e2094048827f11365904a7a810a9c3f29bc3fe85891c3e4b5e3a197471cbd387e53787710ffa1fb473185b9193a397c29385c3029616243ae8e630ade525c46688d11efe22bca7a94950ef61ddc70f8d1306f219440db87a925ae026ca829527094216d43e784d90a3929be3fe8a6f181d2afe2dc84f92f1d29be3fe8c9d1cc61dc43f6978d11a223347bf8a6f1be6271470f96ab07e636f2537d42d115e057c2b785c514de1d741c28d7725ba53d4a2f95ef1cbe1d0c70f813b07c24cc44dec55929ad1ff63fe8abf13795eb604b9433829650ca4dec9bf137a052c1d481c7033a00ec6618cbe9d2f1db4200816d073a071c0ce81a10b123a5ab69c62d2b154d1622e96d2957f052c1d481c7033a546c55f816d287216242008e97807610b41ba811b04ca017c0504abf8296071c1d4819d00764d145608abf1d2e330e0a58cc2a68b15bcbd0814b038e0ea40ce803b0b7a525c4668f7f268a53d45ac952713d238f29a2c14b146228cc7078cc38afe27a49e2974d25f91ff63fe8cc3190210041c98af7085a0be46304cc399862ea42de8161070a15dc3b8949711a232fc45785c302b24b74846915b0e8615ec52783a70d1d1ff63fe8d6a87370e6c9a257a987e64442bd3c62b2ef358fcacc86be9ad735ac0ac8e969ad72e3cb248d9699d71ea498e83d692df111429e47fd8ffa15bc2de9497119a3dfc4b78159186205644e28e3d2d560fcc6e9496f92de2b7cb248bd492df16f42b79497119a3dfc4b79649038e03441c98401138a10b414b82ff1ad65aacbbc83f3071a33aa4b7c5bd0ade525c4668f7f12de5aac1f98b36a5c308949704a4faf4e502a4b7c9c516b11ff62de856f292e2344a16896f0ffa04ec0ac97a88ffb16f42b7949711a250b445788cf111e23347bf97ab0eba0594a7a97ad0b865d0c6018a4f149a4b74846838522b61d143a3857b0ffa38a2bd6d6491b255eaeb248d5a92df16f42b7949711a250b44668f7f0b922b7c5a4896f02be35dc3ae838528be57bc1fa8b36af5330c4707838528bd5e9e2bd9326af4b54d4a9757a380be08c2bd0c3fd036e1ea41eb814b0752071ca8d842d016a54bc1519324af3f170cbcec8250a795e6e0da81b3029601fc9d4975f2f3307d419e579789f22dcabcac74313855e4e0d78de6af23117cbb3578f88de1322bc6c5b92ba15e2ea2f9789a85e5742bc3d31f033d544691e9510ad2f06dcb4b551daa3a47a422757858cb619745824ccd87ba3332bc1c41b19921642bc0c6cd2efe22f4380577f8d9a56babbeccc9083d4ed62c0850327695deea6684d0a8d751ac3bf5449a8920d4ab99c20702c21d7445788752e664b741a9813b0e860c3c1a1571d8b8215e4b8e5779a1e243bc1df90c886df0dbc3d9577783f221f405a8026ae9319b433b9416a4ab13ec5ae51dba4aa476c1e09238a4ff052cba4523f8b8e354c37f85470b3e240291ec0dd23d305540e351e3836a03540e651d7a3ae47a491f83c124fd475e91e91e3077a475a91ec3c3077e48f2bbac4410a5215a206cc5b90b99034e06980d9004d17462ad85d0aee70c7c09c57718aaa15840cf576f8be217e4345413982ce04e2a8dc5592a355db62d285b303915dae0fd81f706e55da62d981cca8af155ca2b570f812e5c3cb7857678942126cbb2c62708a95d8e02d803b01415d860da81b302960eb40ce803b2ea95d6ebad854aaebf06cc0fd83270c0e4bf2baec589234a0534245819eaeb716248d2814d08fe067a03ec4fd09e22e0a03dc07b000201f23bcc7790a861e02a65c1af2995022e8d2974701165292bacc16d012a0e840d2559f87ce0f74acf5757875a542abaac0df040e5d4e1a2833d0e7a0c9aacfd59f1262226420d975185d60d624d3c9a5134e009aba7c3e707d62ceaba6c16b010e067aba5c451008e071aba4c09b13cd5d1e0a69330ae8b052c1d681a0ae87170cba0c1b72e7f05640e54eb78a0e3adab9ec5810a06176ab9dc7432e7317042bc815928155cde28585db0aae156c27185b103c15cd60b98133004d5cce0b0875d0aee22bca168875211a062c1ab865100de085c103827cadbb197432d8bb6ab9b0934ae6477d87061df29a3c241268d58563ae9614ab3f16f4acf553d8aee54f2a20c56d2881245e0fc8916ac870e9cb6e4e83ac863a0ab10c76d2c41595e3509656ab671024ad955878926561aaa1c4072a8542362bb908c9aef15dc6bb55ad8b8256b2b20c0692c81064602e8190ab5715dcad549c5880e27129fcc17527f1080e0f682028f6b15e43da573186425052aefc4e709ca118caef572f8b9a13fc469972d920e1c12b95c3012e531f8421748e98ed61d9ca0b93e30fa5152e29388e889bf3dfc2e487a3275e06bc2a5859e817716d405d84deae4f0d1419e873d0ea95c960de81e0ae4705a40d281bb27515c8621f971f8b865c760ac8536ac8f129cb23571b8a5211042c587610ad15c6617c9714ae2f0f74acf4a1fae2e281c1f78a1eae2f0f941f18a02a8035004208841321a55c5606d82baae2704a409180990a2d5bce21f84410bfa17d42bd96f2ae23) (ReplayFast.packedGroup 6 0x2fca5c1d64102150dbe1b7877a81ef03dca8b48b781b604b226bc4d70ade04ecbc688d1285a517c1c68379284a056467a83011c3d1e8614883d689af15bc09d978d11a250b4a2f838d06f223347bf84d702b2378c67a94af2e55135ebc6856f02762344a16945f06f24fb221ec5c9021610f45fa87e1284a10043b68c010faa1f440d78be50d8e1b843d085bd07e630a478a84a701d6229441a88b703ba153c26b443d8016042c21e87e1284a0ff47b98b46887b056421e8e0c84231c7c0944057a746062c0ee8d9100de038406d81228017002c02b8af52c92317a02bc0570016042c5c18210aa7714342724b838fc20ff43988f730dc2042459a83f520ee03ac5c155058b86500e665979ca13318ac3aa463b870a1d74457887525ba0d4c3a1830f0681084631d82111ad259245ab421187e20e142bb81650eba4264a7a8837115e50b443a908d25ba06341a983570ca21d0c037830f048e590c1a18d330422084c2e18ccb08a214f284cc7e116420fc41c281650eba0c1421b83a71a960d6410c835710e6244c6c8908d25ba19843a18ccb1b05316e2e18ccb0a7a0c3c41283429303170c2da40578016015c5fa898102152806182842c93030e4c84c830515b918ee5e9964915b910f61c98981071a0e4c21e40578016042c02b83052c924c9c6ac40578016042c31d8057168e0e4c4c0c4010fc21db484c925f0faa496417d960f23ba0efc6b4463b871a0de4005810b168e10f620090992e560bec1ac4057aa0a2d1a005c9810216002c02b843d140210f456345538be60c9a21ec56f0b721f8421e83052c9210dc1d38c5709f2173c46888af211a19841ac443d8ade10f4b0084f915dd10f646888af25ba1d0c8468651070a1d742b7953b15de19845714057887a05943f08057060a5924219843707c20de42b785532c0213e45e545538eba23344688873115e0d4c3bd830f0e860d0cbcf8bd088d3170c29e4057887a15bc2dc805708d218ec2e7446989f22b5202bc7e11c96015c2ac874326622b6a21ec56f0eba5e3446888af25ba1d0c1c2908d0ca254ec0b2942d031a23347bf94f50b8a1f8421e83051d964394219855304b20ff42348cfc887b1f84bc688d1115e4b743a1838502ca15bca16818d28be1d7446688732bda3dfca7a85c52bde584c1fa93310ab2392c594400b9302042c005843d158e2806b248b968e630ff4975443d8e6210f2399c87528051cc62899649060a1cc43a18ccb18b91cc62b792dd123a4e9cb0084ef18b61f8437088ff0e621cca21ec56f0b7255243a18ccb15e5002e005843c81f72eec10c8be28017002cb2483050fc210dc1bc80fb0e86332c5e840fb8eba15bc3bd891d274e58042778bd10b8615ecb9081cb0b6203ea21ec43d001615bc2dc863b292d23062d185b1039518ee4668f7f29ea2b4221ec00b00ae1d0c6658ada80af15bc3f083fd25d61b8402b960109de2b6202bc75d11a222bc3bd949506f25cac564400b82ca119c3ae856f0b721714bc68385119a233c4688873111e22bca1695ed211a4b746bb945f0ca21d0c037802b1996584c1828513025a280424e80c30b2e166c0d581ad088a130446084ef087a18ec02b800aaa770c04a9d56138ade0e14468942d28be35dc3ae8165119a21ccaf68f7f0b8a57bc1fa8b32aa770e9ca9d54e787e65aaaa12c7e127194ffe17d842e9303260408593ff2c92590462853ff82162604996cae9264e0bec5725327872642662009728979f0cf41b3827a9303042ca1285c313020c14b2481cb03522f3cbc688cd1efe52441f087e108652f3eb208bc481f72f244bd8bcf294203ec75b4a0182be5e3446688d11efe50b4a4881d507c20384216812b06f24ffa4c0c10b284a260450090990802170c1c993270e9a1d4c4a1893f0fc21db49f187d4a1331004bc688cd1efe0e4ca82909909f22d3cb5583f316594266b948301014a1f843b687d50e2e49ac84c81811f454c9635d860c940328042dc968d264a2b3a39ac7350e594c9659d8911164d28062e18527036e1f841fe87a925d633ac2da86d90dc212c24c0d4250af6332c9ca97210ea61d34500898082e306cc0b84a01872610049964981a84a4e54665874d0ea615ecb9085c30a4e16e42b7949711a222bc4668f7f0e864c943f097b106f21dec3ab855114022fa44c081af27c6539c0eb4a018fc25ebc3ea961327c65aac1f98a00af634cb4bd78acea65b1f84b95842f05f64cb419e81fb27c623a43ea57af87c25aac59d5325836e0ff4ab9832d0fc20ff43d48e1f19d64bac1eb82fb26495e3e1c9943eaeb71f8421b568d89f22cfaa12d4252c830e4c9f6c40127d91fdeaf487f6aa0b0e4c1fc964107260fe4a825641836e0c64668968d07a154160db831919a20f4419e81cf016a011406f5425968a0c14b248bf318fa5e344668f7f28491cc633a8731095a1b0aa12c7e108660f841fe96ab1aa14f6e1d3842ca5af01bc4164e4b87fa535a70fc7e107fa10ba537c169283d1ff6a8493da8217042c3fe8a6f02b2397a537c1b11c3e397a3feca6f0362072c2e187fc9c3f170c0e54ab782b2170cada4a6f82b2055455b8abb2bfe2e2a3fecab715761ff45c5477d83621df496a47fd88064f223bec1e501625cd2085ca6f0ffa398c2b785b90efa042c6f9816d1c3e392c27c85cf1cbe23448d285c30afe)) (q (ReplayFast.packedGroup 6 0x10dc21882f3080234d46188e0f1cf2057c3ae9386a3bb1fac842c2fb086d1c860ac87211b250fe61fc943f06324cea390d1dd081e074c00585c10fd64fcc15585df086e1c843939563210a1dd494d87af258d42160e98109163a42128eec40f03a6002c2e087710d4a0564bdd833306760ce43f19577086e10c420083fd2f7242648ee91e32b360bcc14f94ab014a43b48679119221644a47a583c108de38a28eec29923ba356c1c28bd4a3bb496491d961d23b95ee63f184310802170421b93f305560bec18095632f722b2abdfcbbb07062fcabdcc385071a2bfabcec5590ab60dc2970c27925c20a0aab1c1d302122c748344eff88be022424f49d580e6062a4e8d2631dfe558c7fd442793a25e742e08cd3084e275435a81c7039606ccbdc83932f7e43acb06d60105665832bdfc6c121d5544602d809ca1d71f8c89749d5884e5e742e08cd321d627443b897bf074e071c0e585b307261f8c2ef85dd2aee2aec2ab85590ab61a343e887cf084a5a644ea9649247a146c05284dd00da5444baf81f5068527560da81b313aa07d402280df25fa0474089806caf7f109cbce97b98b82072c0da81c7068a0114bd882ad01be047c3f185deaf6b0acc3604427af3a170487589d10ee242640e381cb0b6606cc0da97b5074e0e4c19b94ab2f721ad4897842b084e1f8c21957bd8cba4492bddc5f10c021d52bdcc3a70b821f8c2ef85dd2aee2aec2ab85590ab61f3c4ea84250fa12756b4c89d5014a238458649d581ae047408988e100da275401357b78aee30c2bdad79d0b8243ac0e581b50366071c66997b12f6a5edcb5bc633055a5adabdbc5c10ee2072c0d98cd32e4e0cf42f983272f671004bd957b58ee20bfc17980df008a00ecb93931b067a09fc2f9832706ce5ece3f18430af631f8c21b57af855e1b02bcfd79f056d5ea613d97a305055e7e2f8962caf3b43ac5c4964921d63642b46c6b50b7a10b4b4690f6aeab18c40238454a133580484c574b8cba4b1a875d0eb2e571f8cb05556d8b7a132448d87b2a1d7103c0e980fb0d6a43ac4e8956d225e170cb2086bf0bf258fc3b883a726ca071ca8b972aa807170c19b9402ae5744c487286f322515ca6665974b0a795b663b687d4ad1b0f84200968d0f461ecc4928f7f2d5653d45fa568d98020e146f254f78f4622dca7b5279a41249e43799270aa2f0ac436050eb881e074c07d86b52a2e170c4e885bd0ee255b41bc84272bd6071c0e585b303660e4c1d3968d21d6332c290868d259e2dc2875c32d220e4444b6c90eaad1b1b04b0096412c7e0acc19387d706861d5c3a1968cadb30ef45ab5613ac262fd41c18bbcad1b2b742bb836f0f462d5ab20c62b0c5a14f2b00c5f30c021afaab6c40f03a603ec35a95170b862744af581cb149e1d34ab68add038e06ccb009641080210b417990f7071a33a4bd48d02ac8348f40da81b3038e5d5487b9613870a0e3467b560185620acc21696d9067955b62e18a4f0e9a1d4c0e581b5036616cc0e395eb0d82037c0098015008a576cab8833d0ab2148419384010fae54d45c2911caa2f2f24a8b97392e3a357c3a98450aa2f103c0e980fb038e2744b2486c12a2e0de41c983a71ab22f4c3ae86b5018616f42bb956d19964e543a1844525ba0dbc48a8599111e131aab6c7710d1a44ac892551793a2103c0e980fb2c922f4c35a96490d8243dc1c2838d2a2e10b4aa4c2ff06b1545e2008d58a9970e1487b542585fe4c9e200842c93a3103c0e986e9001617043f594e527e60aac66985df2c1617742ab85590ab6072c2d981b5264e0e4c1d380a529962744a1282fb0f9e4b9c384969902120adc03681f5131e5442a12c40f03a61ba400594e50fd6582c2e093f30bbe17742ac81c7039616cc0da9327074e532c05289d117760e4c06f80450fa21f3c212870f2d3223824e8c1650eba1facb0583a7072617040e581b50b6617742ad85590aae177c66982ab27e653940e9942505f61f3c97387092d32042415b806d03ea5444542938713a150963f583a7072617040e581b50b66071c2ee85590bbe4fcc06f80452849532e20781d30dd2002c3f585c10bbe582c2ee8559039616cc993839317e6103c0e986e900161fac2e08cd3038e072c2d981b529ca4fcc2ef85dd0ab24c9ca6582fb074e02941c9855b0aae13ac155815f0f9e4b9c384969902120adc03681f52a22280cab68a26a997103c0e986e9001617049f994e50fd60e9c05283930bba15642ef80df008a0e9ca12c7d10f9e10943879699265b23841ac5327886e1c5c3e748b78b92532a21ec5731ced0f4e1d4975a8017042c00580fb07a610f445b8159174922de993875d02760e140b0856f060a05643f08433086e0f841d38c6f188e08641ab8879274e4e14b00818b18ba13ac03788b6a64f0564579443da65a0564182932718f90f4e0ac8cbc81f7002c085843d01f60f4a70fc4ef2c0103ee09d8b8301f6056478a8ada81f704ec5c180fb02b22b6a07dc13b02b20c145c1856f02ca1d743f08f73086e0f841bc83a701f62ffc1ab81af10f24e9c9d18bd12c02077427580e110092e0e0b2978d070a50bcaf343d3887a002c08583d309af056461743d387a63c540ac8b8887a704ec1c2857702b20f4c71d4057835e21e49c28056887b002c085843d1706135c70f4f158fc20ff47b94e1f82b2) (q (ReplayFast.packedGroup 6 0x6849ec81c7023a00ec0b5912b01425d7c2458341067a46940fa863325fa181c3aa55178d6a27daa85c23108c21924274544fa71e08baa1cc5f50bfa1a1a390c5ef0e414d762fa85fd0d094b3e13c935d0505480e0a581c7286600ec1d496cf2f3544ae0a597572ec1360e24f871b093517fe2fb85ff0d0d0c062fb85ff03ee07d4342827a80fb002c1d4814b00fa10dc0e394332f1e5a3420787710602042ca8b86b51b064b34b5b97a11d2e5d2a6c1d2750e861dd41a292c7055a09b4b5c43018016052c0e3807d075210dca19803b02365a343b8830105f6037c00b80a10b1250e4bd097ae9af313a438984e29a3b02c4b68407d80160ea4b46800b081e074c3b8814b2866071c01d87e102161ad4bd08e972f5e10b43e48d8306820d14bda8d1d2c9203546bc82132da201f400c8167289e028203ec1fb0ee20c9c2fd86070d0e01f268ec6b500763474b5480df003e0c9c2f98215013614849678e769b071dc40a59433038e5ebc35a803b2f7642646c1964901aa35e414f96d129560adc0fa83310c661d54303807d036604e203ec027010e148489595df00fa4ada6c1c77121321ad401d814b1a3a037c00f974b2d5218cc10a809b0a424b3c6c14d1d8d6a1dc4a859527023a1a346ac92cf24060e0c68e57af80765e3cba5826d055a5adc10a855306815e3e08d803b0032007c0b380df03420bcc2c480a0ad6f09b4b5b574bae4e154c19e572dad9e03449d44d79810a081cb93931b0bde35e2b68c05b02055a36005814d2bd6170cb7f857f234a5a344f4800aad1b55c4ba693c50752524c661975f03ea4cbab20c3a705e610dab13c65d225118d60268634ac4b1c243e7561d90e60d5ab09c4970d1956a61038344ab3b589c19f555f8162040aa65c047039d50fe2e1853d1996071cb2094eca6c70564665533b8b8605645275277845208ac034938ea4e7357c903cbc902b247d62bc942b294a1ed28edc159038d43ae245931f08a1070e0e185b499e702fc14f49bd88be152a41ec1f503f20ad2261c4c30b1e1322213d2dd107a53d214cc2070569015e2ac855b06e5002e21382992c3a015c2e0800b0fc60ff44de85dc93a35efc1c6838519e9002e2e0800b0d6a1ba43b889d121d633cc3f195770d1a5d2c5844cf3a1d6274400586b50dd21dc46af868d19e60cd4acd87e323b64b1a679cd5f0ee21ba434685c10d6a33ca8edc65b1b0143ae4e885c100161ba43b890eb23b60cd41c987e30bba55dc2ac868d014a1ef42f78b090cba46247d48239045647328edc00b0dd258043a187e3086e10c4bd784012da143ae00586e90d8217048f182f901b643ac19a933aa1d71f8cb774d1b8cba346a4e8c00b13a243aa1e4c1af0f460f22875c6b521d544b6b96892c93a30e9c2e0874300161ba43b886c12c020bcc8f191db0859015eb0e82990e86109c00586b50dd2124c617815f00ae44b469989d1171219748fa86c124ee0fe414e92751c1a10a46e883f524b947d617c978f1ba238341fa82190eba51ec9b18356a25b015c14c961d185e1d0c213800b0d6a1ba41d3912d074e0fe4a658e0ca25b1b04179829d87fa10b202bd61d185e124c213800b0dd204ec71d829d1a66274432e8b8900ae44b419a959b1b2144b68968d9080af057c09d86c105f2036c896833507260ad470686a10eba0fc4a3d86bf00ae24743118357270a085c0c5806f11c144b60af82f9085a4c9c1f08e0d00ae37443ae939a853b109c00582990e86587414e83a70d6a43dc9398d9105e64c9a14ec3a70dd21b04b0082f3040e0cfc99396248533109cb0e829d2b3a0a642e0800b0d6a1ba43b8909929560ce4679c7e32aee10c493a92c72dba100432d865d070a33ca14cc00b0d6a0a64896800b0dd20e9c36082f32f61476e0a28155040e0cfc0fd962506ce09e413d86230d7e17e4301955f0d090a6600586e90ee21a9484c97bb06660cecb8683a704661ad420787e3086e4ad494f924b231a0bcc01c86211faa0a6442291f511160f041ef429d8b7a109c005961d240e1ad48ed87a31c760a7493bc3fd065655ca8edc7b3185e34cc49588af2a790a7614e92072c3a476a936c1b70f520f5a8edd0fb13a330bc1c68d32853b481cb0e842700161ad43748771213252acbdd833306760ce414e840107fa584c936927523b610a4b16429d8b7a109c00586b5240e1dc4b0e86e9213252ac19c83332f761a942e4842d2ae649b40d787a323ae1ecc14e8c2f1a6624941c689d0a4db3004681865d071a49b2903d61d084e002c35a86e90b7a5a34ad4943f074e0bcc216840107fa1f24939920724ee1bcc3bc891527621ecc3d18e3aab530e9c21b95a925995a36b0e83a7084e002c35a86e90ee24264bdd83332f7210041fe927324ea10a4b4657b9885a55cc179829923ae35a2939d7b91c19480e90192730dea49a2bdcc385185d5ede316869f0d7d58760ac8426aac7478c14f543f8d8244b2450c0390c42112445088471fa948ee35086bea117188c34287218bf21afa005c13b081e074c00585c102b21c841bc83a724765edc69a83931862383c3ae87e30bbe55dc275908b1cf14cee15a86a1053d48ee0ac8721074e0de420781d30016170409d87eb29ca4fcc2ef95ab09d60e4c56d8b450eba2dbc584908b8cc201cc845472182b2103c0e9800b0b821c848ee87e32aee) (ReplayFast.packedGroup 6 0x22c43a18b3d165616f435a845a94d317040db87a90a4e16d422195712d8a16043b684070bb21f5c67583d70d4e12c2533c4450985298e0828a63036e22b45b14a638b825a5c0be48b1870a2cf2456c1590b82073c3a6c5792bb647d2185c30b21bd1536281845d0b0255649da44a99026202a23ac8af291a1e04a788474820b12a41c58ccd020a2d543a688ad071633342bb8d5f1c4e38d471e84fb0cb6129c35a854d0d9a36ba3a6c8b11abe1d324acc3ed05d2108466d88930b3a5c22458c38b199a2d5445687710a1622c435a895909f6196c88e908b223525661c58ccd1c4d22c61c58ccd1c7922b6a5e874d871633345aa4105ae3a111421f97390e9a1d4c1c58ccd0b7a17040828d5f11ba2d6435a88b116a6129c27884bf115a22d4ad08b289163357c4a895710af2149c1c5815f0b821764a9a8b3b2e9e4bbc8ad80e1106e076a082d71d088a5ce43a1838b199a16f4a52810517922d3c4588b58820b5c74b9c94a5001e00342bc838b199a17040e994bd0fbe29245a78b53020a527c58081d316520fb4075906920ee0e5420644a9895225645b144d789ae5aaa524c7df055525662548a48916313ecb1788b112565382254c75b09522d3248dc0d5266d12a6b9c971d0ea61d3425483850eb61d0c0ac87a31235255635a87b29237111421f85790a4e16f42e08b3d0eda2564ab888dd16ce1ad43d9891b12a925664ab8445087e16f42e094ed16ba073c2d9895916ce1ad492a962f2a0125669f187df0f9d25562e088dd12ae2cf45b385d916c2129c27884be8eb705643acd64902f912a693984a9169919663b687ce89535ce4b8e875302fa1d0c21387a3087e15e429385bd0aee17044ab8b3d095255c446e85d916ce2d8435a84a706de1524a7b44a98e8615e45ae8825294a53b4a4f931f160612a435786b5057e0bdc5b344a992b21e8c0d785bd02be15dc3d9836f124a24bc49585490eb61d647bf9385115e22dca4881d5031a1de425384a909560fcc029865112aa2d8407793b510362d7432c88de9493357ca5e8e1b035e1e8c0be8e470b82036c0e685b1247a16f45328a631cbe4bf435a84fb0cb6291c72c84a7247e1b346dc4a478a1656fa2ecc76d0b8251a422e850302ee24a42ec92fd095e16d43e084e091bb1f7c9cc44d787e636e20d3d31d034d0c7626b831d10975d0c61747ff8eba0dfc3bd47bb97ea0dfc9de8c008aa3188c34244d78ffe0c7460081af00165e3c60685bd07ba1e8c56e80db09ae15441bc8389177a081c17a833d068a0afc18787430d5e1eea2a8c31d1802002c60683dd0f46135c0d7978f083a337444888950a8a154444088af0ef60f14617874318b51ffe18e8bd288af0e2c457942d10ea423496e96d727260d4c1ab87390262115a3fbc8dd00aa212a399c3e72f35165e2cb8dd705d633a22cbc2e505d234da22bc31710da23721e4c15911850c76399831d2e862e2218ec733036e0f2418e97b500161dc42cb83b908ae5d0c06d8e0d1ba21d741c5815f2f725b5c09d81cf0c76168c41b889503b6108407080eb05ca0ba4697953b1a6d165e39997431ba2165c39982f52e860f2418e97b50716057c706875d2e665ee441b96d727264b4c0ed8aaf156600ac0d581ad01ce1fda2cbc7332e86364222bc00b08ae05646c84457af6a0e2c3b88d4b08ae1fb4a588d9688af0e2c0af85770b9235643ae863b106e225496981db0842165c07080eb0596363c1ab850d0dc2139c43c84570ffd1cce1e4831d0716002c5238a4903a61034bda838b0ee21ccc1dc8ccd1a06497c6d882e50fda0bf48ff473381b60e2cbda8733040e0bd415a82bf03f21a8414f8017001e008c99b85c300fa38ea18ec9c5063a0f24524c38b199a2d5a523cccd1ad10c764e2831c914b107466e88930b3a509a18ec3c90716057c005974b0e660c746668a49148e36c468182e519b610840d581ad112222547bf942d03b65b5c9c980e700561fda399c15f02760564af388291efe5aac71d431d872a1dc403e8d69040e0bd406d82b5067a0d1415f831d0c561a843aa829f0b864c521e4c00b0e660e146f889c50e66002c70e87a30b7a0e3468883792e9605f410396ab106a220c9d88e5d0b860564527833d0e860c3c3d983c90d5e1ad41428e6305ee0ada399c00b114a37c43998e1d2e86397222dc75d0aee4b741b789130b3a116a461c75326611cce1f8875d02be002ca7a8427106e1ccc46148a5938a2292461c7431cba0564a828342914b002c70e8a6d14d215dcba5817d2d5620d441b88af285a1db472e85c302b222941ca8d1128e22d9472480db2ae24cdc0bb89bc914b39749d887a3035e16f45368a6b14ce29a42e48a4f0e861d343a9877b0f6615243ad87590d6a1acc35b88a51186398c25388f927c61b3c87c57bf82b25922bdcc3eb105250b47bf8873112a076c1ab82cb08415ed61f683eb1b495c5617e9714af63141c97657af8cb613ec381558f8a0e563aad0c4f101d65dfaa66c4f101d60774a66977ea69b036c17a82b49aa71d0c665454d8dfe354c482854d2b41167e25388b50b3e151c9a6579b87d63792a9dc6e12a755e3e60683e718015d8609684dd02455d2eba583ed07ce36c2ba5ce1d07e636eab5cc07303195a3697e9527925226f203ec38b1999002e3b8800b00fa17042c285db278e052c1d494331d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c74b9c86c50af2056446190eb09d61d0c2228c230ee2304c412962f25c22254171841e9a83271449e8d1b199a38b460ccc190e9b05642e0874d038d346e5fe81af07ce0f744968cdd112a22bc4c987432e72307a68bc0650205013e226931f2bb657e4027483b9076075a675c4ed2a3133262b78a689833357c5a84b27964e39b43308d289687357c56b4b278cba196c68b4ad986fe4ef2559c2e9083d29c6ab8952702b50d4e3ae816506a621e49d393a314e12ac63ff8913123a3dfc9d38a71a5b6164ca4b4a698b76525a531c5bb146f15bcac048bd8e0622f426a4a2587da0ba466d491fa852247a4cac6e72a5d264e2a294b689b7136c2b44959a6aa0a2a4a0c75d06fe0fac0b283570efe10849a381da927b172c0f545998b7a1ee42cc84be92730bac211492d87ce333a48ac4ef1a8114fe383952e863b1b840d1400b863a026c29f81eb001627a42c2814d234a17042ed942b0c6243ac0cf816b033a1d0c222843f09d65394ab88ebf28424bf40e38a3714e2030c3d186b52ad914fe00581eb063a052c3ac8b6283d70c7404d85850b82176c0a593c71d7e24548d2942b13d25bfcab8975d1186122c3a1930f29ca5cf4ba6815d02ce0674bbb8379280650840d481b525fa071c06f86050d7e0adc17181eb07d6336a0f5c1eb1432289449c853f1461245618e809b0b823afc9e3814b0b0a176c275892d0a221454b249757127a25043ae8d93122a5d44acf8e270ae61ad4a3549419c1e567c6f1493d87120dfc67a492d863a026c2e093c71d7e24b41bf8b44925b2d149de8b5492370ba459949158cb6346a46fc37919b923761d695a89137170475f478199fa1974714477786a60c3cab9445b88b616d2359d1a5162e170c0a694ca8caf197408541a38eda101ca97409b8eee2e243bb85bd063a068c2c4896d12d6002c5b28527234a170c0a697472ae218c43a1809b1616195c5a383eb02ca1acc5ab81b70f525dcc0e780b3291e009c0b58087137a4bfc3b5961b065a29a2359c75d07120f749f38925125624c443988af11320d5c3bc82410835195e0b6876d072e152c23f92fe81370c740d19571029a170c3bb896d12d6026c44d816702d6009c48d8b2083471ddc5b8800b16ca0c740d18b0b071219845c48b710ae6170c2bf814d2e8e2c5c3a195db0cae1e020d1c77717121ddc5b8857300162d9418e85c30afe0534ba38b170e86576c98f81a3168e1d741bf877b0caf24549d886b30cad068e0b683a103451fee2c4814d2ae25d348d2843f0ff522ce253845909da03ac2684875881a1f423bbc875063a052c18e88b3012e1624ba68ab1156a1dda459c5c3029a5bfcab8964913e6330a43ac31d13d20c740a58874915b332420d4875ac9236423fdd2fd29451ddea5f81c68d6716f49f3465796ae17660db81ce863b002c082831c8a931fd440a4547a6221dea22dc7a919d60f5c22bc6ab0961041622d8d5f020a2b6c22d8d5f08ae04142ec8ad92e76357ca728adf0d6a24f44a085bd0a7e2b444e28acf06fe05944ac8acc8a7f13c435a84a70b7a17240d787a327ce53dc492892f125614fc2a385490a46149445a859f116622bc3bb84d10d961b2425f84c50cae039407488c500661fea2ecc45b2ae2149c0828d5f128624fc2c085bd08ae131c56f86b50bb22b3c1bf81652e722b343a189588cab0c64b6a445b820a195456d865508b6115c08286b317fe35a45e846b38d66305a35bd64917951ace2de9717125a241c35a865b09f61c141748be28cab116c22b8105240e1ad42de8ad509f61954b8b88ac8cab2b5432d892d120e1c141748acc88b721d422b810515be306461886c509d6142c615865508b6300a32ad73b094e26544c988dd0d661adc3d183dd07ce06bc22c84a70ae616f42e493e7124a24ac44088b5116e167c45783c709a21524291884d0eee217432a88de91bb1e8c1ee85bd0f7224bc45984bf088a5c7243ac10510ea52f456d4875898e16f422b8105297a2b642538875115b116c568487589be2494b9d93e6898f17045244457820a115c569445b836e22b222bc10506df05f4b2481591815041643a8d5f020a116c0db83bb11ba2714263838b02be15dc593875d07d6115c2de86b5106e075c2ce836f0e865ce459944c79abe0e2c0af85c107da0ba466d84210b26166c4488893112a22d444788af285a56849c996d700de04ec0e780c30d6a131c262844509d62acc24e8b430ca2423246ec5c111ba16046af89c516922cdc5c583eb0eba0e2c0af85c12e72456c3a18837112a4b740ed842112260b2cb0e487588b6041443a81b714c606dc4568d5b1ad22cca6adc1b7115a3522531c38b02be17041f682e914c6108258ec65b211921d608289c5036e22b422d838b0b822c741f688751ad22e2c0af81d30ee21f7c5248109170203ac0ed9069106e0ee417b973316892c760db88ad1ba652f45994875871606dc0af85c110ea0e2c0af81cb02765b5c6ad875d2f7121d61f687a9036e17040e987df149252f40848b1d03b63ad441b8f7f034e21d444883d920ba108418782c1069e2c4a6c7d1fd054647626b4c5c12d2d316e2bc942a9567160422e850309352abe10383b894d711049b84a6985264c0a531c895285a4f2cb6b445b88b6298c6af8b629163223c9d894e288b704145318d5f0b8223745348b672e72) (ReplayFast.packedGroup 6 0x16ecae888cd11a23dfca4883e1109614d43da88c329ea573c70248c39c6233fc1d38a00909737dc1f88e228e6715ac0ac96490d6e130cba1812b1ca616ecae888cd1efe385ca7a8dea8987170c0ac812b03a616f404d84c3178a1d740be80fb038e13f435a96230186173c3a188cf0a7a223c53344c38b8605640e9978d119e223c9d8817d01f6071c27e86b52a2e030c3a1896f09851ade0ac96490af615ac35b8bcd025615ecba187710e6610041c9842d14020bfc3468b2721e91cce70b8e530b7657444668f7f2d560fcc6da46b782b2592409585bd0136212c35b84f90e66173a425d78d0e67233c0be93b1111e05640e9839301f64cec27e86958e86545a226c5732a250d5e3fd89e8837f06fcbb9429b882e442a0a7c09505ea0694141827902d655aa048c091029e06720f5c045016a0a9cb5e829a825704ac0a58357089a1a54226812b06ae212cba181eb06f20e241bf819d19ee02545a341eb83d6383456c8e3a83d71ccc0f581af07ba24b466e8895138622bc3a1899290db002c5bd484b8256524c3ddc357089a1a560058e8486af04ac3dd835689bf4cd435c435786a6052c1ab435389be15bc53488d91132234445788cd10e63dfc3ae837f06a50d5e34a974310950d4e1f5816506a62ac496d83570efe10840ed87450356016431e824105960c5c436821c9097212c26fcad909bd212e0a5884b07120dfc67797571675212e425856f14d2236444c88d1115e233443988c30eba0fac0b2835315620d5c3bf8421061e1d0c1208341075a3402461cd512c922cea425c56f10965e54558484b943628646a8923d19851eee0958cd902561eec1a384df2926052cb248b548f770d1c26f94931acd04ae46f844d02561eec425815f07165d0c0058e030eba230c09d95e72f723742461c00b16f620b6b248d8a8f771eec09588df2e8615bc53488d9113223344398f7f11851eee09588df0ade29a446888cd1efe21cc3dd856f02be50b41c5818d28be17243ae83eb10591eee1c5856f14d22344a16945f02765d0c34acd572c922d12095c8df0d2a113409589f70f7504ae0958a3f09be2fa251fc56f14d223347bf92db168606a44a0c5c32e7d04ae2b7815f14d22344a16838b031a01bca2f813b199a236444c88af119a21cc7bf86e9025659244a08b3a92a30fb46ce48df8d2a237c4e28a3f0aee057c1c58a6911a250b40c6806f28be04ec46c8899119a3dfc6668171038e04ac91e964901aa2ca41f6949103b610844a889530352038407582d3004e072c5a985a30dc2118c6bc9130825734fc1f681db08422c5407080eb05c604ac2868d64947f27144fbc38b199a11340f5c1eb1c5d237e4e28347089a237c4ac84df8ade29a446c8899119e4ec446688811efe16ec0d783e707ba137a4accbff02b22f1cb248ad091bf002c610482dabda57ba3dac4ff27b91de609d957c8d2b11343da86950ef228fc416838b0aee33346f08e2d1c5e05643ae8ab128b21d0c6658e22905b2fbc56c8bfc8ef31dc4207844d0fda16f43bc86b5225e1b04b0088df0716057c2bb90fd03d60ee453484fd0466081c468882d216250b401681ff2bce2114411813f025e04c419390ec91bf2d0c00581590ade442ca1f83dd0e862ac45f447798b9227dc00581590ade29a484788cd11a23dfca1688df0716057c666818d1bce29343ae83eb2bdd1a563da8771081e11343f68959147e1a541c58577199a43f471783950b7629a467f88d10a6a19744578e230ef21d0c9b18e2c8d2b2ff461081af07ce0f742dd8694947f308c03e8e3092b31ed43b8840f089a1fb44ac89f70d6a44bc88583dd17fe0e2c3b690fd0f7a0e5431196271a0127de71e807d186125663da8771081e11343f689590d6a44bc00581590ade29a427e943f119e1d0c44793b113ed25662de800b02b215bc53488d1115e50b446f838b02be33349c990fd072a500c68290b10a6a094c7148d530ef1237e601889b87ba442a3dac771081e11343f6938d11365d0c2498c1f1d0a3a1c700838b02be16ec53483eb2c2a3624468892308421ed4692489b8ee2103c22687ed271a16f444d86b5225e1b0400597430ade29a427e88cd119e234446c91231efe21cc447942d1132230c1c5815f2bce43f409d83b92c92071c11982070a42030c858846711421322461cbf30eba0dfc1f5816506ae076c21082cb17c5226e00597430ade29a470788cd11a223647bf8873115e22644a047b585c65cca34ac92115662f82226c8c30b0a09bc46193c70b9611340d783e707ba2b6434a800b1c011a562c285bf02a61ed4a05863121d6067c0ce815d11bd113644d85cb0d2a172c44d88c30b7e054cb7f87b513d211340058a3f19851a560f58e2c89bf1e8c9f384df275e0f1c0ec841f078a1ee43a2869502c602bc16289590629226e44d88c290e321c4ba88b0c9a370e5c9d24c1980162b5a5a1cbf315b22ffa49ec6210ccd230e49e88c30fbe582c76685c1297a29242ee85591832346c6a08b43199a38b268dc7a9036e1f3c0e685b50db202cc2584c19938a30641c58ad69833346c6668b50918724f44618c191a830dfc1c58bee98332d0c6668c191c5a057c2e081b7039604ecaf38e010eba5ee46e54c19999a5d0c60c4b439a365d0c60f48c3927a27146a0837907120e2c5dc8bfd07ce0f745a18c1f0b82)) (q (ReplayFast.packedGroup 6 0x5e627d0c7a30b7629a497b87b89d9b0f9c4a84eb58af61262741c68109312d0e2b7865b168613fc468877927b938d610382b69c63158c03645d98b8617620b8c14502e138761c9933a9c130fcc34a4de78b7224426f0c8391efe22ec466960509a1134e3e787d10d8e0f846cb81d90b26166c2e794fd09a5375e2c985ce9b2f20e47bf88bb119a581a2ecc1590bb135d6286941c8cd719ac24e4d65a9fa58da6b1cfa122fa08e48e1449385ce124a6adc65b2e5d02461d680909aab15840b5943a9a8350549f14397872e052c0ce4d2d8cba51ea682c1670286067a67fd60f219d33de70d83f11bdd23a647487d0998706dcb624c0389de448a14dc29b21f92ff630d820096a7248420f4b4389fe1752594c72322150a6e14d90e495b35634a2f85932f11214e465885295671164b1a88cd156322d4a7c4a9d8016349a533cd75112d236e46d88f8949b0bac1728dc4947f3d2c85882392189053e1d6814e93ef05941f581da932707ec0fb837692a30fac4a8496f85ca1082496c00b1825247611f966a8823104420a90d491df3dfc9d748dfa2461f2488648bd81ae47a2458c65d05d61c0a425d40121fd20b60fd81f907a1206e4e28e008eb30fb49f7473382965d5a0a7c207029d1ade0b283f52735135e316862b272d124e07586cd11790a5e27a845901d60a5a04dc12b0136135c24945c981b612ae10382f5057d04160bd81048927002c728409b8b96026a240c4ef01d656ba1e9c3f10d2906fe240891c8137026c0a5849307a6026c0db8cd30b4a5b140e383a9286606fcb9643d38926026cbd6849301360f4cb24877107525d5ca1981c700fe047408d810f098610b421b920303961f242d184e504523a0c3468d9b2e020d621e9c30507a5124e04d812b02961d6207dc5bb0ade074c07d86b509fa173c45888ce89034e9c66444498b62073214bc3f30d9a557204dc09b2e860a5c1bc85c901365d0c224812b1815026e224809b09010dbe033937c8137112414b83790256074c2de809b0ade0dbc07d84fd0d6a173c46688cf11a63dfc44793b1120e12ac5ff8bd1035e1e8c17c87b3098610b43ba8bf307c21c1437f816503ba0b4c5f1444988925d0c14b8379092617264e2829d05fe2742249d743070a04ac4e28dee88930a5c1c2849308921724701838d0d6d17261c6838506f216ecae888cd1efe1ccc2e496ab1bc11cce2dd95d1119a3dfc2e496ab284a33fa35bcd2705fe130a34ac5bb286117261f0842d05fe33941f98cfe889304ac72985bb0892574226bc12b0eb5132639287ec89270a5c1c6838506f204ac0e9809b2f1a23344678f7f111e4ec424980fb09fa12ac26484c3085a52bc6f144c985f25522255c1590d2a4cea249c09b2f1a11264668f7f02561d6c2554297852e1124ba18c1f08925d0c24982970b7a27144774449852e1124240cc1f02b2212a224c297090204ac0e985bd013615bc1b780fb09fa173c46688cf11a23dfc44793b1115e11245ff8bd1035e0be406d84c317e61d740b283f10efe51040ee865d182e03845dd80990245130e1c993268893056434a9330852f04ac14b974308923944742857702be16ecae887b5119a23447bf942d031a04ec669956f2e8615dc0af85c91c022a743ae95ef07ea372a14bc449052e3a140ac882c852f120422482970aee057c2dd95d10f6a234409d892d2c92170c8ad8d54852f130c74284c30256056414b8e52898715dc09587b502760a5c3ac44ab89ae386a14bc393052d11262bb815f090204ac0e985bd01365e343da88cd119e234409d8f7f111e4ec4a169649031a00ac26186b702fa03ec0e386e909fa1ad406186c12a2e1324262911d21ee1d1c2cd84ab094e047c1d3949103aa437c02982cf01de206c44f84490a6a51643ae8cf48d6f5e3446793b1111e15dc3da813b03a64cc43a1817d01f613f4a8b44c38aee1ada240c4c30902307c09584c30e66120446f856b0b7a23be04d812b03a6302c5f980fb0eba13f42e788d1115e1dfc32e8bbb074e0bfc14e48df983e1dc42c6856b03a616f404d8c0b01f613f42e788cd17fe2fcc7bf81af02ca0fc45e881dd05f2036c0708129092a048a240c733098615ac2ad85590aae237c2408e8502be16ecae887b5119a234409d8f7f285a592466981c7031a169406b80d100de06dc0af85c91c022a743ae95ef07c255cca9783d7063e1a9c9bb88ef00da5912240c771098616342b5855b0ab2155409581d30b7a026cbc687b5119e04ec4479649038e030c4b780fb0dd213f435a86c1098a43dc88e84a7074e120428397bd1a5925be095817c91bf1ccc261856b11be3a14496c5bb2ba21ed4466813b1efe592471694f51aa9237e3998771098616342b5812b03a616f404d978d0f6a2334467813b1efe223cb24817d01f6071c37484fd0d6a030c36084c5223a166c2538507292238241f88e3491870be4216484bac922f32399c733098604ac6058393264e0be45e84733938a130c2b5812b0e66212c1c9829702761ed47424297ac92071c06882971b1616ecae890ef219223347bf8d63077e5aaa425c7590276394c3dac5bb2f151cce2b586b78256074c04d978d11a250b4a2f813b2c9205f41c980fb0dd252b2261c56b02b2592435b84c3179a15ac0ac96490d6e130c2e197430e66072c0d485b31b1615ec2e1856b0ab2) (q (ReplayFast.packedGroup 6 0x29249db85df16f22e042ad84eb08b2129c3b945dda8b22e34a728b6f0ae651b45a2875d06fe22e4457877f0fbe4edc2ac94db16aa0f742ee549380d608b2a2cd46d0ec21f6ca6d9458a9031d843ec892b2a062d542d294811d2e20baa40d4b70fb21d844958b5507ba55241f0896512d24fcc205948115e62b6c0af9492a96f1f64a81896512d24fcc3b082e30e5a52dc59982e516122c7c1d186bd0f3a505c2ab876ea96f1f643b0892b28b352dc5aa53f392121e94a8145dd8fbe2214a3a85c10bba2924a8e855b28b24fcc24653cf96f24c9c4988899279d52de9f5882ea79f2d141f183dd114e52dc20f837f15b62e344b489652a1e5602417cb451712567c56d9585105e229c1bf81d783ae2e32417c5bb12d2259444b93a714d233242b58b8d105e4f3c5c5559f8b7615c453394b6ab0b2e245a28379114e225c9d38a69199215c45c683b115b5560e17483e5083d4f3e2e984fd16f14eae4b48965163e246eb7d955d247a03549e741d7aafa2e242c5896912ca052ca8783b127562e2c57985bb03ae2d1466c8b55035e0f9c1ee89211236107a6b8d4f50f460f747bf940483af0ec42c5814b27562bcc4b489652a1e2e2cabe8b890ec2246c5bc83eb02ca16ec27e86b526e2233446788d31efe4ec448381d70e0a16743288d70ab03246c5c5557d8fb651d2ab7c58504dd55b60b4955d829655661d893e0aaaf04ac5c652fb82d6021c97d555582c20e140c4554f87fe2d12a00c74f0c461e5a425c84b280210448775361a6c223daaa4c7610fa954ee323935085b71a5c16d5525896a11b4223479f8bf21a22117c79f045e01a42b453658e3a4d92995d32b0ccd5466b3e8fd4aa2f13345985513802e003c0505501802e003c04e54fd8dda5a4284ad4fd006a00e484a54fda12200dc8b254f78c3a53c633395e910890c5639c8314a87700bca1d8076a9c702bc42694e181de207443054cb843a001c14554bb82ea0d6c2d981e8a96f0df445354b586fa560aa58c0eb295f05940ed54ad8dc2501caa642ab8fd60aaaa52c6b505d25e02a51c05b2ba552860aa80dd039d316e2858c5aa93f03ac1f681d92c625deaa49c1af1075022e2bf87fb0115523e0a695eaa91b172c587800b160d51ae098813ca8b33e6c237928c8c6318c4a76543f895a13a2a1ec019003e041a069c3a901a5053e390936481a7025c97d8167287a05ac0a7970f01a5053e04b92fb02da16240a740d381a65beaa1ec2f903ea07e406d82b4a8775a8c10154318ade5842a15c1af299950a625384ef0d6a56142e954278046008400b933682a315fc0a8978683bb06bc0b283f103b9502e0148076a807184431e84710dee19929fac0b9053d4fce02d809f001e041a22dc7a908b54fbe0de87a9281e4dec1eb53ddabe658cc0b981e8809f15ec02753cb8b8256d29dac1b121f14e962b785d4a73b15dc1c5877aa73716cc0d98d54a73310043b687dd0afa553a2f0c5830bc14e4e27084e508c6040a9c8c24d2c9d4df602c82cb0439452602f8261014543ae8a4915d048244da2c7c1b103c9133e480890b116a4e9c2e985d50b1e15042674d478b8e16e4a924d45881e026a6a1c3e927dd0e0e3ae83830d6d0d6e3b687d686470c8c1ad8027041209f2667d38d0eda0a7c35487ce98b703f4b9b85a30b4e138c2b281e09787188c345492b8f521f3a482c3cb25cd0d461da8350914f0f8c66745918b824fca23acd4d1a8a16f435a86c11a921b14b0585790b7e13ac28585110fc6351c6a1817d0136316c22c84a70ae6196c6278bc3114e0e2c22284752e0e241449587430e0a4f9c2c884131a7e10248884d6f8a2a35ba0dcc3b1273a06e4b914e978b0652ea0dfce97037e2f0a74bce9713ba276c0a596fb28660ea401d8d490afe4f140d0816b25f906fe0df8d3f2e8635220dfc1af037d3a5e04d8b10837f06fc34a4e1da1d60d0269ec05f04ca08b20dfc3f11a7a04ac0be85cb19fe2f0c0df87431c3a352267fc14b1d2d06fe6a585bb037e313c09583f12ba205f469e88d119fe22bc3f08d4d098654f41ac82ff162106fe1f092d502ea34f40df92dc99ff0f843d183bb07e234f4999876d077e33fc3ea4c5b9a92351435a86e90d821dc4a498d3d26fa1d0c0a98c5b0fda44ba9bec75d02fa0dfc35a85bd0256313cb118d4b0b7e526469f83dd2b7215cc6a1930f16213c1e37487db1e0e35129bbc17706e1375e0d783e703b119be33c866f282d365e0ed81d90a8a375a26ac8391b2e22ec2a084d4a6e316ec2e95355a7ea5aaa9a5c4f12efd1da60db975e864b1da4192443d8ade10f29a3c10f2ec533ce2c4974c8d571aac679515b870a456a9a2c57327b9273e22089cea66f2f24a5053358fb252d2993c5bd2e2d4c7605c8d16a62b03ac59c44d381d6134a988c67f0f394c0e32f972ea5ff50bc0c352f786f610823ccc3990f314bbe3ec938ca3b303ac8ec5265a74e29a2414c829285a3dfc4689264a5c353f42685273a74e4e8c932d5d10b2652423ccc765067e1e5c3cc86290ab6161c1b9934b287949562b887b4a47f007401184410206138a903c15f03b5480e2b88a68a3eb49942379270a3d3141c9a251d987da076a4b7c3f31bb9069e3d481b707ae069c9c8855f2a5d0e261c4896ea3870e2c5a150f98a52555a875d5550679432632d86fea0d31c7cb12505d83f6) (ReplayFast.packedGroup 6 0x170406f8871247a4f64ada81b3045e52344cd899d004d08be1758b9302562bda06fc14b0b9605f491e93d9135a2d7c0058b68803f034406a801f24fe21c40be401f816203440da80230042007c007814b0a360a9c97a87c101be35541179770854f052c2b29457045f5d14a8940878b82021cb7d8ebf278e052c89581ca83e3181c1938e1c832b2bb40058b5e8127052c4f340878296071c043814b0b8251d404993c70fc63afc2c28645033d04f6766813d18ea0f94632413d87c60fa463340df8f8202cc25885b48127021c2c2814b28ae548468293c70b823afca3a87df2afa55bc0e585b30fae024caed80dd008e011406b80df093e146c372822b2659037ea5586410686154c3434093810e052ca9085c1039616cc3eb81b50b0a067c0b4816b2ee234149e38ebf28ea1f8c3ef957d2ade1da426c80930e86270c1a181f50ba217d42fe843f2de20854117964912c60a9c28d84dd20660f0c86e861d0d1e431c532843921a21ce406f8a1f12a1037e905919b24320f0431e82d703e1024e9e385850296067c0b585c103961da40ce817b21a2421c86e90e31e7204c419b802b027a427c4118253108a5342043c967027617040e581b50366259c09d81c72ade27a404993c70b823afc2459395010e357c233957d28ea1f7cb0987e30b0a05ec2e581cb0ed2037c4b2896321ba06544d3882721aa43441de8b4c904f485c8fb92190c2600dca3588271146111c00586b51725269eba790d6832b1da40d885ad134e26b442590d121ae06541a6944f216926b60d889af135a4bf256dc16b25e127a64b3813b038e55bcabe94750fbe584c2c285c1007604749a380a102d601842468ebf278e21f48d287e30fbe3aec86e85690d1e1f1c86b8ecd19ed25a642587c70ad1259e0a5908692cb052c2e095b5278e3afca3a87e30819258e84c960c878747548fc92170786467243ec48b13d2113a2ffc61b2d391366a1c85ff0b8205ac26c887c925f36a463483f11b3d0f0e1e182d5069a367243dc6a3091a1032351c16d0c8b05a420644d982ce3552258c6a309b212c223ac4751a95190e2ba94b4880b10149e6447588ea1f7cb058d4888eb190c6a784751621190e7838d4c88fb190c322847d08a615f4346486f8d121a1c3b293808f6b1ed496c928f0dd64a423dad29325321bdc94e47a1a4b245c411b91ba8efb052cb7d94332d6e0cf23a3c57f029a46949e285c3033a06840e380412735194e1278243227117b601393670f410e4636d952c86a30d4431296fc862b1c3c9f94273872221ec18a4005800a2174146800300124e0a002d32910de00120f1c19703c5087e016821f26e63f520f1c03d04e60454a8841d78c36593a0b9c6b51b2503ee3bb81d716c60ff43bb81d716c603ec21883a707262c245a28b33043205cc57983f51c9615643b9417381f61ddc0eb95b316c503ee0eb8b630eee5e8407d8653171103ee3bb81d716c603ec4978b8d163e2d1456d83850aee25a44b287b515e60fec0b7c1bd0b1e05bca1b81e302e61d140e581c72bc602d42f64745837a078c2c781550efa5cd40e680b92bc5194e0eb87e316c503ee09d877703ae2d8c4b48965036e03ec57983fb0b1e05bca1b81e3038e02c40b985ed804e03749f740fb8eee075c5b1813b125e2e3458f8b4515b60e140b0857712c6259c66981c70b6e17040618b8916f2574407d88cf11a21d1c3a2888f115e50b43f0908d031a2e2c329865b005613f435a85ec963f27143bb492f8eee075c9d68b62910b13f42e9482fa4ca24ba3f5c7eb11091dde3bb8b8903ae2d8c41787e9171920be4178af316f21ddc005482f83ae2d8c3bb945517111dde58f81d716c61ddc97d87dd171a33240eb8b63105e2bcc3bb92fb0fba2e342b79285171623444578b5505e62c24696954e96ab234445781d716c61ddc97d87dd171a15bc9428b8d1716075c5b1842d09860e9c5a28d2d161120be4178b6f15b520be4178b548eef2d540eb8b6308062bcc0d78b3307c21ddc56d949127be5e345bc52fb83ae2d8c4b489650b763c5c579946f15b657445aa88cd1efe539c599528596aa075c5b1896912ca1f845b78adb105e2bcc78bc403036253a40e58e09ab6e2e060aa877c905f06bc417869496df1ddc5994a67835e3822417c3f316651dde0eb8b630eee29bc5794777a7562e340eb8b632df650cc01d814b075225a44b28b1f01aa2de42de8777004e05c40b381a10b12028417982072e4e4c6c2f797a88eef002c2b781d716c650cc1d492fb010a2dbc58484f90b9e2334439838319fe2d123b9cf1724ee46fa2eeca67083d075e5998773171617745c48777168a4f3c5aa882f15b65264579835303ad20be2b8837d14d24f546a147778eee0f7441747778ee62e2c2ee8b89081e1ddc5c687ed19924e3446c8b551132560a3bbc77317161ddc417c9c516a91dde2ee8b892b06225c9d38a690ae24eac56d47738bba1dcc57987770ec21f64a6d8b3316aa0f9441783dd08164a123bbcb8d0ee62bcc2ee81b127f22d144178b550812526456d8b330bba2e2466488cd10e60e2c3ae83e902c21dda524c3dd07ca10723b9d55703a652043ec86e1166604245c080eb208117762ee8af302564fac5c645dd8bba1704a368b8b03624f3c5aa944308121ea42b085670b1e02ec3eb45dd8bba53945b785c10fbe)))) (q (q (ReplayFast.packedGroup 6 0x3dfc44193b1119a50141e283c70f724f9c2e987390d2e185c277874926ae1ae20ecd15b111a1df44bb85bb03b258dc89d85d283b306bc1f388cd1efe0764075897ea2b722348958539131d44ee4c484eb09ee19f44cb512b82d25c6a762c17514652ab6287867c94c3144c33e488d911a0f9c0d7869514874fac29c8ab4911b223429c89b8944f0f944d1488d911a1df24dbc971264e257a446ca272846289c4db8ab52e221d84acf8a69145623340ba888d2716102c45a85870b665b6454281e90d8e13cc7624a27936e1f643ed8abb156a5c441ee8a69141f236444c9583142124e61c38938936f15f4b90477da2761df24c6c7a90b8206dc87c48338eca44aa3becaad0efa20cc52149618ec2536ca0787d92bed1df64b0898d0efa298450789b72b3e51b45134a0f92c2283c4c649eda71a536c0bc496193da598c4b04aab837a43e23bec77d10675d0c555477d8efa26dc55b8aaa8efb1df4012860710660c9c70e898d144e290c1f881af22761a545564e1d887e181c1d491a50296387289dc43f2e3a2aaa419ccff131a20cc5568a4307fe26dc507c1af141e1a52591c57f164520ce2008832a257160cbba50e3820e12323bec77d275a290a3bec3ab0efa26dc863c7dd080610c23bec3bb0fd22ab41d58607004a06bc3ee90bf144e0c9c1f890c72dfa1df421b50c78d2a263285fc7dd0756421e2008430941f0fcc5074e0f8eca22360ba97748daf0ed4b6746d58daa179c36b43f78d7a4c92147c3f7111a0a3a465c8cb10c5207e349881e9b5317042ef4cd782a6335a6b1c67f0e59276e1d48e0e91c707bc31f88e292cb3d4c11f91388043100c4ed802113ba25924edc02106b20d1c10c84031ac6276c85d4d558cba421a4edc3ef080600842c789db13ca25924edd43727dd008620189db06b207e40fb81fb0042278c6d48d54804300840fd81bd07f64c12843c4f7286109e613c956b05053c9e17f93da9b0f0df46a14d85a6124c7c04e4d7f846e480258cc76507462c626bec175091919be200876d073e1f7433787d098b705843ae908d28ba35da591c1530a7507061fe81c0963703f42464b198b061f949884967a6720312185c30b12ce3614a5e8b1892cf0c2c6be830b1e4e05f42e586b51646361c62b8c5b1afe13c423a86cd05d22c6c380890327624c9c4b38d609b0f2c8c18586b50dd21b04793809b1b0e1f6c8974b2386162c6258dc4f101c25e0423a430b96463c9c6af86e90d822c6c0be85cb06160ba423a430b8d6a1ba41854b23a9ca357c5914f279e4e16043f193b687f30e4c1fc4f278b961fa46c3945518ae002c6be4f0788165b62768c1f703ea09ea766d0bf04a2427275fcf7b1eca08d47a84ebb9e765a2485b4179803a00940bc97748cdf1d842c3866f0f39392e8d5824d232d38563298f669c230fd4a584e0f82964172704c7612a9255443e84e0580e652226f9d69924ee16aca834da984320fbc8c983c12365355610c8d549b3f012c22741dda74607720c9c19b032615a26cec1e703ca159c2d995a69ac708acb4982290bfa00342514d5587de468a6a6c4b92ca5352ea1794b49a0b4e4c0844cf78c4e53b2057c0af05ba1334a70828e903f1bb431f84cd01de1b4c465881e993b1ca43f64c81807e5bda5fbc1592a092e368998b8ba2521dd487e43b7812a0eda5c4d30d266d2de6986949a96df05848ad4b63aa72080a5aad0b5213e08e479c4b498af602920e4d479013e00ec0e44b45a7f216cca6f4b33a9b215a21cec39d163f1db41ba4b17835e0f7441d43b78b160edc0d24b118ec25132584c5c315e70534ada4adb86fe229a519c48d003a008c0834a319dc63b841a48ed0943f3b943d78eec93d31d84a6b47518afa1d441d59546830b51140c249e782d25c920dcc58b0371107e1f0841e935f056499849ad82960ec403f81c692cf10242c745d18ba2385429c8e0e8ba3383c2e88df302562adc64045d18ba226b42078e0502161f7470a45d1935a103c2e88431075626bc70a45d192ce32042e88bf7135a38441f0869507fa5e4a4d7c10b1c0926b6b958e0e934f06bc34a496792ce2d224cdce092bad259e2018a311466259645e80f88ba32d245188a330ba23204a8497aa8ba338144b28a3114660ed4b7d807f8b16034406b85d100fe4ea40a4816727c117462e881a492cb25942e5840f021638524b2ce110fd2002c70a496386620f424a8d5e32bc923de0fd81f706d9228e0de87a908120f5a43ec63f0d320b64a654871909e216499185e711ed07f60fe913b048e358a0fec1fd04a6358a413c02f1e4d208e31186be8c8b4fcc3954585a542479c16c91ba8aa70f74ac1414382ce050caac44d9a916525a258c3af2a6d0f6e34b9360860307ec0fc83da803f007cab78301023e5bea1e1c16909190c0600f956f28ea1f8c2e08ebf278e052c9ec81c722564c2a153c16903c108be1748b38803f052c00f81c683e334ec0958c4a81bf395464e80918016399a00fc14b28ea1f7c2c2956f003e33cca95816b033e04749a3806127b2146c2d685b109d21f1456d4087a91a2b8a00fd4750fbe021c0a5801f1abe5d5c06b80db162e0244ba88d92812351d400f80db0fc605f200fc58528ea55bc2e087df0fc6021c00f814b278e3afcabe80df075a49fcba2809101260c040b3887d004e46940f840df8296) (q (ReplayFast.packedGroup 6 0x250c27b86c327491d6e364813101251b2601b809303b2172c00587e30d96181c2fa87550b8255dc9ae8b8d22520e9c5934697806e07641dd86578c0e009467f83271c39024e32b8093006e008c00e95dd060a1b221dec4030b1d024e01b83bd28aa024c1dec3bd0caf26e44d097bf128d147e35a89b4877b00dc011801d0d2e100c2c783bd074e10b417f8106877b07642fa85fd0d0e00dc201941f0eb60eec012860707fe0c9c207843f002a00743bb809d2b82147c5c28657254a49041de928e8caf2c9c32b89ce8eef00dc51a84030776009430383ff064e180c011829f006e5c644f591d68eb700dc2ad941e8d2f00dc36b84d187525b3a049c6cb137100de3ad80930d2e134401b81d90eee1edca3689ba8f6f5c1476289468eef002c552970512bd1d6e0498697006e07643ad8a2f2e0a253a3adc0930d2e134401b875b03b21ddc56d8893276226dcb82932715491dde4b897051581024e34b84d1006e1d6c3be856f0eee024c3db89910dae175446689471efe53d44a740938eee1d6c01b81d9012626464c48b171455024e04b80932e1d1ede27b89708eef13443ad803702560f743d1843f26661d0c507946d13711a5e3be875b006e13443db869713220eec21f87a307ba4ccc3a18a0f0eed264621f96e52b2651b404d8977136a15bc70f8a2711b222644668f7f07164ff4210899d05ca268a34bc7b709a200dc4c88697154a51b400589ba9323276401b47b789a200dc3ad87b713222766a7296e512d9264634b8a2f132215dc21f8adb112a22bc3ff8743141e2ad234bcd5f0d2d1ede26880370eb61df42b789d91466175446793b10f460f742dd87b70e8622e2519c4ef1445283e2bd95f093b3283c4c489d8941f0dfc3ae856f087e00540128441004600742898adb112a225c45793a70efe387c3288eb52c8927661dd87768d2f10fc00a8441003a160434b850f1465274e2c48a9a89a3076401b898915790a664dd813180162a9201bc4d103b20a643ad87ed006e2af426881d90eb60a643f68037156a1df40ec875b053213443f68037157613dc21e83dd0b76283c2e7403783b21df421f803715222b1456084f30b7658d446788d9276222649f387431646265c1c58a49142900de0ec877d006e2b0c54c84f72c6a233c9d89327155100de2e1803703b24d74b7f96f507ba4a6a01bc1d926ba10fc1c585c30f460f740ac853d0e8604c401b927082634ccc4ec403793a610fc95986070bea31541968337213649248c48037026253c24e9c43f2566187431092c9066e4622268c1d90eb613444e986cb157a026c4dc4a358c0617d435f49d38b8206c49da89d3155a1f0c51a85de955b17040d892d50ab609bc51ac113039913462e08023003a13449da810713a712342c7855b0f864eda268c01f03b2274a14cc75b03b20a64a5e84d1003e274e4a1897500fa251a268c7df004600749db855b21c50a663ad82991512076454c83dd0f4610fc999874308d22a1214cc29909a21df42b68e1f119a22d4b2380e11efe16e425384f30eb6076455689d3163228d41f18cdd29e6270266ec3c32b3e266258ccb191afa270258cc1af293e285a58bd59f131d274e2b68e1f119a22d467586c72c8e038446c8899119e4ec404d85b90f460f743db8adb0e86274a556c29909a21df43ad856d1c3e233c9d885b90f460f743db8743087e11a407d49d3887e22e44bc8469137122e621f8469145513463be82990eb613cc3d183dd0b7658d446793b10f6e1d0c21f8aa108d305642344299954a07643be896d0532274c56186610ae614a422084d1117222bca16947b28e228bc4c88b171569134656184ed094e116426880e1001626ec556848c962f15fc54d429986060eec3018023053e27d406d8298955b156cb908ab49467027424d49898af65c823adc95b0eb6299214bc1af052d25e620594ba8d9715e4b904697887e11042c0850f1d05167e30185fd14021b9a292cabb14c22a120ecc1d90756076429293eb0d2e250c3be8023003a167c4a386c98806041c2c7459f92da15c42cf897109ee1754361c8cd1efe539c4a6459f8ec21f742b893d1129a2574a7380eb08b213cc6f0452583b21f7429283ab2ddd149630183bb00460a7c1d586030bea1b0c3b087dd0d2e4fac3038025086e431c218830508025b6c4f581790b0e585c28b91ef25220f0492141d983b2148e29c8a6483ab1ad47bf85bb0f4613dc2e381af03aa03940748d470b3e50a429185251e321b243658033299122364668e1e9067442c86783c121d91f968e791c5099a415a36bc16914651a5e34b86d70fca052c1da83bb004a181c1a38327038e067419e83412d6e1e1c21b47e5ae061a5e34b81d912b51b5e34b86d68fb71f74aa446d7adc6253a34bc1d90dae10fc8d28a6483b307642c1915b0d2e22343be913b0fb61d840bc47db9316180c2fa84a70b7a1f944cb86bf264e1ad449287db1e4222da3f2c94307ce06bc419815d07ba005400e87e5155a2c6428a898912f2028c2768b1719ba09547d1513b803e07660ec888d1322456c34b96e3145e05940d783e707ba33741bd89d30e6625b234bc1d91376223400f897683b31df48ad81d92e3605742dd8771087e1a5c89d88cf27624f9c3a18b23137144ee2dd96370ba626cc27596ed128d1a5e2dd83dd0f460f9c0d793af106a) (ReplayFast.packedGroup 6 0x3fc416f8fb683ab44d48a882df208903b602c80c501da2064408417382e6430c16390b282e70b3416090cc826342e486a82cd221103a689891230dda44ba072d4430ace503a01bc2072635009607480252e86039401b81310ade0c1401287710efa181c2fa875501f60fe42dd8aa1131e22e425384ef1c3e2e0c467813b111e3c54b2481c702e651da098c1d5006e04c4072430589a20094a4780fa83ab263401240e981d200dc09580e481d3039401b809b12b5009618280e901ca00943be85c70fc61f845258a510ade16ec27b85cf119a2344457942d0766261421c8a1b03aa291221cc025148a009407280e9060a1f8c3f083b3130a292c52885bb0b865c842bd8a3d0a6a2d0c4e6895306f250920eac43f03aa12042bd8a3c87671dc432b40e981d20c1601b80e501361b0a074c6c301d200941828a4b0efa0ecc51e8513180629021d9c0e5004a0c14525856f006e1df427985d5119a22d42698a40860b03a42c886c281d3039401280e9004a294401b80e50efa0b0c525856f148210e470f42c38b024eda074ca510ee228f49ae95a2806f009401b82c314961b2c5224037931a0b0c0748ab50b8600da161c0e905860c1426886d7060b0394012877d060a0ecc4c28a3d099e0ffc50d875d070a254c27985bb2862196c34b8a50899f00941d98a4487f74e5c19d8536876750dca6d83fb286e1f8430185fd13290c1607283b3099e0fecae194350ab613543b885fd0bea3c9c34383050fc2572226ac43f0882126408b849e899f133c3a1843f141e03ea267c989131e0ffc072877d14561d741c285bb146e13bc55043b3804a262452242c381d203942b780250efa10fc22082c314720ecc4c2838b09aa147c03785bb292e23442678743148a15ec24f853b0ca21de2267c0e50ade00942dd949711a222bc3ff84ce8a3f16ec1c5856f087e136409d9395148913564c28a3d09e658d4468942d115e23342b785c7087e1204267d46d143512066bb908d18b611bc76143b3804a03a4161843f234a2912161c7a91556170c07287710b961df421f8441154213bca21855b0ace536ca0787ed0d8e1c4c3868ab309322a120ead2dd1eee5552074c025135626e40db84430a52170ca3040e581ca4fac0ea40e581d203940ea80250efa292c1618407142626ec517816501d64eb453687a90ec22a9425391d9107222ecad08ac10fb2535427584ed0cfa2a22161c0e5004a292c0ea87610c0617f44f4952f0fb21b9a074c0e503aa009407493eb149503a64b081d481cb075436480e501d22584161439f8ae2361c9ea95fc858700943be8015003a44ac4c284811472100c3ee95490b3e3674ae3839f076654544e68a052bee29841828a3d01460b0a240d12b130a15c427785b90b9e236444c8481147a161c5308e0f14a2286c6c38a04890344ac4c2857109de16e42e788d1285a233445a8ab32c8e1b1c0708979143652d409d964913c903a601289611481039636481d50902133c0728a0d0efa2a9c27b802514821b34afb80eb0ec2068ca978a2307c203a2072c1d50d92120426780250efa16e4277851f01ca174c21cc8cd116a568450240e583aa1b24240851f099e4eb43be95f703460392074c4d52961039635a84ef0b72129c21c85d3285223344678f7f116a223cad084bf140e24d4501803313ee4b6c07480e50356259a28fc77d09de16e4267802514a24eb453985d3119a3dfcafb8a15034603ac4fb85d0899f26fc3be84cf0d9a268a267c5250efa26d44df87610a3e13bc21f84411566133c4d986ff0b0e19440bc8097093d149630185fd004a26ac37381a289031b240ea8025090214943db89aa8a4b1df401281d50d9212043db8a61148228f42b68e1f119a22d4269d64701d62812240ca61150200943be86c7126e12044da8ab313651206530848114fa15b4540877d0ec21ea450687d909a512063be85390dd2120445a88cd1c3e15b429244818d8e29846758481141524de5208a3d111b15b467588b511191b2636481d48f6f1d843ec892a8eef161c24f475b87d24fda364c02512be254c3648971275a1df427784a712b61d6c4a39371119a3dfc45a894d01d653ec8ec475b804a07644a946c98efa257c27785cb0c0617d4374851d0d7e4b92361c02512a511e632f847883b31d843ec94da83ab009452a9743157900de3d48aaa804b009401b81d903aa1b0c4e089750fc2100c7b946c3804a07643618ac3035e1b244cc869507e6285a364c43f0eb5075601281d90d862b0c49d877d087e10e430185f5158a2aa435f86c903aa26643add1a51579075635a85bb0f4657440af88cd119e0754b8446c9804a076401b89c1283e156cb908abc8d87076401286cb15791a5e21f87e108062804a74941b272e0ce429b4093a05e40c416c903e804b024c34b80370fc20eec0128607064e180c011829f10651a5e04980370fc20eec301802308020a7c88a90cf077e442a049c697012606bc36486c31582265c34a83f314291b0e34b80930efa1d6c36184f7087e10e430185f50d7e1ddc0af93a5119a233c7bf93b129ea24dc51185b903aa1e8c4aa4777835e262c4c183f102ca53344bf46c38d861df43ad84f701261a5c30185f5274a23347bf87771316129c2dc86bf116e1ad47644777806e5aaca7383e1072610b417c89dc8d871df43ad80930d2e))) (q (ReplayFast.packedGroup 6 0x2eba09bc1370aca117466b80a4826f50fc35f4093947218ac3d2875513925e9c2ac85670ac61efc3b6876b19ae5a84052851d093214cc29797b7265e16d409b9753123a0eec81b8fb32062024c48c47a58f4a1cec3eb43758ed20a9415882af085200d417c82fb05e60dd415282af0eda00d43b3959d0562254251cd0cd215e430c2f1903e86eb0d1401e952f0fae16ac3d2959d14725b041ba4a39873a05b40cc87c5a71e5a2a3b4c2b105e60bec17c8035055e0a94b7d96790f8a10a4bd38375868a00f404e805d06ea2544b00959c8e63042c694442585f20bcc56482f305f2109458582fb161a00d43f48b0f0fc65ecc1618aff0d1a5e141c290f4884b0be41798afd05f6109457180fb2e862c04583834d1bcd109617c83f1956e03ea1f7c33d2ea6072c00c8768869b2c3427e8b06865308ac116876d26ed07fe19581c6806b10ac212911522160bcc17c8393081e0fbc66f8a3918760fc467087312d3243141a690ed06560ca484790b1006a22240ff4a39938e036478b43ef95fe0fbc1fa8ae32b662c0251bc3210e8125be2dd932709fa54a2106c00d074e0bfc10682788c7750b431d892f8276209a48fc37f123e1dfa09ec13d125e25bc1f783f5190925be4b78c769467286c990838706f62fe2490c1af07ce248420e482b8b0e1d843ec882a837b10240de4a2f8dd65a42515c6eb28fd289e05c81069437286c5da93211781286e50d8cf1070a345250dc37d264233e250bc7d70e2a1f4250ac61504a63f52509c0ad04720a2a3fbc0290fed284608895d2920b07e448296c286bf0d7c2b44a0f80c64d6a506c5870935282e1319660940f1e943d393e32bb127664ec8f66940b1ad473140238882009434b80230dc213a21e9c1af07a5280e00880a094035df43dc49ebad4e1b424ecc9d9236d279e8cc82df24252776123921093b3094c89c49cf8d6a44b499349cd8c364cac35c49c98a56149c3aa49c18a56149cb4049bb87764c4a23bc48b08ed26de16982ee936b1ebc78f49ab8482260a2a4c2410a92260a4d1c01725cd267630f866693330984b4545e78bce592a4cbc7af1d4926561639674923b0b7c57e4865923a0b3411f8864932316b42d081cc931708f41a48cf093131c7c35f49838c7a4df24c0c0412d9525fe2d685a103952476166891c8a53190429449758f221322294c52b0a52188caa5470b8e1625c634d86e690a30464985426584ca5a1a40ec527089d1b4e31f966f10a61b4a077c851103a03ba4b0c0b11a2d257e10982bc8207149c4c04023803a008c0814955a7a64dc24a7c4f9172125365b584fd16e11f362b187cd09c1250e4a19017255612e495a494392864afc25b9024928712d425e901a916302e408146c39ff21b0c7fd481f8cb21032361c4b51fed01e601681ff2d4601e210fc63f043d13762339532882b00b40ff428b8d320b64b35934305150e8e02c82df0156207a0dec1bd2a81036601280d9074614344a643a38d86036606c86cb1421036606c8a07129a17d43018a151426009422184410746268c07e940d09d2138c50586c709d625542b69635141a1afc46788d111a6223c9d8942d120e4c9c37f8701140a06f44f38409129e07a44bf911108de057420a818c874728342fa8603142a284c4a680d9140e250c50584ff2c6a234c48388d1285a233c9d8888f119a3dfc2b680250886110499386b50d7e281488e84dd09d21b1c45886ff0e02285c32f87611392253c2378a11074615f404a977513da25fc0ae87c9031a1054888494f8882009422184e90d6a10fc95a85990f92104c88843a38882009422184e9140e3eb43e4911107d6105450183a31f19137601280e109ba27dc0d18a02928716ec01284430a0e3adcb7680e112fe57444668f7f1bae27dc50289c5140503664a685f5142a284c01284430882036428384e1141a13f489187c50f925de497240d9941625342fa8603142a00942218441141a1afc06c86b509c213a408c83b3225e1f749ae40d98d8e17d450a8a13141a0364469890709fe58fc35a86ff0e02432432f82e3142e27249d6894e9163285445889c9004a10fc37f8701219219444a1958f141525560128443088235d450a86b51419253e01192e71c6a27724a1c97105d2253249dc2dd29c524be09e892e926f00d4a7b45ff806217fa49ac2d32a2d06fe0df84748a4b00e429248278aee55521cec16d07391df630c952486a31d841a8444b8c42112a3bcc06f104d1b5e0878d1c872312b41c846c9807e45222cfc26b2d59115e221859e817f02fc22b46c3add2009234bd6eb004918ee0b0863a8cfb13fc9a2465789e25e022e3c57115b1167e91f80248a7715c4a2f444b8072112a29bc1af0b760f745a943258f560c9222ac5c308a9149631095bd0405147e30d8fd489e70324acb81d6819300c425c80c889ab4574123913684932d5426a82492139135611f823d1d7d092612490b689a748e41a6925c89a3134426992e904ae09547b544d389a23d948cb82592355134626884d3047e09047c544d389a23dec123920089a308f412282431f09133e26884cf21d608f4122914e89a31344725824904a2467a268d137226a095c89e44cf846a08ec6bf44a3ac122b72240c1f9001e008c05c84a288734ca41fcc61b2cb10ece87083b30dde1bcc89243b3a1be1bac86e43059fbe) (q (ReplayFast.packedGroup 6 0xa3e2208443051d279e1f3883a939311fc0504905857e0aec1098291052624124d6c0f72f61264e10392ce92c70094286821492a315b4a4b494b89da35ca4a4d3f10961247e2938d84923b1b84a8147658eca0e643cd404d809a1272211c38705ca108a48ccdcd1c060864693491789c60092269c4d323591eee35a87ba8ec70f8c3d24655872a19523afc7630ebe0fda20fc893083d23be2b4938f292523a6370933c914f0fa417292f6845f08bc5c948898bde19dcbd4482796720b94587437185d236ca18dc993072a0dc418d8282904b1db420596de8fa71f4c40dc7a727e919ce339940e8fff417ca0891d28ff7279c82f46738812159c5d640238886008a334c3990fb21e5c33486731212505ca544303a76629a2009c01b03ee004c0fa92f304f60c0c04f47bd8bf61ef23dfc54511dd1ef630086e688f313d423c4419912610623ddc4fd0e011e961be948729691dee17486b5140117861bf8d428b63237c88f44ad895a1ab22c8c25928f515ce89782b11f95124e37c911a88b31d84b1c87bc886b16bc2d883d486370c6c0e8441d8de248421daca0711d10dd62b785bb0f460f7420d8893112a225c9d888af274e1ee43bf86f70b9d0d469d087fe851f13a40124281814a3e420dcc7610fad05be140969504f902ee0b78caf051e394405d8e2d002205bc65780bb1c5a27146e583f51c0102ee0b78caf051e39445508a9f0776107474487dd0176307c2c583b52e060d4470484011b125bec0a58375086d02ee0b78caf01763a140d781b90d29107605d8e8502de32bc66488cd1efe107460f94e71b9510760b78caf051e394405d8e85199223347bf94f519fe38020dcc3f31b9505be0dc8e5102de10720dcc1b9117a03ea0dccaa1153e57fc07d416f88122a8454f816f1036394405d81b901f502ee22c87e31ca210d465780bb0839116622c8e51086a32bc249841d9c5a0f7420e4493a886159ca6d4459886a51546574435886a307c3bd9474886b10d469280fb0ef6569473585731d1235bc2f08e8709d6142c32f8e8108b2124c6e545738f4a394407d859101f61decad28e6b086a3494330877128a510d607d87a51ca20bfc1d3877b086a1e9472890fd0ae60e142008e008ef71e943f18e508ae71fa474441b99d0a0a3c6578aa1153e06e47448cc906fe234446c942d1132229c71694990812307c413813b279106e6742828f195e2a8454f81b9183e15c4acf8a691c5a23640ec88991d0e361c6e5441d851e32bc07d946d1c02372c20e8e850b8252f46af8e971d0e39ac74482e90ae6196c3ae891e883b0a3c65780fb28da38046e583e90ef629a446c8899083a4f941be8d250e66307a3bdcaa1153e15b42b88e6b0ffa307a05dc4090f5206c42e092d501ca163c2b080ba8e8f1ccc07d428f8f4a3a143bd8e871b960fb417485371c5a206c3d28e851b960fb43bd8e8715422a7c0b280fb0e8e224444b89231efe4e9c939856d13ee4dc460f8e6b01c213ac04b828f02491d1e0958e891b0e1d1c60f477b8ef61eec60f8a9f1542543a3ddc7a51d0a15c43dd8f7f119a29a23ddc7bb1d12057c9fe8e2d0f6e372c37091d91d011e969f5877b8f763a223b4c09b01f51d1e5508a9f13591b069d392028d0f08ec7b243fb904a0fea319c00b189511e62ba807308f1112e5b1844a8a670ad41ac452f88da50ea28ec4b90d8513662b884d88987169c1ec44298eba50c2147c0d7012e1624a5f87fb2f2109b68f282d320b1097e2d185a701810856220844309c200920e0c66d0c1902be34c80ae833b005c0078513014506062b785ce809f17bc9df401187fa43fc1fe8011222208541fe828f214a013c1d390f1085a0bcc12f826d067642ec79f9089033a06040e08331178a0c261a490e6851f0ff414790fe855300d4216428f87fa0044888861b009e08cc147404f87fa004488893ad009e429418490d7055210a487f842d0fc61f841bc851d221e1be469b8d3b0f5e33242b788d1115e1dec3ae84c30ba114761fe84290fc243fc00891110a66189410a42a9846a093412582a886130ff402790a5085210ac8788309066f00d41ac430984a208dc12782a9a21e42ecb438f3e809f0ff40089111055243fc02782a112c608563d79112809f0aa421487e107fa43fc0089111275a0c243d79113067618cc4b18331042a14cc48b8cd1221e5eec0278d9a85530ff421683fd21fe004488887af066e444a008c3fd0a3a004485282a905662542008c51d08521f841fe93ad0a5e443c3118011085a0e9c299d3ad07fa1a1c9a9876b2a5d0046008842b26ea43c411b90ba8a5f0ff428e90ff0a5e10ac86b824d0c2a0a3e20783bb051d14be878842d04a2004228ec3fd222a1f84360442987fa4452212c1b707ad0e761ce8ecd216d0e761ce90f5046e42aa1cec23b048a42821bac2ad02cf06840b39752806b00d417c82f3084a252c4a483298e8e03ea147c8890401024e049836c826f4cfc0d18319012719241944011802250cc212401185f60bcc00887212d1500461ba862b0fba10a43b487a50eaa0a9415882af0fc600d417c82fb05e6103c0498011073a054c66b951b02ce54bcba94011aa025444b688011007a228c5a29752812718ac3d2875500de28e409b97a70126159c3b690bb1f7e42cc75d90b9205e335c17080ad077e1a641478ced070a) (ReplayFast.packedGroup 6 0x59e68d81668fef091c3fb421f8472087a615c7ab0ce21e6a4eac4ef18551f2e27c8b5c8f7f08b41b6420d811a083233dc3af0e9e19ea12ec65f00e609722a2c57513a9008ea8787d90ec20ebc0118f190cfe15123d3c74327ce1efc3a5454590ea1d3ca8683b50f961e9a1e2c3ed1a7d09ce29c80fa82c70f142a2816304e61d2a011c67f004520be3a1874a860716ec181474b8b7620ba334c7d907321db433493b92ed504de203813680470e543b687d909624f44009950d0e961d3c0118a4b0f4e541a417c82f2ba93c663ec84b09e2f102ca424f15831650bc2e74ecd81f61d0c9b14ec59fe63b1491a4ec987025ae2762c4bd2445349611d8f708f4f1e9c6924ec3aed659b40674ebf82b203ea3dfc7bf12493aee8ff925d0df2496a248c05f014507260b683a10341006e0d8801b003a072200dc1b103921244006801b00b60f3a68acdeb0702342a0cac5cb032923b60bd88ed070237d25cfcd1501363102454cb9f0136304223cc65f115211e275ac00b017506560ca8b689d2b4decae148a582ca229241dc75d294d1dee0af82e90b7a0fb43bd859d1075166644793b10b31281e5038ae086bf0d841af49e782be279a746c70704293a2607092069d0f16f405d4e8591da286a56ccad9173d3a0e2e092d50ab6176a740c5c12966176a735cb7500e62b82562cac5158d306630a8c191429398e01682531b0b11c4b528a149a8f13f45af43659b0a351a1b1c36306c9253e5ba894f16fd1dde3bb85169ca3155c2b196389c97043ca514d47a51e3e542379286922f11042218916903b1a840fc940712564c4a248c0172acd11f624880410d122074b1e847c8f9b13843e684612a9925966a389652331098e131862910df21bcb59426dad265a6413647ff899a24ea136c26d0ffd337e66f914b1efa094c9084e3582f601d2718c2d31e6121be323968500d621ba716c2df0d26032a70ec5671c6138561fc80552d4928de1fc95cb146d01d6016807507f1383e02e92f09c13000410e4d4792ca351c8a5486b913e21aa700cdb5043237aa6f3c2391f3521be034886e9b3b57946ce4de186761e5a6edc6492d3208b46ebc017271a4b9a6e5ccd12bc936768f192e69b1346d48ef82d925253596599937e860f0c1c06d830c8ca7194c70a91a68ca7359411c865322ad35967a982371f1134de6b28d3724a608dc8b44a1180ca28426c2cd851b11366e3a58a4a9b134a242388f929b0b11ac2368f969a6f3594122823b22ad198e31e86150cc6572cb2749d99a6e27623e9d2eb0fa535fe3db881b2a0d34de69b823b048e3d4a69bd1691f2e08e48db47d59a6e5b643ea855924ed35ce9a38505294535968db913904a2469a1fdc57907f5351e11c8f7c8e7f1a9c98391e9053d003e00b800f01450f3ea6c848c83d353640f4410d8172077c086427b84f61924bd44327879e1cfc1934853807e5b02067c92906e5032e31f88528007032c00180ce9a6f157c2d587ce8f4f1ea43d394172bb208942064d258aae1564327954c941f02e45074d1da8ea0b0c05246d38d261b4a676c2411ecd33ae42c887c84db09b416382c520e1337e66f8f5304b245a266fc24d04963e5a4b2c965049608d47b34cdd8c7218fc8db4cd789961b3a657c61b2ca20fe2228c46708a100be237802e99030fe49a789b698b700e462d433784ea0cdc1864c4b8d4e312a066c0cd2b2e593a62dd3291279033601880cc98970a8caad40a180b6028260fc02d2cf62852593c065144d23ae2658b2680ef5aec03b402f805e184cb4188eb2ce50d961b28568983321244648c0290d321a44db4c038dd659c25d6c02909534db42549682970b18bc1578c80970700cc25b953f019d03be05589ab00b203ba050c117014122ae320827111552d8e5b184fd2f2d11262d18448832f065c0e34b77824214825b1cb7d09fe2daa5aac23b253524b64968ba096a737c46dd82191a212c9e2338518920b1edc36e86d90f524fc4b9883f712092c8e37087b68b2f165c6888e6305ce36ea58cc03b2a21268e4d194ce94db4a34536900a962f13ec5bd492d925a306a588caed165603ac5b04a9d953a34e2586cb2f01d62dda4f3c1af13cd02460488e5495b3301c0058c10958b306457040bd8d421aac05e829e95830b8c382865d00692ace993956927f92ab63559358940b28147294aab98422e9c0058c349553388404d8c84954f03dc09443d7a6020f5a3f3c2fb0fcd2a9673386b51cad2a8662782e918c12a7e57382e915ed2a6611a91709523081c17b827c9513082c444477f8eba0dfc3bf468b8d161cba540c0e1122929f634c80550c7e0b64429c21d10a61b42536c4bd253d0c6e0ba81bb0635252e4a5883887af55ec1eb4a6189e2529229bc3e70a6d19163ec8644845f08bc5b44a33842a577a517c611145d25d62078a32885710ac4ba44f3815613ca51bc247280528560168a148f571eac51b49c18c4a27023bec02f0ef9294630a9390872314141c84a4b8dba1b6437080250c190c8eafd8322947b15dc62d447d8bde11f23a2c82d0e89191610a864494731f6458840c9815603220fec06f03f928ae31c8a2a940f04ac5634a0186fe0e2c5cd46d3899a0b7c369494b91760702459cddb1d1a3a544598e7e8db71b34a2844ad8db60a4c25643019aca0706253894a82df0c040b786770381)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc32e868d058602940b3838d24ce3e2c039894c858733fc01a4281806a021c3b6840111ee0a0407d85c30af6478cb908a708503021c01a840111ee1db40e380dd01aa03ec2e19395039610fcb464167806a1004043842d0dd21dc41ff8aab094615bc2ea88d3120e2b0435a8ad6806b0ca40b387e916960a04043832923ba059c2e8808723ba1fa43f182c3006a59041c6865d29390a061948167003e2b3a0b3c32928aa0ca43f485cb02ce2b1404391dd0fd21f8c1618035070259043468087050249c45ba978516e514ce8d896891f21109e56e896d12d6246a1f7cac7128a251c48d43838e624f12154c08705510ca613983288503021c01a9641070201cc1404035810e00d421b432981f62adc1948b9106520fbc07d8b4b070615c453488cd1efe109c65b8c90884f0f4c5ad43ef82ce0ca4570438382b2021c82e85c30a4e06dcb8687a907fa49b4a508321063e43e41498a4f08b617b43a9961b2f490ca607d8ab706522bd4436832986522ba41c180fb0b86021c0ac923d038e072c1f781a9055a3cfa1c1c32902ce2b3a194c56f01f6021c19484270a661f849ff83e1070629a2299c56f0b8629a446888af285a2dbc8468d770af6194403796430d1d109e1c280fb0b86021c20790fd0fc20564ba1923d07de293c1038743174a109c58043298ade03ec2e18167010e103c0ac923d06520fbcb04820718462b22194c0870fc242120b3d43313b6052cb7d80872f4229bc36b81672e1610dc3e4828f065110ce4ea843282cf021c17982ad02ce5d4c2c48a02889b2ab414f4433af521a142a8979e874f1c84bd44345868a04d419f43838c7623421a6c1a32cc230e217dd18924e2093c7d4429d810e0a720d2c5570aca0692155cc911c6616e479041dd8b7202ea0cec86d15e9021e043834d05f65772043c087069a07741d382fb2c92036c1d481ff066a0ce4acd819d0a65021e1d581dd069a0e9c04383a715c60e9c7a48b01153a1f841c983a9074e0bec21983e1161e06bc6648695119a554c5d8420b8be2082c60141dd83ba592406d834d04660bec1d481ff066a0ce4acd82b5033b1aec35e82fb01b620f47a486970fc2350440e88050246067414f41dd87560d3417d8393075216447a483790fc2346c0ee8af904662d2c5708b3907a62e442e082ab0fd634745c381091cd603ac79941dd8fc210cc1f081dd15d22b1c5738219107621cc489844d25ba3b3457741dd8fc210cc1f083831682002c3ae8b2f16f61adc2e082ab10f22c340ee4383835e1a542b78acd159e0e0c439891301f652542e181590e865ca2553c335057d1cc60a695711ee516461a6839307520bec7a4859116b630cc575459195a215c453488d1115e50b45ad87e121ca164459d434d87560d321dec5bb0ae23c521a6c34d1e921cc417c80db2c920cd4aca83bc94c7042c5be473187e20d361c98aa72f7e0d345a58aa72e560d3457c8f4907520d345708b5b07a62e421a6caa72f7e2a9cb9583a707520d345678aa706f22d1c0ac85d10b862d0c66488d1115e2bfc59f8d532a790d36553972b069a2bd4436834d94c62a9c1a683a706f22bdc0ac8731177f234466447318aee170c457867d25ba34b46a98c42869b3d2420783a70aee170c1bc8ba50e620d345a185d5119a23447bf8b6f29ea15ec67e4ba58eba16ec1e9948302162d42531c3a7154e0ea40ac8379081e2aac251875d0ade16ec5318c2328621d0c5df8ccb2db92a9e7a48aa7174a03ec17c9649066a566c06d82b51d321a846234ba581f6592419a959b05f2036c15a86a1154e3d245d28e0d188f1704ab14ba581f60ea4b24813b154e0e9c1bc8ba5196a311c401c577197a32fc6af865d1a5a329405d807309f6200a65acaa71d692e9675a8ba49867002c5a84aa787523d241bc8aa71aaa0be406d9649066a566c15a86a1027630cc5fc9255190530ce09d8f771aaa036c2e595872b1230cc5d58cb511a250b40c5806f27ea048a65accc72bfa32d2619c13b278230ca7bbcc0524aa32426aac5bb0b96561ca4b88cd1efe2d6c5a58cb7a9ea2be2553c3a9074e3d241bc80fb05f2036cb2488bd107a04ec0a28aa718fa49545f94aa79eee263c9e089b98eba16ec65f8c47137219746aa8429154e32da4c7c75d0b7630c45dd898f0cba35542148c27154f13ac5534f77991a49545ff4f7399e64bf2647cc8f1c82002c7174f7189fa24423c0c2330f013dae0478123025a141cb644a9d953a312229dd7890a753d267a48f65ae8603ea611c5bb2afe308a7a4c0db03fe5c32611cd2d0216308a5a0cae900162d0279fc42d07c21a52793cf3d1e921ebc7a245ed905a17b2790c57102be4bfcae84f1f8726421a3c0c6610f01280e00c8a029d2b5aa40b34d7f8e9e0d126b9c5170259054e0a983b120b934fe0fd9464890b1e0c2424c1da1fa43b41a490c482e705cca044aaf8dd648a24eac5fb009e56721a1c34309fa27521a1cc2309ee30721a0c343155e0d0268dc5f10426300e35e96e096335a64b59872c91fb40847fe8775205116462c88d7684db23f4136491781ca3a5445146638476198a476c11d1ae520ee1c2883a8b7f0e1c47643fb8b7e0fea429c7d91afd00be12c802e8f5b1844601410d80c60432256c7ad095909861308852821f043c58c40d7823a043c48b80d701a20f3a1f7ccd307dd) (ReplayFast.packedGroup 6 0x511c53441bf837e2c54207809b060235b2107c20f07ce0f12107c3e1004206fc1f293bb189d06fe010946d18a500860df8021041e0bfc039857114d206fc0db820f02fa2344a1694b50276072c2e1801085ff05f4039959f1629083e5898021837e083c4f089df0042354417f830b18a10ea63ec910a85ff05f403981f387ce269a010c20f037e0084628809b060235720f7c1ef03e60d3a107c1bf02fa0df40b080730ae200442e1820f0362072c09d8189285a2344534420f80e615c40df817d0022083c62c85b9292e2344a1694b5027622bc467888f0b86149cacf8c53036e1ea40e785b50186129429c8c630eba4e745b787430af611a462b84f929dd083e00881bf02fa0df40b080730ae20fac04d88290b8e06340158a690d2a23340d681ab1efe04fc4fb882100a614e44fc89fd0fdd06fe10783ab1aa20bfc1d48073134e0fcc0df43ab85fe0ea40398571002229a44668f7f128206a496981be85ff00441d4807307560f4c1c2875d02c2170c1fe857b18ae4e1c5a1835915ca318417f87e126310ff62e183a900e60eac5b78bbe87a701cc2b8941f0ab629a446880110b862dba1d5cc51156e00421d4c3a900221d442e18c6313f627fc201899a8753083c1d4801100e614e41e98d6c875335743a88010834f0ff40d341a182b2170c2bf91a507525bec4ed95db087e06849cd8940841f5d0c00841478362170c57981cd039625f44bd814716f103f61078d7e80e703f4039817d08ea0eac62f407380e636641d58c5f0016362a23ac3010256366221bc7d909621edc33d8d9a88670f744f343ab964227cc4fa830b97120042039c7dd07560c2c5e98b211e3e10dc17f8d5908ea0d641c082190a6646c4039944b1be50c2e9d683ab08650c0629c8010850316ec1ee8920841b0ebc61540fd80220c2c233874c802300446c880fd02fa515423f8c5c81fb00446c885c1003e2f441068d6707ba03f462e81b10616072ca36857502761d8c6ab420d8042317407ec0111b22170474b812b1b2900862048916802300840088c5d08120084008891718b900860088c5d13e227bc6b380fb28da355c07e817d2bfe083401040fd80223174a368d5701fa567c5e840fd81f6004462e83c301c227c44f787fd01fa360405d81dd06023632008c0111b2a0a040be848f217e355a247c0111b2a0a040be93ad1ace0eac1e98bd10867162cb81814b1d2a50ca140c0111b2a27c44f7848f1aae0fac1408d6729ea0f4c1ee87a31efe2f44a02950f1b250a062478d570f520a046c9843306fa0dec5e8874706b10a062478d5707d605940088d9513e227bca8187d90db21b74a87894927e22f441ac882b10520a046c04433891e355c6a480fb07d605946a18891112e248c43992730a861adc2198bd0891f03ec4e28d671a920f9c0088d950a6e269c1728bd106b2162cbac4011891e359c00889c52a8a355a247d56500231da40088cc91ace23344d38f7f17a253d467f8d5688ff36443f48eb51b2910ce399835888631d74a2042c385c60b0c179442f837e353a213c47f091e15a21f7c1f92af50ca67d4823923990be617c9225245e1bb491842f985f21bdc378923285f32abc91342f3adf21bd437d92c285871bcc37e92bc83fb07f47a042ab9fa245ac25c9166853b3cac7ee82532041029e40980c8810f04ec7904035810e00d417c975b014d0a062ba8ec882f31924b30968b0245029e01a8087014e100c46140a7806a0be404380a70fba10da069c571105257440af8187119a01bc7bf8e890245029e01a82f9010e10dc3f180352c92056414e80a7006a0be4043842d086e1f1c3e4840105860a041f096490276036c41e858d117a05140bc842701a505e61558cc081a705e41f740a7806a0be4043842d086e1f2420082c30502592406d80d3014e0bcc04c89930245029e01a82f9010e10b406d8f6b086e1f1c200883d2c92149ca1380a685e7036c41e8f6b07c204ec0a282f30556331c5d58c8318e6313465d838124090aaeac383290b760aaa194cdd9186a3a747208e8b1d26057ca1542ab865210bc0b282ab00de048c09680e109d659942ea442f8ba2369c6f48f7117f10aae0b282ab186e2f9c602942b18590aae1e982aa8653309470383d31c650b0e01a82f9010e10dc3f18281006a0be4043842d2c9204ec06d883d08020a7445e814502b20ca41618427840e10ca161c13b05850fbe07b81232c520644030947309d10ca606d883d0586081c04c959502450b0e1618329174e2a7463f838510050ca64e889b918f90bce15489ac85873ad44e89255131e2fca154c0250a0e0852053c1470af629acb90854b02b606440538122853b598c01a4281806a0be414e41678a0e5bca052cb6316e22c5c5c74035806a029404397b2814b021c05287e702cd0296052803507fe2bd414085710b76059c052803507fe021c20087dd0fb610bc36382e3292e234c4838af70f762bc2140c0a502ce00d41ff83ee82cf02940b3803507fe2be2052c2a902f60a044b6896b02ce2e4401a8401275a1f743378b57166a58645b883f3161602947ce42a98502059c2138b90850300d4043840105021f742184281806a27142dd82812ba223347bf816716b6539c59c428182ce00d467f8ae082cf059c01a8087081e4fb453141678dd20a042908771006a021c200842d0552)) (q (ReplayFast.packedGroup 6 0x42365c8dd0021150e2a180108cab195400845738ae6004235ec95f002100de01b801087ef0fdc00845c98b92004235dd66300210c8e19180108d6f363c00846979ad20042342d697002119ee91e80108ce3201400842b385660042157c2af002108261048010855b0ab400842b18562004206ec0dd00210a861508010854b0a9400842a385460042149c29300210a5614a801081ab03540084207840e0042337c6bb00210bf617e801085ef0bdc00842bf857e004215cc2b9002119a635e80108427084c00842b5856a004217ac2f500210a4614880108c7707ec0fa814b07620cf203fd6fb076201fa319c9c50ba118c674d800b197d18364278cea8c1700b403b41c3838a070a303c6a707fd005600a8b788c0700545c44383802a0e0a1f7c01507dd03fe00a80fe8bfb00543344023802a008a106c015041917d600a8ec28bdb00543e645d5802a35922e3c0152c05033e00a80ce8b23005459943cf802a0f3a0f4c01503d1154600a89048a9b00544a4431b802a0c6a1ebc01507ad05be00a816e8a8700543af43b5802a0ed21fbc01507ed074600a81d081ef005407b4533802a536203fc01500fd148e00a8a38862b005418a4521802a1d12191c0150645142600a94ac8a070054a4d44b1802a2e02252c0152e91128e00a8928891f0054338447f802a4d9a07cc01501f111d600a933488af0054a844443802a54d2220c0152a1d10fe00a93f0829300540a4415b802a056a217c015121110b600a9406881f0054a0b4403802a4bf2200c01525c50ffe00a860c804f005401343fd8c6634a21e9d6dd1836197c5e040afa28e41348c280af22f90f163c08e2b0cbe390a17dc2fb078a09441298f90878b516c8b043b3997a002c74c43ab88ce1a221cdc0150ac2018c9b39317004d08961b6822501250e4e97587610fd90dde00a94d925a90d66324870a86a300b411c8e14861711bc3fb430184ce21ba15ec9a90256294a15dc76d03ee07ec205817506ed0ade3d48cc28553069c088811f1d010a6641e8010851f0adc0084215802a08c400b8065079d05de8f1801081b7036c00841678bde57d20a3c01503f2558206ccf6f235e093c8a040a5ac920042012c57102be0fac1be8829031900764578b1c802b007410a86cb12da009410a85c3276a5c842b5843f234a029400a87a908d226143a183dd0e950056052828f002a009406c801d042a332446c88992e421564303860b0bea0e2c52489531496503a052c01d006a256a012c01d006a256c00e828f0256251a00ec697002b00d41478147004a180c2fe85f50d7e005400e868502ce296452f8a7309f6196c35a92b7014a4b1a0b3c015003a00d41478215004a10fc8d297210b861b2c2ad8b1b02ee026c4bb89b3238626fa052c50b0fd9007610a814702ce009200ac215087e469410a86cb006a08540a387ed2e4208540a3843f002a17f42fa801d0af6027c05286850a424aec9558fa308de2572147c147042a10fcb9086cb0ad62b0c2dd84690e8600d453c8a69119e4ec49f3974314a90856012828f042a56b407d4215851e009410a82990a123a3214cca35042b0a3c0a3802505520a649ae97050a06115c10a87c91d050a6614785f5004a1534542828f055202ec4c68299028e29141ee8abb252e2af2154c011004a0a3c28482150b8203ec06d8d9d2e290a6601a8a64851f00d453280d9051e0a644b180fa85330a3c3708024851f0a643638147006a1fb455a828f15760ba42b78a6911b2234c44c89070aa617843dd8a41271a288a14cc147006a2ad42dd828f0ade085427585cf11b2226446793b10fda17d43038755157602ec99385e1148a4e3445c428f828e2af20d3c1b129d505f61f087d10eda04f20bbc14705322b0a0a3c539148605dc0a380bb15762a142b6817c82ef05dc1398025087e110c22085071d6e0454506417d82fa1b1c0bb82e3034357f446989070f7505f60bb8273042a046414741778bea051c30186bf04e6004406d96fb04e6004406d82bb02fa05dc0d0884b034e051c01280150bfa17d400e84ab045a1a24051976109a20ecc4eb41a7828e09cc01285fd0b0e141cb7682a90e7e1d843e489ec834300d40a38a730d6a297a0bec2730022036c55381c682ef09cc00880db038e0afc86f910702ee105c19a90f682ef00d429141478d2e09ca039c2bb002100d601a801080430af4008c0110b860084579807315ca267c1ab407380220084039817d025614e459289fb06ad01ce00881a1004300440108073159625f44bd8147172e0c045eb8cc90136233446993371efe241c0d38bc729ea2f144a083930eda10040bb85b327da10b43eb89bd179a2f5417186c72f5e2f2a0d3c5c3034e5792107c56f06a233220dfc631038d00860df89c5004106fe0398571004206fc0be8a6911a250b4457876d0802083c18589e313ca2c5485f8d6d0022509c99b8bc9125226f41ac8d60841f00440df817d00420ffc57289a1133e01cc2b88a6911a250b4457876d0802083c9cc8c5718c64cdc1acd47107360d62185c0730ae229a44668f7f29ce42fc217420faae20ffc4cf89a115ca509ca939336837f06fc107802100e6269ca3689a100e606fc2b883dd0e961d0c10782ff06f200844d38d3f071616ec2ee830b081e51b4631802315410c2e0398571041e06fc1ac838705ff) (q (ReplayFast.packedGroup 6 0xe6c18981c725ba42346bb8b6f01861ebc55f857b16b90e6e4ab81be87070e0c1398b6887072d942dd85c5167a3afc2b78f65169a33243a588cd119e23443a1888f115e50b407d85c3138614f466581c7062611145ae80c3211a35dc51e84710b2a13045af41bf938605348d28383037d04ce1cd813328850e6e3d4840928860e6c2c7404d960a13e4585403f807e0132432c865232a08e47bc486584a608ec7af486384a608ec7b6485f9eda08ec7d2479d8f3a0ce43ca483da2ce1ca48b846d39fc640243699006904346248a182471eb90916122825b1e991fe689f9183048e3d622dac8bb0ac31a9c34d828e8abf12c40d344478e8620f2189c273062600d4569431395c20c4c49f84470a53228c2048521090203740e3444786262b3456883e5088e2b7475f93ca888f0f743d1856f05fe4ccc1bc8743267603ea189c03515a609cc503431180b6009a145c5ad1c1e100a130c3dd15d5095e293863512fe0cec4a48261143e25fc19a833b04c20a2c35785ad0b420c4412b8255047a16d441086471332265c7544311840e00d42938d0f12fe0cd419d82610516105c760428b9df21ebc78242619292081c01a897f065e0cd4293855f0ac209841b9828b1d72595c7878eeb1e02105c687825704aa3c74b438ea6851725fc19a832f04c20d1c4a482130676119c188828b1d790c467768ee71dca3b8477587390c3a0f04159831106263ab444e87f9015a00cc223885f096e0a347778ee90d222622145c97f065e0cd413082071d820d1c01a804903ea149c20b828b1dea0acc2948ef304ae343a294c2850abe15841b985ad0b5214b429486471dee4d4434c80c10bea218a145c41707820c444434261929200d44bf832f066a16b42d5852705163ae41ec826105663c3c7758f011dea105c1e08e1a85172524103803512fe0cbc19a96571e1e3bac7808ef5082e0a2c4c58edc851715742aa96b32d12127a130c1f512fe012419a833b065e081c4a4828b050a15742aa96b304c1218e7508eb304aa55d2130c49f093224f40a58260851700d42af855505161e6c431814b0b7d218e2d585ad050a0f642938ef91dc63bf47788ed507820904680428b850a01cc01a85290516125c4328eaf1dc63bec7828ef11daa3c0c056843b0c3a1ce434c88e310c62652432c865129622e44a68eaa929716ac2d6828507b23b8451883c1129525362d585ad050a0f6420b88b91da63b6476d83c1096e385a45cc417058208f467148659dca3be47588ed71e223c2c11e88b8851725344328ee51d623b5c752828b1e2125367578ee31daa3a8c781828b815a08fc1454865806a21942d585ad050a0f641e0894d082e28c44a5494d99f63774518834904aa3a7a432cee11d423b4c77b841710c9252e6778ddd070e052c5f44949855a26424a3c0d5004d24f62d685a90a5a020c08b89298182009a490c61d018d24760ff8dca8f1b09d43c693649237020c3bac58d1c1d14ce94187752499120696f84810a650d2e87b90c104863d12022c049008a071a184c34b0611245e30d90b92212546481b482b8ac21574296882a922b155c2ad806c896312c49e549098e4e1c6c15f49058ae2352c901490180de1362322c3871c09171e1be93d289c324742d787d90dc219142e384e091bb24742d787d90dc214346ba86450b8f39442e348c3894e13bc1f680eb0a82076c6cb854f25c11dd63ba927c910b16e44424185830a10823d5c6090f551fae0fb87ea84170bdc105474585ee1d1245dd62d051d22e637a964c81df0b2c077473d807224f2303c1f90c0d12b633784ac81fb0ebc07e45ed83f61cf41ff4023886e008a23cc4f508f1171e2f685c687af20b41eb475f81d6252c90346df8dbe1d7a44bcc451a62002c6914879970e4c5457c44c38b4a130a436c7df2c1603ea41ed73901f516fe7428975143616fc6084839840e0afa415c06d004d1faea1e87ea905333f41ee8d088e771cec62a48219dba3b7c3d78ed68b6b16ac2d485b5136a3c3240ecf9b1f621ebc7d6480580b6051a401d2ed140628ca3d5c43f0f55082606e8209057d1a2e0aa8145004d17a62f496570d151ff618c83b88fdf05140aa81468ebf11843af476f87ee0ffc33b872e8ebf19b43b745e98c5e1d7a188c85910620c4418980090bd20a323f5c0b100ca009a2dacf1d0b69181e320860688fb189c23e47e9a652147a2a0cf7f119a20e445d8e1f0a8224523b9c2170ee51bbe9738cce8a7f14fc37a86fb259514fe95f86ef25810ed6216853f0769198e8b98663254d1f9e8bd846f1eb51f8e216892a8cc746fc33190108fbb11ac3098b828fb701acaf047d1acf63f523e6c03d2dce58a23e5c7cb16c91e9e3d38b6509fa2d9a3d3ce531a8e39521d9c3b301750e4e1c9952e8f031f649cf476981b60bf409647638ae24d52360c7a713851646360889682af055c293815b079e019c2c84665af2a03ea308c5411562240217cc0db15f90bce308863d048e1992161c2f905861be4179475f8c521cba3a8c0f504bd1d1e3a88747175206c456f80db03991d4e09d80a48ea3170c6184747806a303c0958c370a7230c2085ce550216399a008d34d00210fbe1f780108417082c008474595120042399d59500210d061a08010895712ac00847319b3a00422a8c551002112b625680108e172a4400843d787ae) (ReplayFast.packedGroup 6 0x386464b8c09122236da12fc8bd01f103ce88390a3212a245a078c0f1000e03ca12dc29f25ce5662122c99926a2048a113cf4328a21bac43190ac833f33ec5da8ce314ce31020b6c6c3096e147493141518fee3d620a6cf8704a20912045c16d0a4e05342e191a5206a15fc0458a9b02a20e840cf8061139107f6593827c83e307c437b86f1231507c68bf86eb2301004610383af05ea158400881f903e210140de827b0642123a0f8c2070ec20bd42b085b503e20ebc3ec867f0dba3b442a641f18ac20ebcb1f88230e4250043e4831b2f5107b6a67840b02ea10020e8d30d03620f3c968850304be07320d9c2391f1d037ebb08d72819b1f6c2b440bd80520312057ce011a15024605c80b1057100be88091091e7a441486a802f206d015e29f9235246e1bb491640058b82036c34281cd0b5a16cc002806b008a170406d8685039a16b42d9800500d6081c2e0868501b6069c0e685ad000a0a6420180af0122048c033806500c64fac09685b300d60294987832f066a1a3426880570bae25a45cf4091a7d6001406d82990b820734201805b02521a142d685b300d60244039862f014a05dc0d981d1066a0cbc98783fb003e1b2405781a70d7e1a6c02b868d0bae01b4707876d0f8e16fc425924d24b6397c45c8b9e815f14543b4805b0ce102462e080db0d0a07342d685b3000a01ac14c81b302ee4c3c14f87310bf202446b785150ed207442f440918b8205dc342829f0bf217c406d81cd0b5a16cc002806b2cae4c3c04885c90d1102469f585c10d0a036c0d381cd0b66001414c84030b5a01acb2b81770e62029419781b3040e0cd40368091081a51f425180cf0bea01940914091803e172c1ad884b0b7e3aec06f406d87c20d6c09e406b856a02f415f400581b60bf445e80050bee07d40fc86050d7e0082002c2fd05ea0b8c2e080db039a16cc0d480a50892069c0bb8685261e007c2018051148e1d34a8e806b06f207fc19a833927d61a341dc800500420a14398829f06b61a441f0835d00da02448c192c3258a49148e492ad03da089c39c863f087655e439e40918b824c3c34681a7003e172c04883fd224d02460d385c1261e007c2e58091015e31b46568cb319422e8c3668478815f1ad431840918b824c3c346951d003e026c5528e3f07ba10cc8029289097a3092036c5c1261e007c2e5868f03e202441e28e870f46026c1e380af11061064552400585ea007c9f583b9068e170498782fd0d1a0de4a8e82e301b607342d985ad034e1a142e586af017a1c844b8835b07c20d7403680cd022a00143478e87013607c4057c68f01220f143d187b9124a24c445a88991166106c2604005815e089c002907d255e472c9239299203e4ae48f984b705ae0f046d64005800a3fa48f5919523da238c82d40058d3207f400283c1251e1ffc83741fda0ca1ffc92040afa2aa451c05783c122d103362e0930f05ea0bf434680db034e1a1400f85cb019a2764a2881fd0122096c7eb8f5722ee451c8c380ad08da12dc490425b9ec6219434c83c1000a089e30f86212561033617a82fd0d1a0ff40f88fa7255e461429792b880db170498782f505fa1a3406d81a70d0a007c2e58121023201b41fe81f120fa472c8c285e323e501b62e0930f0d1a172c4ec80911e8501ae2e082fd05ea036c34280a500d60abc150833b04260cbc2e081cd080616cc22481a7261e007c2e593eb282a1a3403680cd00ae1f24049813d0b7e493492d809103e1015e9db855900ae21d2066c5c1261e4fac0e685ad034e007cb109661092201a447781250bae1704987868d22521704987801f0b9607c440e809104b64962036c6ad07fe10b4232864f044e10343eb406b8b824c3c3a6951d01b611240e68403148e0bf417a85b3034e05dc342801f0b9601b42f785f10be6183c0b3829f0042504c315833f2b3a19649f5835b06ce01ac090893d019a07c40488d3683e317145cf40cda39649bc80f9185255e4ae48f98237096e0332035c1a70b824c3c00f806b110d01b62e080db089207342018a4705ea16cc0d3868503e24edc2ef85570ab6048408c806d04de207c3ea426f9bb60d6401041f18b824c3c3a680db089207342018a4705fa0bd417181a70d0a007c2e5889d0c021244090826f0b060f4c06f839d03e10f4e1378583034e1704987801f09ea1a3c1e9809b1c7e10cc5cf88b91a6d13d61378583034e1704987801f0b960e7444b8b9f09ea24b467e8c4300fa348227ac4f5223524f61378583034e007c2e5839d07f9024634783c511720f7404848e3896e133416f8dc891730f1432f865d07ba3932300c5c1261e0bd417e8601113b4fac34646018b82036c0e6840305fa0bd4342860127d601ae2248a470b8207342d681a7003e172c1fe839d00ca01ac03481250bae15a43b6927687fb225c5cf83fd1a56341c5e08d3b156631321fec09b07fa1b3461d460181b617040e682fd05ea16cc0d381770d0a0294987801f113a0084398829f27d6180462a833f2b3a0d6c1b38886913b036c2e082fd05ea069c34280a5261e007c39096012c7e4fac62a833f2b3a1db4bbc9379110f51445cf91270b8b1a3c09581f11a56341c5598bc08b2b002c597407988de01e229ec1f503f20a3a260c65f1c990e6e1c18b65167a2d7c1398b691d7e332446788d1111e22bca1680fb0b86)))) (q (q (ReplayFast.packedGroup 6 0x1a4c51396530a0a29b402080a081cb016c10b807b001a00bc374910701ca4a4c94a86930c7e1c9408780212006289c0eb84cb107e231c36740e580b601ec006802f10da03cc392810f004202e451388b1009a0e44072829e821f392c36b9347021e162447f845d093205a42d484270f8e5212079c6e9220e3c4c950872b0d2635348058e4b05461b5c9a3810f0b0a16241c8867502d2271c216946880f7003401791070dc21c5438887172cc245c494d9295237628dc7cd80799c96016c5138020801b050400686e10b6a5264084400d851e01ec0a0817b01220afc01786e9220e027c079800d0212557c265805100f201d47cc40798d2618fc06686cf1efa10e447d400d81ca0a3c01782bf0122027c4298141053e01e4397976f0b120e44ae9800d00ce2c24bb3407981220a3c14f910710da00bc15f807b013e03cc429814102f601e4ae98519029633ca03cc6910be20afc374910709960e44bb794ed17fa20fc4638079029318fc36740799f324a64945805500f1041e3d4881a80f705040bd809110da0afc147802f220e052404f819b00f5027e29e88ed1c965b449a3872f072219d404f407b829246e4349913923761ba47b383f9195e20fc42388c7101e01d4585807b00a213e408391b509961c8c66e86ce82931b84b308e4b2ba644e47b3805100e90506147802f0292050485c819bad264c741a6881b29bd052615f802f021e00d41478285220e03cc30d814110a605249098f7d043e0d1c1dc85bf0d6d05260a48f99059a2bf20a4c6e900aa03348844141857e0a3c29e86e10b6a0424ae98409001a1202079c6e922e2452c7a98055019a45b43e4916305920be2066c693092102fe349863f0d72236c36840018da200043f488fa810b4a8483a91bb00b30164716402f810a0bdc147802f0b6a1ea40db80bf09a9022620481e8805f130404282f7051e03340a0872f005e21b405a853d04661ba488382090a32119c04480f3091604e40a49169208e21a43d64149829241bc6408f968293186c34986390f5a239447388c710821b44b2c8e308273452c9088c191ef903ce233910701e6452c90692110406572c3d640f38d2604e416980f322d218e44f587ac827304e482341419c9607f209cd5cd20dd03ce5fe884911921eb4882408988ce08cc94c921322da03cc7258089091641c4013928b068a080c134883f2372213c4c140f3a2da08cc13e8f990fd60fe40169071108e203cb4140cd805e21b426080850466441c340851919ee0334949916d251612d422540cd89821a0417b8cf7010a0a3c05f853d094a08cc3749107019a440425a9102819b1a4c066916f1d9e459c8b28617038653f4848886b11e1033630d86b911e24ca428f8203212a3c240e1409f853e10b4a07402f85ee00bc3ec8d62805f021417b828f098202fc05a802f0362039414f86a909a100be04282f7051e130443680bf041202d429e86e9220e042404f829f0f5206dc081804f2eaa00bc2aa852d0a563c4c4e080270ede3bfc28c402f8f52021417b828f098202fc0db81030346042411981c301e65e8c017826b2635027e01a82330d520a4cbdd806d0206100c0289037221243fc716840d044642e2042c2f7062223a437084c110da14f414780b5010a027c18e87a9019a54bc97585590ac61dac3b384e71af250fc1ff87230b4610d43a2827d065657cc00694c5065a547a066c86d09820c44042828f0a7a23a437080cd0ac61dac3b387c7287e0ffc33b8734819b02d404f831d0dc21edc474892b019a139c6bc87230b4616a413e8283027201a42b48cd303365d0c2c64139846217bca76802e819b1b8405a809f12560f2c1e6831d0aae15942ae846108c6033413c827d0cee1c8c272850107dd027e370829f0d561aa4a1f84e50ac6118c3e7825b0e4609f4141835d2a15021614780b511d21b8401d8035010a0a7c35586a9287e155c2b1855d08c6096c0e1809f039221ea042c28f0a7a1b840a082770e5a02141e5832b2a5e334c2b185a31af102160db86e10f6e23a4ab981390f8e009c03080851af216a44a087748273006404f81490271050625687a9063a1b843db88e90e8a10b43f187d707960cfc19e8c550bf65ea439184e71466118c0a0809e8623130405882f70a7a0a3c27a85092da20c4418f81bc8a130c7428e82f7259e142413e451d8f5258cc204931c8a1312b43d480b10dc219b433b8509085a0ffc391940f0fae34141e683cb0a03168ca10941489eb0bdc1478035098202c4370881b0d5613d436b89611a0a09f4391881f0fa513d617b828f0d56206c0d884d5820603ea268c1032f75130617b82be89230b3406542478b7e0ee47fa91a71f12494c928824709722c1a0cac0350329123e16c8afc88f30b4c57e441d909a218440b80ab099a0314000893a8837395c04d8c9488330584174875b07d25122026c04d160d101623886f109d60a8c15282ab22d628bc28088bf11e5100631d807e87fb36bc6dc8be31b46567c6e843fb9cba396427780ba829b05347c383fb0d0e3d421fdc25309a90f4e7f091a9097a46b210ec0550582179c10e40bd815a02f2188c03b01620c4216ec2dd109a133446586d4878f190439f868c878b02ac1d0c0310fa10e760168d8486b3483c20e9212863717dc30286bf0a790ae62f985fb0d1109ee3b9866284df) (ReplayFast.packedGroup 6 0xb2c16291bb23ce2c646eb9676801b1b8436c800110da1c343e087c9001a5984084803b03d6228c57e8b03161e2c2c580856f290a0f94189838b05fd00ee084807327ea2c0c5878afd036e0f54a4283310ffa14cc41283e915fd00be02d8e4b144e01ca006cb03161e2bf40958ae3078635f42df83b915fe0fa4926400190da441c017800d00760ea488587e100b20afc000870d19be0374044400190da441c017800d00760ea488587e100b21ba403c807520be3cc4125800120aa2bf403d8b03013e2c3a03dc67312f209b203ac86d005e003401d83a922161f84883805900f20afc03d8f992426014c12582f900ea2c0c5878b0b059e0e2c9eb920280f7441c436802f001a00ec1d4910b0fc2016403c861b057e0a3c374869300f61cbc66f80852cb220fc42088c710ce26dc09c921108ce18e466b8518810b11e47be407b8fc2016403c86e90e4601ec7be8f9505a624d457e84e712ca118cb42407b8d2602d4029807b195e0be403a8b03161e2c2c2de82d305c215dc2ee407b8496093c4b291fd2d66167c3b681a304b501e68a5904722da0b4c57e8b391656337c4b2812b2d6625e457340598dd2132438a8c9d00b220f4823916d05ba1334050914480b3016403c8f991e623e54349863905ba13347ba86cf054623e40538f2480f3094c50a8849119201e4838906d08e21eb203cc25300a601e41ce929280f3285442488c9100220fc463825305c61a4c31c8a2f0f5a1b442de847305c22c0c2ee8b0a80b3186c8379299251e1a4c16e91e10546401406484b909bd00ee017805900761f648dd807b2d124e2497788ba807700bc01d805f012259dc042403b80760164006886d220e46ec89c90550fc202c48cc824d236e1c343918079237224d48da40b1a3761ba42648715193a46dc8dc91b50c721a4c16e84cd23221b3c15188f9014e3f8a01dc059001a00bc43686e9220e00ec03d87150fc21f6464e809120aa46e48da80e505ba0a8c8c84091ad125a2c3b685ef0bf619340488a170b4a16ac05887c506c62a6c1b4833f123e1d52058c05f016202fc0278afa817f15fc5a440b1807a066404e409180be0dac1ae8367067a0cfcb47854b0ea901ee78991bb2cf25a2402f968b04ca1f54395876d0c9a0dac1ae83670ad20cf40cc87cc80770164017803b23765a249c4938d117500ee15f803b00b200340178089010a415403d9198810b5a249c481a3117501ee57e82d3059e46e494096892712101c45d4059801a1ba4883807b010a0afc01d8091011202c4000805922110006838905f0d2618fc06682cd000102263ec82bf006a0a3c05a853d001a00bc37085b5036e022481b8b1110f2027e0958ae281230214006802f242a41d41658afc810b085c00686e9220e024404f917120ea021494d87170c7a4a54279900b18960f6c8f3409f8122085c006802f10da1ba488387150fc21f6464e809f0c7a02c405f9071252613cc36982a307b6479205fc69300b241b46a68fb90546123c82c40b1a08e01648b6407b80f60244065871510da024406587d9001a1ba48838035193a027c11d883d208e45b416e83a3228a0a8c7e8409fa0de4a6494783a305ba401415191e08123003437491070e4a1c9c38892a120ea4a541d182dd038501ee026807b0e1a013403d8723042e0034374910700f202448a587fb2426483c30d80bf096a58ac9064091846a411c8b6893522cd01ee54c921480f30afc01d853d001a00bc5948802809b587c908823522d10036017800d00f6085c058804d057e0a3c048809f12c90136006807b0162085c01786e9220e00d4079805b00f2132c08787d910a21c940268d370042041c45894df2df60ee2087c21722e24a843d0814903c623ec84b932911ad03ce10b89d90e4a379c8b840b1842e1b8405887150e22032e5aa917080f70034017807b0dc259848dd871501630afc725896480f70034017807b057e0a3c048809f12ca54ec66f407b801a00bc3749107019600d4428804d0042041c0799139237246d47f18693006212e44e6404d8e4a043c05889d8801b00bc3749107001a01ec01a804d019621443928141021e02c489c91b9236a46dc7b38471183102c6058969326a2345c508963b0b5e537a0a0d1070042041c07280f3ad26537c98e40e5a27246e48da81411fc5032e8dd969300ca3c1caaf88b10041013603d800d10da1ba4883804d019613ac3948727107a4a847cd929b07f220fc42488c71192052447582f28197013403d800d005e1ba488381c90fb21c940cd80f30d26014406582d902d220f47a99169228a11c415180e482d31a4c06582d903fa3dd4151816883fb186c34980cb05b200d410b83f9043e32bc41f8347118e05240fe91df054638d412341fd89da0d420e4d17125424a547cd869314fa35340e1d1e70546402a079c04d00f60034374910701e6574c15184cb0336052447d88f90fea4d0443e91df228a478451b8f74833745b49499299146e3e62079c04d00f6003437491070042289c26580a101e620fc463816902924a4c51b929882931a4c0a441699f323e5479281418d263532079c61b03ae596479240a1907a3d4c8b6840522d1013603d800d005e21b488380a1107a45c48b684eb009a1c94233810f22d203961558a2a8143016c03d800d005e1ba488380e50e5223b495080212016)) (q (ReplayFast.packedGroup 6 0x540cc8247169e06dc35980fa848f0fac6b841af835e066400a83eb02820ba429c8dc2835f00540cc83eb02820ba41a98dc68333070c9f580bf16ea002c5b54189802a06640958015033206243b886e928da06bc0e181e98e9a32920d7c035002a172c3f681eb03d106660d7946d033206bc123946d195600540e183a51742480c46c88990aa631aa123d3eb28da32aa0d7c015035e007c9f58c1b138a38ac1238432835f0d1c00a81c30496058c4e281ae8047008c00a41af8a72389a0b1c53707ce06bc1ee87a305020bac4d394051efe22040b193ae849700d40e186e9002a1fb49c68e2b0a6e091e1748dc6846b2bbc4d88357194907669018c1680470ba45964015806a008c0d881d90396073452b8145002a2d720ecc0350b86391a011c03516ba00d4649809b1c9a14e47234013a5de070c0ec8223046a004c59181e6802714e400981dd056e1d843db87d911ba1b6436e8169087e1eac21787950ad6525c4668f7f1c22370a009c035048e19fc1d780130045091e1f58313160a05041728b2c846b288421b8045167d088e31d8440843f087c15b8528843f04ac57780db0bb23292104c37d183507ae01a938d063a1fb20e1c0350386329c72481eb0a7239da0fec3dd264e0ba445641eb9cfa35145b840dd81ba251a0f4c89b190d079e0c48cab0a7232920c4c19b031232920ccc9c5190d06260cc819b03ce0f842e1852703d2062464341e9836e116a0f3c5c3194e15bc0f38ba107160bfcba08c8683cf26c41ab8aee833706640cd8b09290a3c5ca4c843d07c239dc0e8cdfb1c4e07261bf82fe833706640cd946d0391003638a800c839337f45f6838b03a2377c2048a21039107462b78a2105fe0f840e4c25f167d066e0cd81c3950e39dc3018b708337332446c889915b6066c7138a3b0c062d3a0cdc409056e097c07d84090362149c2e1845a83331d340cc8ca5026751b46fd93cb0276069c021801f2b56170454184b102660f8471383dd0f49066600f8c1683130f94635416982d239c40c48ca3279605647374189806a06640b493eb1ce105a60b48ca316da29fc3018e6e82d300d472281891c4a04ac0b48e74833339d404d8b6c831300d47228189025639d20c4c199031230520ccc40116d9062601a8e4503120fb46e0418982be15c40c48e73124600d472289c51bf2361c6e04189806a1ea40e98a7f1c8a4bbc22087811b8237e40118c1507c205041728d1882d300d47348e4514fe0f9c0d7896f0d2a39cc2208c14829300d404d414182ca15c41be96be82730ba4a984107809a4664126913881e710fc3cb40d1806a33841ee8ce2808b00d435d804507720344079837927d6041c3a99254821f0a6406b41078a723832068c0350d76034402283b901e714e45f940d1806a1aec02283b901a203cc08394bd18fd041e01a86bb008a0ee49868d6f145a029419583390d1606ec2ad852281e714e463e8539020e03cc0524107945a0aa418d40f3828a00540d38e0c81a300d435d80450772029c2b8853906f203442e88c7d03ba525c46888d9285a226407982eb1272108405283dd07c2097c2908a1881a303441bc85710a720774a4b88d1285a039645e930d01b6029417e813b028a0a640c480e5004d03ce01a930d143a029409d868b031203960ae81ba81a30de44d2920311b2226406d82fd01a231d406bc7a90ec215443c040d1806a31dc5248c64808b01140ac80a4808b00d46f780bf008a1aec0538c7d1c1a2fcc2dd83870ea614ea066c8c317b102fe01a8004808b01142fb860920ba34fc62a85391451011601a804501ae56dc2db80a5007a03e4224930d0d7658a4a0681a70276180c05f8def0452029c066806f234e496406884d91b4a0b948fe81150f92419c16f925681a32fd45f78bd917e213bc1729251024247f2066c0a7070e2fca05fc04501ae1aec05280a7017e03441c380cc81a300d43018dee817f00d402280d708924c3435d80a52c5250340d3806f027606c405f8df11bd637b45f5857109de387c1de88cd02ba153c45a8a8103c102fe02280d72b6e16dc052806f02761aec06684d901ae112498686bb2c5250340d3803d017e17443e6868b01ea19c2066d5b7261a0f743458be905221d4205fd30d1c06369470583dd14c23794070868b05220742022c603261a029c05f858f008a08a4329840901960f746f140cb806a37ba022c0bf014a02d4091804501930a840e840bf814a02269868088816b4c34068868a814f00d467880b1187a04ac0538cf88163272c67a860315fd029e29c8cf4814300d4206409fa4c249a425e86c281231694bb4408981ea1a2a042c4e90eed01ee2f8879e80f3130caf24075870e0dec5f8406988ca15a4034864e80b30f841e8813c807f185411d8286807718f499487f51c125342017d6fb0b7d003600682070001003601a83a90dc2003401d9661005e00fc02c825919d9016602c823f23761c348db40599f361c347cb403fa42a46647be870d13b900ee00686e10dba0004436803b0e1a1c4c3e490d5220a0964120803f05ca0e0c02c8d7d1621016682a89991e6100fe0fa8b39165619840958b2d15ce00fc0f383c3036207a42ad85652a02128201dc00d0dc21b74000886d242a41d401d805925361c3c94a8b35166213bc597405984b209047cd899923750036006910a8077) (q (ReplayFast.packedGroup 6 0xd45b2432d806a2d7a18fc03515d90c6e01a8e58862300d4604430d806a3432181c035192d0be601a8b6085e700d472d42dd806a386a16cc03518150b1601a8e5c857700d473042ab806a1fb2154c0351a250a1e01a8c40850b00d46874281806a301a13cc035182109b601a8c0c84d700d45da4265806a388212fc03519f5092e01a8e16844700d46da421f806a338a10ac0351b71084601a8dba841300d46de41e9806a2caa0f3c03517b9076601a8c9e83a300d464d41c9806a32620e1c035190906be01a8c68833700d41dc4199806a37d20c4c0351ccd05a601a8e64826700d472f4111806a37c2080c4af0ba903960fb9277094623ba071d10b22023f0c38c871f220a1f7488140b585ce1b340d086110f7502c6013847f0a060a440604097812e0012049c7c90125029624e8004813744a4891846b223101fea9680048087084415f402b840e0a0a012c0351b7d0036383800c804701cc15a80158c5e1afa009c3e927f500160098023004a2fec002802b0036070c00a8a3b008638ac03f8ddf120a04ec0528b4e80ff102c1cc84748087004c011802517f60014015801b0386005490188d1285a15c41c580e5169d00963d1801507ba001400d81c300fe026c2b8959f06061d0c01280051b8e17f46d04025800a00ac00d81c3002a01fc04d87a307ba15c418187432b3e010c0d880250336370c6d085c302b211a46be8171039e011c07f409b80462f7a03fc07f008600ac0118ad50c06305a03fc01507ca1e8c1ee80050056006c0e185bb0ae2567c2ee830305fe0b943a1838b28da001401580b11e3237fa021c0050056006c0e18023002a0aec4c3959f144100ae01180251742004c6438005002a0f740f384c7038615c4acf874b18f21d0c2fe8cab004600945d08015000a079c26381c32406236444c8013190e0e2c5248c6a804700140128013002a007c11181c30046321c655856f07ba329441789c28047007c0e180050446004c00a8b09290a3c5c1f08023005638aa011c6bb000a52141f08f17003e070c1118022805715bc0e84023802a2dd459f856f03910016002802519522a3401186031cf1009601a8025000a004c714801500560f9c0e189a70e8e04ac73f853707ba293468f8b73076e1a8c87f402b804a001400a80131c524fac00f8e7f00fa1d1a012c02500860054095802a804b0054111812b004a2dd2021c02500262d3a012c035002a006c0e18013004a28ec04d8e2b088214e446e8bfb03b205a40af88cd1efe47646d54025806a009404d802b802a0f9c00d81c3134e306c29c8c16804b00d404d80250c762a52012c035013611041324023800a2dca00dd4bd10d9004e00a801b008600ac10f8023002632aa011c043002a00ac10f8023004a004c6e3402582be070c00a9203119a3dfc10f807f23b205a4591801507da480c4668f7f240e039c34a81ad03562a4c54b80251bfd01fe00a815f0386480c4668f7f23b20c740b4402b802a008c02181c3003600145458a8f1952371473683ed2f1a23347bf92072922038c07381ab0c6600960af857107da248c0128905114e00ac3f84043800a1a5c5b9869710d9008e00d80230b96007c9f5892c8047006c00282b700461d1c65480431cfe01fc5b9404382560052011c015036e087c0098c1b0d6639ea009c0130029006e20487a9105a097c0028b73002a087c3c08b74800b006c5968015016a00140e181af00360e7c5b54005806a06bc00a80b506fa05ec002801b004606640c493eb00860f842048c6b19561d742bb85e10a8e106444a8743061e50b4497834080874fac0d78015016a0df40218005033255cc187855f18d632ac3ae8418816b006c05a80050812521456a40b583322bbc00dc043000a0664294801b0d762e8200dc043000a1a5c0e181990a5231ac0d78015073e3282002c035003606bc00a80b517f604040028dab1c460e7c0e1410180362d3a05ac1990036321c5848e268087006c15b8a3a8037006c08881e903864fac00f8015130e2a543a68132803706bc0f481c3003e4fac021801507ba006a021c01506fe082200dc01b016a04440f481c3034e4f2c01180d50b8206c41dd821521de00d40d393cb00861ba4186823301aa0f3c25883370d16040428d8da90f921ed210acee523fa113419a828e803700d408881e90386170405a801f0036069c9e5804327d60eec0c486e9002a422c39082b105660c6c011821504fa23841dc8975105247f20f4c0b5004607a405a8015035e0f8c5ba837f0eba0dd211ac5c729a507a600a8111016a06bcacf956d15a9044605a819915dd02d605a8111038606640f44111833202d40d780152b3e08d45d040b5835e1ba400a80b514f6282405f81c3073e261c1e196fb02220c6a05ac015035e092c05a959f0385092e3018c1708ae02920d7c189033231e40d78a210c0637ea0d7c189167d02d69e580b5034d06660c4801503322cfc0d781c327d635146ff41af802a06240cc8b3f1bee2214469890711b2226435a84fd008a1ba46d082e90eb21c141bc826c833300540cc8353035e092c60d8b75152a09961ab8e7a8497005413282e9033206bc12583eb03121ba41358c1309fa1ad444288d911a62264483875928ce1c141bc8bb704db194417a85c9040e0e9a135c401049509960d7824b08022f7a125c1af15aa) (ReplayFast.packedGroup 6 0xa1207cc073056a1c7c38d8de080b3000402c930d0482006202cc67b0532100c0e685a5000203e40968123038e1fbc03982b500b20914a0c864b0fad01660e382b500b243c2120c001025a048c0e3930d03d20cbc15f82b50e3e1c243e9401983d2212c4c8812300c601940ca824100022c7c00c82ab07fe48248d8823f1f2109060f4884b038e2644091806504820cbc99f8732848300bc00cc019038e056419782b5064e048c031806700ca1d849cf85690f1e238414241e98002048c032836d1b96011409e90f1061242ea091c123000106f68139083078a463a0d3c4cf05360ffa0cec19b2b39065605f800082d7036c0004107a4a647f412091a6809b013408391b680b30cbc19a836d00b103ee24e8365000902ce28980048117503406d844880fb1e1c155400d88de0012000cf6500020fc40598ae901f6022c59d807d27fa00347bf88cd24064fac5a340b3811602cc139819481673d9407d808b07e22bacacf8af527d602ca07dc31301f6037400640fb81f6022c1f8812b02d63d94575416b80020fc4045812b15d21d741bf87a307ba19944934143857e48ec15a40dd8c765574b7d814302d6037207dc0fb04e6003207dc3f1003e0672000c273011600340d3808b001a04ac1f88f6515d61e8c0de856f0b96442c9998fa105561d0c35780fb17ee0002059c86d001a022c1c583f101662d646668af6816702cc07d408b87e20c7c1ce832d011613ac0f4834527d60cc420284ef09c20be20f4c32d0016172c2778405081a0be41cd845d063a23fc37083370b5216bc1ad89d307c2269c189408b865a0fc418f8273001a002c2e5839b07e20c7c2de839d138a0cdc07d808b062624440f4422fa7a6534a10fc15f0ae20e1cb5f41f388ba00120d3c77103e651b40d341f3825651b457a41a7834e03ea0dec12b04c1069e43681a715ee0c7cba180b2834f00342e5800b02560cb2059c195037a07cc0d386b515e202cc2af41f387ba2adc57541a78af2149c2e0886d220e135c0d38aeb03624d220d3c1a7037b2adc4a241a7801a007c189838b10da02cc2af8ae7153e0f94b9d9782832b04ac006416f87f64b6a059c195001a02cc0d383e102de101c006801f06260e2c2e581bd15d62b9c0fe8af082df05bc0d341bd801601f45a8416f87c203ec2e58b410eba007c189838b0aee21b42e597390e86151c0b78a9e834f007c189886d15ee01f45ac81b72a86174459b8447059502ce05980fa82af160400240b3a796069c2e085270af2582c3e187c70166055a0cac3f1032905be174859482033354002400d868a0034436821f003e0c4c080816f16b606f42058af91672057c9d78f7f1122154a0dec16f16b6003400f831310da25cc1a2855f15f208bc219416f938a04060068973020205bc204855e82df0d14006886d043e2d2c59c83e9045e007c189816106fa2be43ad8cdb1126164c2ce93b116fe1ad422387b282032d2c5ad834507c6003400f831306fa21b410f8b3903fa2dfa009c4eb09f601fa006c16f0626003457c8b91068a004c5ad85bb07ba1b0407d401382de0c4c66c800d15f22e445bf801305fe2e4c4b983451672230c5c386e1095a06f453485d30ad613ac4a780fb079254b4ab892ed08ba149c2168100837b0bfc5c9800d15f22e445bf83451672230c5c384ad169606dc0b783130296233446c8f7f113227dc45380e1161e23a417b82070d960eb43598889067a013c2f6416f82de3d945ad416f801a2be45c881f3068900365c88345048e15c400681b105fe2e4c1ee920316b6234446c8409114606f43d49543285a2264149832116724f745a5875b06fa05841718827031a01bc0b74247801a0d1418994990831004e2178b90801b0bfc5c980131696108c123800c88473c5c1894247972215c47d086af1722480c46c889905fe2e4c00083451672108c1234013802610d45ad4013868a2e44a4c8b39062616440094435868a2e44acf8313161203ea006cb5b271a00340d1442f8b722dfa17fcb91085e0c4c374834505560bfc901938d11b22d6c44c8553167110be374842e848f081c5874163848e058a217c2ab17265bec5bf822f01861ad42b990e488330f745ad42ff86260d145c88b4b05fe567c5ad42ff96960bfc2178313068a0df45c994db2ae61d5c187841916710bfe1898b4b172210d417f840916b50bfe1f0834506fa15c417f443587c20c4c1a28b4b17222be41178140885f0d1457c83eb22290b2e1fa875d070a15dc0af92dd0a8e244c7bf88730596076a1fdcb6f106d0b2e165883a841b10fc106421fa7d62e4a0b6c417047a087a04fc16d013d00d601a83fa883700d420d43fd806a0ff202cc03500b100be01a802e833f00d40cf426f806a09ba057c035015d01b601a806c873700d41cd4427806a16fa206c0350f950e4e01a8392821700d40854405806a1e9a0bec03502f90ffe01a8b9e868300d41a043f9806a34521edc03511510f5601a8ad8860f00d418343d1806a2aa21e6c03514090f0e01a8596877300d45a9413d806a04f21dbc035103d0ea601a947c845f00d41174105806a04121d3c0351a210e9601a8a76874700d453a439d806a255a1c8c0351a150e0e01a8e4e86eb00d464a436b806a37aa1b4c0351ca90d8e01a8a5a86a700d4729434d806a29721a2c03516d10cde01a8b4c8663))))) (q (q (q (ReplayFast.packedGroup 6 0x640e3803d0532100c02f81292c26069c197814b0b5a06dc0da85a70122018c1b6802e80c7017c01e806280c3010c00c81c7007a0a6403d840300be0164030809d06760cbc3cc8c1d008902760db85ad0b4e0244035406180f606dc2d685a7012201ac14c81c7003200f403d8043032a1d8414587890806020c03081290122112419782132a46145c22184e88087010c3ec8129008601ec0db85ad0b4e0244058806a808700640e3800f0296056402c806f032a04ec021829b1d0e033a021c195038e052c03d85ad003200f414c840302b2246c02f8129001e0164037813b00861c7c391832f0eda1f1c02284271096017408384d30f62033a03dc129001e071c0a5815900b200640378195027607342d085b700f61f3404e891b019e212c3e3829a819f0f6c0e481491e4205a204ec019038e04a40a5807b0f9a018402f8059053203e404e80b1057e242438486a10a86193c07940b1838e016414c833b062a1e5a04ec7d900f704a40e3814b02b2016400c803d01220654224809d012601ec3cb87610f36155cb2d8587002e017c28b84e90dc61f2442580b1099e0a12058c0152d8e096c039407b892e01ec05185171046018427488ab057d027609481c702b2006423b800f0296051402c803d0122065414c84492c260aac14d810b08361ad406780b10139033e155829b08361ad41ff961300be018404181a7000a145c109865f09d258fc963409d85360ffc20d8299005e19640bc81a706760cbc10994a906da58fc067807308860a546ed81670d7e49d4762823d23a100be050813d084e497a007c1c70296056402c8019007a01bc0ca813b053211240d883cf03c2163c0e692f92a02003c2ad815d0ace05d41f085b70252125c2758513013a0aac2138291005e482204ec79b01271d3c19d814280cf04a4000405d850e09ac92a83a680b300640e3803d028a0cd415a88050532016400b806100ba017c15f86a1032e02440ca829f2bca1684033819b0ec2035c2b4882302861e4c3e7816709960226820912921ca3f2c07790c480cf57942d081c70656372c0ac819707320d8448d800080b300640e3803d028a0cd415a8805057e1a840cb8091032a112404e80a302523adc28987210dce01640cd82ab0cb101662248019038e00f40a28335056a20140cb80a3013a3adc0948513057e1a8414c87210dce02c420181cd0b42125c24184950ee20e6402c848d0ad2028409e8785254e486c95486f304f501662248019038e00f40a28335056a20140cb80a3013a3adc0948513057e1a8414c868b0e421b9c11680b10286183c20181cd0b6e125c27580a902b226041bc806f032a04ec0ae819103a6163c1f0802f00b2019c7f58fdf1f9e3fb411d80d080cf5abc8a69045226a00cc076405983aa5abc182402f87860ff401784d90e8e09ac5dc81fd176500be17383bd0e8d006600c81230532071c0448000803300640918299038e05140aa80f70001006600c8059123a0164af285a10032048c0488195038e05140a5815503be051c0868067021200bc4e2819a80b3006409181c7066a1cca017c2990ec215a43c9858701ae037c3e7401980b2071c00c81df005e0afc19d90f721f61ebc8774019838e05540918059000204b400c8091021e0ea403982b520d218bcb1f872126a23cec87790b721a605cc11f80d080c70a64035832f019d01660318093038e0de40aa81450032048c14c80ff01ee02841d48059141e4c74399832f06e503fe0318093038e0de40aa80190246043c02cc2b500e618bc03181c706f2056409180592c7e1c849a880fe821f0a6405c93132cba033c19782be80c7024c03181c706f205540a5814502b2006409181950532077c3f78065005e0afc31a800101ee0afc19d81231e4e0f840708255021e105c88591071f8644043e484bd02623392087c3a704d60e44186828702fe15040ed402facae00ba049c1c70246024c08781de8127048c0e38093021f1fbc98680008127018c09181c706f2024c08782550e66084c0a5819500e61abc02c83c32c7e05cc0688baf19c2060c7d040938246024c0e340639e720de400c812300c605b485a824303be0f2c8688349080e029a0efc1c7056a0cbc03c416d838e019411487ef06ce01e2031c1c706f2048c031809380ca4d443f7807300b21c82031c1c702461ccc19790d106f23ce40aa8019053242d403183490486029c0b681732b8a024c14d825e82db02e4b338b45019d043e0918f391e7a3cd40b682cd05823d1cb338f36819f02841d480ce81ff05cc07f8f391e7a05b479a40ff80c609546734063a1aa42d412180d080b302440e3802f065e595c03c80190246065414c8059048a05540a2871f0e120edc0ef80ff0a324c340dd868a80b3071c0ac81552d9600bc197833b053201643a083f70cd6144c00040598ab2158c6c1402f838e26440a581590032048c0ca82b50fde019c031931307960cfc3158143005e1cec2b4858d2b760002017c2b502464c4c1e5833f0c56043c0a14019848201cc15a862f03d2016400c802f002a58fc34e81b88033071c0f48123277600643f78073056a1c8419787be83d301640918299038e090415a832f048e00bc9dd836d03d2598434581770b4a0d6a123c0f9048b04b40004241838e05540ac884b02460a6405c87ef06ee01940f4832f0492) (ReplayFast.packedGroup 6 0x1c607c93bd0002036c038800501fe170c08387470112054c1ab410787d624146bd869481ff03e404e83eb00023a6c05d8dd30802230c3a38e91028223541728d3480e3000406d816507d615b453488cd11a21aec7bf8873285a1d1ca4889f703de190c0c681a9035606b4029813b00e2073c2e1813f1572531a07cc00101b6476c65f40f78d761d1a07ad2030ae205841be880681df1d4c00040ed9e565a7c7994077805a01dc14e82532d3e41fa031c0631f45038e410832904a6349206fc4430345036637482aa81af1a0c00240d3800a144400040c981b203247ad824322bd032611b81b2815f143c0024095812a0002051c2072f5102760a4800081171aec00040899a8a1a147214085824e000203ec5d10e8e0df41c2818880c31274002807d010a01847c1408588d611c47c0407d893a00149128f8508da487a02fc78700bd018e95d846f2555013e7d6846f2569003624e800c8093245470e879a808b0e64021c40711ee1db49c681a306324fa415586a707320894bce820d026d00d67eb8fb513563f32008c0db261a02440e3801105fa034c14c868b01ea06ec094856720d212aa008c0db038e4c3400880f50146036c00881c7261a1fbc98680db002203d402281c68023004406b80db038e012400880d705ea010c0d880db039a071c98680350ea2011604e8020808706c406d94eb012212342b3804f0f9e0aac00880d70aca156c15381c708924c3403e86a50086049424c962880870484042403581b606c4a7581c7039a170ca36848d0ace0794204801101ae4c3417a8229009e02443e782a503f20aac2ad868b0152018c3cd8379006a010c6b58045024202241ee910713b21ad469340899a0636c436d8e36808b1ed41ee8e3a808751b4022801101ae0b8c0d881e508120f8415380db038e04ec0e685c30b6e53ac02184eb068624040924043846a038c05d83fd177602d46134035809e51b498682290022035c0d881e5081212340ae82a701b6071c09d81cd0b8616dca758043006a048404494510509022609983fd0d9a0c6a01ac12500de00d417983b9079a1f9201ac571031650b446880350b9d018e06d81c702aa024424685670022035c17a804f0f9e51b4022930d04520b8c0d881e508120a9c09d81cd0b8616dca75865108565d94ace833f05720c3c233806300de0484044804301160e04142408b813e02bc064404384da010c3a34089811602241bd809f019208645f0408b86fa027c06484d9123102263a38bbd17722ecc1a189ce80c7004406b82f5009e51b4022930d04520b8c0d881e508120f8415380db039a170c2db94eb024a13ac031808b0e8e010c0448bb9139e2eca044c37b019208640448bda81933f8489b85ff2359022e2b885cf119a234c4398907046a022c1048369055208641c083d2811708d4382828507020d3c35a80ae80c735ac031808b05e608441dc83a70d9a0362045c37d0112340c7178db104320f4a044c3dd139e194c927852522ad018e1368c21139e3002027c01101ae06c40f28409091a159c2ad82a728da036c0e685c3038e1f240b387bd019258fc01093070c0e1e74027819c802306c40f28409091a15942ad82a728da036c0e685c329d6071c224808b09c613a40028d9f0f921b94371801116ee032406f82f5011200840fc843f00c5032606d81c7009307d402480c881bf06c406d94eb03ca1124246856509d21f2427181cd0b86022c0088b7722160b8c37286c709d6071c6cf800508120f842b3815d0ab60a9ca36813b0b6e0bd4044802100c61e749dc865106f2037c071870312164e9c9c285cd1a6615141ee8c0081c71d1c1178d6a81bf04cc381890b274e17341624063884e066c1e380628113001422c8bc3084e066c03140118362079406d8449091a159427487c9011651b4986950b0996034c00885c92116022206bc1b101b653acb8980d381b6003a068c1d9122209e2067c85f0ff102c60db83d8814707d4345409d8d1617dc302829905fa1afa03dc207001d018e8fa8f9080c34874237922480bf1e2c13f4059893e0012017cf3d220a11bc8804019857e18ac0a1400f80b2071c00c803d053205140a5800f00b62014a88868b01460ad40ef80f506760cbc017829b00be161ca31405f90660f42017c1c7003200f414c800f00b6100c0e685b7028a201403982b50296544434580f502b218d40ef8091032a04ec01782ab0e0e01b402f814900c6034c1ed80611809018e0e3814b003200f4007951100be05240ca8145100a077c14c805b0d1603d401782b5065e37646478a9d02d20b94ae2405f838e04ec0ca81590296006401e800f2a22051440281df0532016c34580f5005e0aac20181cd0b6e0ad431a806f00be3234030c07307ba038a02fc3db07fe07440ec838d09b100be00c81c7007a05140078805056a056402d86350296544408b80a30b0e00bc2b18783093100be00c81c7029600f4007805b0146161c14c8403039a16dc0a2880500e60ad431782570676544434580f503be03840ac805900de02440ca813b0f3652e424282632c7e0574036802e808709ac1888281016a079a017c073056a18bcb1f8173005e010c6388b9918760e1c26c404383b620d49d880431b9a36c49938d6a8087034c5f1402f842206bc06981e6801f000403d800f032a010c03082ab00b2)) (q (ReplayFast.packedGroup 6 0x42f4110860d0b6103860c18627025201ac070871d056a06440238451021103860c1962b1e82189c03581292152432c88181a305623f1c05680e12076062c2f28415217a20fc5098859223e065c1df88de8347060c0358129056a064402396cd29ba1b141559122830701ac09490a92236060c86d828f056a18b402384512b9a448c88f87072c7d060e094806b030600840cec62d23b6562c0e34197851a1a4435f418382e60ac488e807122361bac88f88df00d6432c881816187c20efc099d26d003504a609982ad00d6440c0e3832f025201e603c801a801b446c7a0800d222d04ce103819080d705ac7e3806b026642a40b082a5015e436c03382450e6606441dd965f108a222c0c1911b0de6447c1dd910326d6237a0c1d10304ee23d4879416180d604cc854816b1f8e447415f81611e82038481d818b03ae211c40b816b1f8e060c001418b8472094c85e85e52235060e972806a82fb0d4485e40e181c200020b0c06b026605ac15f911d1f8e42a40188115207602acb3d806b026642a430d816b1f8e00c4333413382d60a84b2b90db048a44740c88271026501ae038806b02e6436a035c06b02d60b8c0c8820705c601c415f8707224501ae0b582e3048a02bc0c88fc72206447c03590a9057e00c40b0911704061884420886705de0bc41668417217a09a4879406bacae09c4035417982e601c20b0c62d0322091404c808d08a104ce37d8492825b17040ab85da8253432c1e090e8820f068c00d410182d60afa07cc18f1f8103d689787af226502be119819080db0474007406b85861cbc038401d83e60434096401b80d6004400d93eb01f2062c6468197003a05ac119800f05c601ac10f83ed1b5d0076036816b003a062c0cb80af0aea006c29c81dd292e23347bf81c7027603d429d8f2100de03e40ba812301c2104490340f580223232057c01b01ae02641d7802a80db041c00d406b8a72006a00ed3eb00370674099812b033a01ac6f4801d033a01ac6f4801b01e9007600e819680d701ac03681591c7d01b60358db300da062c057817d00e102be008806b192206741f681971c66131c057875f1c7101b6008806b192206741f6819702be38cc2dc88c32ba238e44668f7f03b603840be88c100e21b840c184e480d706740958197033a0044080817d00e2062c0d888c10aee29a446688b50b7632241c5806b0252322c277817302d602cc03686c72b6253e4070854f25ae0212036c06b02fa01c40088197033a04040c5857714d2236444c8c67036205cc0b5976d00da0d6c1c48c3f072a081c0848bce825307cc094941c80d705f40388011032e06741c58101031615dc5348c67119a22d42dd8c89057a14d40b08c3f0a4e170c17b820b02f2322c36f840f040e05ac035417989f222340e082d305c208ba080c17d00e200440ce812b0fbe05e464640af8b821f7c0578100833b06740c4417d8dd2065c00881a7026606a40c582ab02fa25040b041a98266069c0d4812b1c6506a60d481b38b8205ba0d4c133034e172c00581b309f6065c0af816b29d606a46d983ed299a289471c838702fe341c0ba90da83670dc40d341b182b232320d3c2650022070c0d3800b0495069e0cb801103861ba42e582ab033a05f40e585c305b905f60d485b302fa1a520cec15905b9066e020813e82df055c0b7417982f224ca0cbc08b12b1058671f812b1919041e29c8d0081f314e416e402b82ea00aa07ac16b03165bec0b080f50256301408385c31c7d03d60b0818b002205acb7d8b9d191a065c648837d0ae203d407c41618a72062c0b596fb038e04ec4828bfe81eb332407a8743119a23440378873115e50b43bf865119221d745ce8161068e05649988341017e0c3c1aa8e05042e1c2c61f4197841e32420c6c1f30261062e0c5818c832305ac007418d8022323a0c5c5391c7505ee0f984e6803b0df409983eb003a03bc0bd418982d6071a0bdc5c102f656340d4816b29d505ee2b5857502df034c2ed401d80e203e4099816b003a38ea07ec20701fa050a00ec5c30a72056472081cf03524b6c0b78837003a02fa099c01102d6476c64640f980e205acacf837d2406236444c8d430022172c1a3817b18ce041c2e183fc813b01f40f9800480e3004407c8071026602740c4413380e214e4099412583e6138a000c125000104360868000811f023c00040b38166000204cc0990001020e0418000812f025c00041838a1a00020bfc50b0001044e089800082330464000411f823e00020bcc5150001045e08b800082430484000411b8236000208ec11d00010236046800082eb0bd400040818102000208ac11500010046008800082e70bf4000416d87ca07f20aac1f703d9054e11f821c829320b41da4147a71a1bba01dc23b007505062338452827f119c227413788ce1a32002c4a1000904c624c8004825b126c00241298a0a0012093c4890009043e2458004821b141c002408f811e0012085c47b0009042634080048133026400240ff8cf2001207bc4970009036e24380048107020c00240bf8af60012044c45f000901f62c3800480e3000405f80710ba203e404e807d05564e3444d8e4280fb03743a38d6b00e2174402280f9240623347bf93fd0a7238f2038c347000203e404e807127d6007c3a3807d199a1a5c72140719ad60004038837d01ed) (q (ReplayFast.packedGroup 6 0x9be2a9806683af075c033414f829e019a135cd5b00cd07060e0806684cf568403341bb8376019a0dbc1b700cd06c60d88066835306a40334265a4f2019a131c65700cd09869a5806684bf5cbc033425ba64e019a12bd66900cd095633e80668317062c0334185830a019a127c6f300cd092e32e806684930bac03342478df2019a122c6b500cd090e358806684834da4033423f89e2019a11ec4fb00cd08e637e8066846f1bdc033422f8de2019a116c4fd00cd089e37f806683871c0403341798cbe019a0b0c65b00cd054627f806681b3036403341418d9a019a094c4f700cd049e173806681b70ba4033407b8e0a019a038c3330161019e0388179002208940b581c700f60afc15a867b23b65b2c093868b0fde01dc033813d014205448b992a32022036c83b412782f20afc00781290102049c0be8065024501ee0b5817900f501c60b58179001e20e40b5809102f2003c3b681610282070c0388067040e00ea023c047001d05a60b481d0844b05ac14c422187ea52ba038c0e900e105a60b48352843b14e41624169801605a20abc15702610226044805881670eec05942198dd20eaa07ec6e92cfd037e37480fc8037037c00d42178dd23d82058c0b10035011600d86e90089010e00d86e90085077e0ef801a81271ba404940198dd200620a1c6e90285008e3748022802b1ba400a41eb83d6006a109c6e90601067e1dd819e82cf0eec13741498dd2059a038c0710292006a107cdcb00350836212801a8417006c374839284131ba44b842058caa006a0fec2b7003507de1f7801a83eb1ba413141ef8dd20c1a0f6c3bb134507a61eb801a83cb579400d413d877604f20f1c3bb2ccd0786192801a83bb0eecace41db93d2006a0ebc6e910450756495801a839f0c8c00d414f8dd2053a0e1d06900e107063748720837b5b1400d41bb8dd25de20dbc6e92f6d06d61dd86aa83631ba4b0041a98dd242620d3d7430035068eb98801a833b271400d419baa86006a0cbccd10035064e9c6801a83171ba498341858dd253020c1c3bb25cd05de3d4801a82c319bc03841518e3e01c20a6c3bb053d05063348070824f1c6c038410f836e006a085c3cb003502861dd80a081db11bc79540e585f605343c480e481c7441486a86f32211036e310969e81a70a4c00d40c7a42a4a6c37e9294816716ec981819e80ef0a4400d405d8bb2006a016c14101a600b2029d3c3003500b6016816b038e04248ed958b2da617bc2f886bd057e05d4116822b002e271414f402d8282049c084810f00ba038c0c580b302d6071c352817d023201c408691db2b16183c0b381bd1ed205449b780ed108e01dc0168817000e014c0628fba80bb05ac0e381830282043c084812700ba05340b5817d0232071c0258011016601c4086810b01b60084155876102ee11540b3822680bb04240a0810f024e05ac0be811902ea0b8c0e386a5009604ec0488011021a02cc08580db0316008415587610f360de40bb85a10b8611542b481930c1e059c02e80c70eca0f84ac88051177606140cb860b02a305ac0cd81611fb2413c89f82df02a1066e03886eb2155065e7a3860b215d05de0fc81772bca20ac12d835f0141062e0b5819c8307476cb69417d84fa003a0b9c04b0a6204fa0a0c10902d6071c02584dd004205cc0bb95e5053e17c40a041738b8604fa0a0c16b038e012c8ed814082c340748c1969f20f5038607083590dfa1bd494c4137880624a2094c0810489046e261801a821318d407ac159031103a6203801a81c30d6494786f32525031e0dc82aa815f3eac37b8fa681370c4436681e680770eec3994029805206440b581c70122112414c824500ce00f402d80990806040c0cd809b04e21fbc15a402982e600ec7a580af05623f2c00080292caa433c0568175055e031485888151022307c40691290c4617948628a3f0c1a0154a0591310c820eaa057c16b001a05cc038912f0dee44a401d8f4b1f96071c25c8003102a227c3be91190096476cbb2403b82e601c4006811b022a3f2c0e39041015600ec074912f0dee12e489481750c8211f488c8619018e00e41d5403b82363f2c08a904101562e148588031054a03148678815102210749949131133a59e489990c505ae00ec4389129046e19043c690fc808f02641224039a216188c31280f4801b448c035812921960424057800d007220fc42c804721e60384a7f967902d6447c0e3884d03c640ea070c04721e6042411980e10f2204dc09682aa808f00e441f8859001a0424057806b025242a48658251046e446c85e96790bca447c426903a807304a485480470e7a445a006c109015e08cc07081292152011c88b803900d6432c7a0800d0472062c12790bd207643cc323879126ca081488e9121133a20fc42c82db0b3e4432084c06b2196440c0b0810921b616c409490a9008e445c0358203107e2164865860d109a42f481d85e5022a0032084c12900d60b8c0b582b481c304a48548047222e01ac86586e902e602bc86d828f040620fc46380e12236448c383911f058e1a6431c86d081c304a40358173051e1c6489140478306189c035812921523b1cb158f4101c20a3c010911d008e11448918725021221bc0be4109825201ac070828f030642a4b158f41005a447430d8667107e216442790cb220608cc13a826721e6) (ReplayFast.packedGroup 6 0x3a01ec4e901f9000e01d8085203648b4001803d056a001c35081d7257500f67d181092cae47c405680bd102a20443fa885902a626548e392c11416018c0524003a45a3c6c80d803b010a4afc03982bf00ae091c05c810925764aac4a1862903ea181c0a3843b0c320d8c0018223238e1cdc1b58243102e086c462403b801a05ac03780110242089400781c7012a0234040813b080653ac0e685b70b860b1401ac2d91e420722003c18f007e001c12780350c2a093401d83c500a2014c01e901b204e00b480b8203107e21044278867135601047f39011030a1924074810d2f4603b201ec03b006a001c0c7803d009600b402a404b807e0a94b2b818f000e00d401d8053003200f430a824d078a40649b7884110ce01040254055854a595c0c7801900a600d430a8007049a00ec1e287c900aa403480a8041269e4dba02ac615049a0f14101884110ce01047e24053806a1854003824d00760f140c78fc280a300d430a8007049a00ec1e2824f031e00fc02980512012400c805802d2002080c41f8841109e206443389ab1fc61f240c28fff09960b3c07883e705d9014e0c79657054a0062028c0350c2a001c126803b078a063cb2b865100a60de420b820100a2211447e81b110fe0e3c1a381dc80a7014c01a8615000e093401d83c5031e4dbc01e8051107e21047fe884f10ce26ac0208fe720220d740f64053806a1854003824d00760f140c7902900a3063c01d8007006a093430a969f04022104433803d00821f247e2404b8f92403a020c41326bd00f630a969f049e3f2201dc007049e00ec01e8117207e00f4152803b000e00d4036808d0102045c016818f2cae07e40208077004e04bc0258fb920d6294400c883f20e620c449b902b026a5ac4831404b849a1854820884307be104c3e49038808300f401d8007006a093430a8117031e3ecc1d080a9030500f60c782a50246063c1528651001e063cb2b82a504fa26ec032828301720704118835d039e083a01dc03f00d500d601a803b0132063c152800e807700fc0358007049e595c85786a1052a595c853803b000e063cb2b803d213a01047de403dacae00d408b902c807700d4152806d011a020404a81170d420a5403780072cae061413494cf02fe0554853902d068e05840bc818f2cae0a9485887c9109600ec16782230422079c0d78fbd038e12ec043403b9fa64564b4d82d1071d00d6003824f031e595c1528651006a00ec01687e7024650640be403b806a595c350803f1e8211bc14a9174806b1a843288035052a029201ac007031e595c1528651005a043401d803d030a3d3c01a8f2d1eaa3c8c7a68041806615249b640358ca21de401a90531f6a410c020830b2095010616487c9209100d6b4188091016213c409936d006900f6127917b1eb641447ed803304b212a201dc18f2cae0a940254007854a001cb2b909e800f0a9407c86a1054a194401d8041007a02a4152803b005a02ac028800721b10146b2b86a1054a1944119825302f22384797810d2d2659740a68052800f02ac0038651054a00ec028846f1e7101460c79657054a0434a1d8f2f0097003c13e80112cb900eeb2b818f054a006401d403d8c2a5aba01dc6152d3e00fc15286a1052a012c30a90330062063cb2b82a503f2045c05c922b133a5abc41f80091062016c49b9093007a009c09a91fb0e7200ec18b404ba43a045c830403f847204c401f82a50d420a5486c4041852a018201fc239026208dc01f92210212040201fc13105460a840578237007e404c8bc861500820454b3c9079238202ac11d83a0808308dc275865102ae3e7a01fc17505460a840578237007e3f640208f291cc6014402a96771fc9010615082a3015e13ac02081150e6211242e18455027e04940a4403f807e012c30a969e80970a8411b90ac807f0a8c15080af046e13ac328803f231a413c08a81e31eb211c40e381e50526012c22a80d9013a052201fc0310c2a05d415182a1015e08dc33396af108e212400388171192398c001823d045a40f411b84eb0ca20454b3080cf1eda00fc008812d0ee22a72057c22f046e13ac328902303e21854b4f96af2102001c08a8e63015d055e23880a4826304c4328844509d611ac0528613045e08dc5c1815705460a8481290231fb259e47f2823b04062124464803f025a1dc406c4157826208dc11c861308d62e0c0b58fee826311ac3098239045e0a940c78b831fe2063cb2b82a50ca21114275846b014a08e40e081b5041207cc098815700fa07ac06c97a323423fcc8a9823b096e14920dac1c108d613ac0f18209036a049214ac62d04810a4e2e081b782d60792071c62d036e095c03f406781c6019a063c0c700cd02ce059806680af015c03342198432019a07ec0fd00cd0386070806681bf037c033409b8136019a057c0af00cd085e10b8066808b011403340438086019a049c09300cd006600c80668027004c03341438286019a011c02300cd02d605a806682c7058c03341398272019a0b6c16d00cd005600a80668427084c03341f183e2019a148c43100cd05260a48066851f2214033420b8416019a104c20900cd06860d08066851b1eec033425d84ba019a145d30300cd09fe3bd806683eb07d403341ef83de019a13dcab300cd09e64b7806684ef273c0334275873e019a139c29700cd)))) (q (q (ReplayFast.packedGroup 6 0xae012801f031200cc0eb802b038a00d40e0802300ae05d40908119045601240134035801608b40064033801600940e0818902ee08b42f8869b01a61a7c058832b065e06dc0e281df02ea08ac006800b004a05d41718189029605dc0878103003e00ac0e086af045a048408c80270092194410c807b00aa242c14293a70192534c04d402b82ee01040698070805300ac485401d8892043400e8125022a011a013c10f012206f40e384490cf605140308026804b002c0088025045a0a3c00688cd021a22d40b5800b03ca170c0e4831b04ce0852012c00b045a16e400f802500de00440bb81fd0ec200a4006811d0242071c007813b012a00d2014c10f003e149c2e1857d020607940e58e0f016e056a012c00b045a003400585cb01fa16e44a888d3120e08b400f802505c6047c08c81e50892071c2d085c302e60914146807b05161b1c328804f050a041c27483af0aae1594231885b2bc20cec02f402582d600fa00fc0f50052172c008801f004a0f52015d3a7051d0016002802d00b100a6001800a804b002c15d81050391006e1038019857e050c0e086232f51002e077800b0032004400d8033004a480c46c88990051006e0058025003600aa019c00b00320094482801b002231ec015c12b02c606da012c00b004a0044658812b1d1614e405d402998da09bc0ce4025817615e4362802d2e3d0066014802518424fac00c4029804a007c55181bf017500960b596fb001605ac00880190ee22e8c0b181e50037170c05d4019802205acb7d800b174604ac612400b82d6002c0088375038e04ec8ed814b1d0e0a0400c835300363c841bc83f900de05d410392cf02450066008837500160dac0b285c102de0064149401b80220dd492a83528017002c045828080170674005801b00220dd40af8019803205fc1c182730445006636280ba8017009400c85a7001500961a9801b02a2003200dc01106ea057c1a681b306a616ec2b895d111a250b400d806f011e020c0c3813b02e2009c06a81c6803706cc1a985bb00220dd4ae888cd1efe006c2d38025001713ac1a985bb00220dd4005819a804b00a406c804529ce088a00dc1b306a616ec00883752ba223347bf834d00320034014812901b20e0c04e82230f0e03fca73801a803300441ba83530b7613ac0b581e500172444111400381b2020487e800b004a000c0088cc501162aac13d837d070e384c69c8175040e0064102400b804a000c1c5800b002205acb7d8ba6804b0214001c02b04f200ac00185bd00660a3c4668f7f29ea06640e9822d004a034401d8396806700ac3d18003045a020406c85bd048a060446688cf27621ecc2de8245005244bc7658b8b005a070445b814f007244642598233042e3f2c45082b3216100ae04080d9005600cc122810f21fa44bc01b894105b206a41c2838d019608141424037a78a06a45c6814f029600da019c02b01b200cc0c98198806700ac1d283a3000608b42de8245004a0fd414788cd119e3dfc44794c30442166c0d681ab01ce12fc262803312cd00ae001822d0b7a091414788cd119e3dfc447802b00a601ac96d859b098a030c02e8dd480d701ac029802b1b4d01ae06c819280a7000c14788d3120e08b404080d9048a01ac06d81c300f61b1c328819300a5021e122822d051e0fb446793b1111e23347bf85bd298608842cd859d035a06ac07384bf098a1ecc21d80330c3a031440a890f0fe617ac3a4405383aa1dac0b596fb084e05d4051402b8256000e00885bd045a00ac0c088cf2762020412280030f46096c3d9874326760722001c00302d60174637402b8006004463940038006020400881d901162eac147827511b2320c44c826f0085000e00885bd045a060446793b101020364001825b010d000e122822d0b7a06044698907011a020401d828700061b1c11386510055000e06c822d007609142de818111a6241c0468287010205ac0ba8003007e00ac04481c100a50236093824b00f50226467888f119a22d40868303094e050413084c5175a3eba043c5bd045a060446989070ade091406d813902d609ac0d0807b0d8e194412580872df6010c500408784ca49ac0ba810d188902062de83790102021c03680db0112023411681810ade23640d088990d8e10841f0820a811b02240408011001605ac02e8cbc81130204008808902d601741d94089810e01b4040801106f2069c660806b81b60fb403540878102069c10a824501b202040088169045a069c08783790b7a021c0c088cd11a222d445781c904ce0c6c0cd80cb08520a4401d810d0ca24afc07180a4810f02040d382ba8103012c2de8073010e00440b4822d01020aec4e180d0810301cc043801102d208b402585bd01020724488816b2df60b62043c04b00e6009410a80818b7a0de44d785c302b202fc11e8081010b00440b4408183020954468407386f205b4036c06d04f200440b5805d18de01b4116827902d65bec02e8be329a6234c483812b00e6339c1d78dd480e7092410f828d07c21b1c105406d86f200440b596fb00da31c46668be480db05ac02e8dd080d708b44aa4007800e4412031c2450b31006e0f0801a80c301dc09b405b81060222026c04d0242276202bc32b02350156086807e80a7188c10b405183de5bea025c339031100660b58018808318ac120403f9072) (q (ReplayFast.packedGroup 5 0x74010400d801a005e005801502ea0b8c1ee80090002022c0b581e50b86004412284eb004e070415281330086005c1f086510c4600c403d8219121a043444c80330841009e005801509d605d417183dd0012000c045816b03ca170c2d0810f02ee1d842de8245002e19443c7878700f6068c4859385004e1f24320820d03d2062c07f84db04be05746998645185d009e00a800b048a0b8c2758175002e00241ee800100865acc090808b02d607942e1820b07c20d2c0184017801600541ee816b0232009c00b80090002010c09081750892000c01a885b0092155c03e9699007900d6005801502ea05ac0e3833b024213ac17183dd0012000c000808b03ca170c2d08761008619ec19980e5032e0f840184001801605ac0f285a1038e07f40bb80030ec2012c1d787910f2607fc19a81a3001e02c40cb8077054a1f24345836f1c1e01a400081f7005a18da019c01500160e1c1bd8075173603345fa40318016000c3b880a719ce34cc015c00b002a004411a808717290086005823f045a3a3a004c00b0006002c00a83dd03b609140b581c70042042c015804b075e0cd400782a5204a4b348c6924b0062187c4ce87392d5e20fc00496b48057002c00a824505360a94897402182d601e40fd816b03ca071c197876103aa00840e082570d36015c31180f2803f038c0c64015803e4fac00a80dd003d00560158033002a05d41d3401580560044019801502ea067a015c035006e007c29c82d9001600cc17185b9002209141458233005600543d1822d003e15c4a6981a1119e234c36393b1120e1ecc03d87430ca21d94050813d0ec606bc0dc80b50b5e01540b3403784660144019c01f27d600cc01ac21d003d00ce00880330296064400f816b01bd00ce00f8015006a00cc1f98539042900d6005822d002a00cc3b1801f0a720b62019c01f0a720722015c00b048a005400f807d0b1602ca014c02900f500663b081ba802b00540c88015003e4fac02283af040e05ac00c401582ea05dc01982a501620c3c09983e10562005400f93eb04220b8c01582f3008a04441dc83a72df609b41c0834f10ee215412e807d021a038c00e403380160b8c00a801f27d60914022811102ea0ee41d381ef2df609b41c08033047a05e412e807b10ae2432019c01f27d60054022817504220b8c01582f3021a00ccb4c822900ca05ea019c00b002a007c9f5821105c600ac1798175021a0114088801103a20fd40f783b9048a47448de87c9089201fa015c00b002a007c9f58245004a00440e84025801603ac1314015833a06dc0c480250066075c00a81c1038a00d4152802a806b007c00783af2f51) (ReplayFast.packedGroup 4 0x260058015000e000417180db00da002407080c70f92212a004c00b000e00040019103002a002c06d8249047a08b406b8ce8800f005400582450002441c003825709d6070400880090ca2003c00682e302ea0abc09082770432442c083810d085608ac3298c4919d20094697400f80160024328824509d600341718028801b002c00482450002441c00382410d42070400b800d0226003c00582450002441c00382410d4207040048017001a044c10382b4802f047407b82b504e20862006c16b0245001604b81a50009002600582450002441c0038257005a0024017812100cd002600582450002441c00382410d4205ac006869f005a000c03e885b00b60022006c0150016071c039805703c900260b581c70c0a19ec34580930806046406040078016000c1228001220e18ac311800910b601f42f8816b001a05d40038022801b00b40b5800f024200ba004c00b002a091400091070c4618bc27581c100061dc400885bd06f201b41d883af0732036c115804d014e0fa401588a51891000600a800907ba05ac000800d1096003c074801a801b002c00a83dd0012000c000808b02d607942e181c702ea005c006823d045a08fc03e8021004e027c00e8d2f008601d2013c6a52b16189c42d40218016000c11e807d02d607942e181c72da6))) (q (ReplayFast.packedGroup 3 0x240038011000a08b411f8013197205ac13f96fb18510016785920f04263622001c00b0012001c1228001220e07040068005252a483c152800301f634f48ef8d89236a1f2416a927a8007002c00a8001000a09148838009000611143168063083e0062002c00b002a003400382450002441c0018011047a08b411f807d001e038c65c827f18520ec4002400f80160054001823d00fa08fc116800d000e000400880fb031a025c65c827f185100360058007048a00048838003001a08f4116823f00fa007c6e7400d802a002c0368009000e0914000910724a2483c94782a505620abc8ef900322ce02b412886150741) (q (ReplayFast.packedGroup 1 0x1a7c002800d241e09dc03d91df055e0a24481916710ba316c031400d801608b411f80131b9d00160058015048a0004883800303ae1a7c350862304ae) (ReplayFast.packedGroup 0 0xca8015001609140009107000e002400186510c46075c12b86910d42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35346 : (runProg 6 (evenMask 217) (s35346,get4 s35346 0) p35346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h62 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7002 u94 94),(R u1 Z3 1)⟩,⟨(R (R Z905 u22 22) u26 26),(R Z4374 u87 87),Z7647,(R (R Z905 u22 22) u26 26)⟩,⟨(R u127 Z1605 127),Z5007,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2515 113),(R (R Z5681 u42 42) u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z173,Z3589,Z7167,Z173⟩,⟨Z1040,Z4596,(R Z7773 u94 94),Z1040⟩,⟨Z1869,Z5254,Z1869,Z1869⟩,⟨Z2673,(R (R Z5817 u42 42) u102 102),Z2673,Z2673⟩⟩,⟨⟨Z344,Z3826,(R (R (R Z7363 u16 16) u80 80) u94 94),Z344⟩,⟨Z1245,(R Z4788 u8 8),Z1245,Z1245⟩,⟨(R Z2072 u8 8),(R Z5367 u42 42),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2864 u64 64),Z6554,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z579,Z4074,Z7476,Z579⟩,⟨Z1421,(R (R Z4883 u8 8) u42 42),Z1421,Z1421⟩,⟨(R u107 Z2273 107),(R (R Z5475 u22 22) u42 42),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3078 u64 64),Z6822,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7030 u64 64),(R u65 Z29 65)⟩,⟨Z962,Z4478,Z7669,Z962⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5031 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z5714,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,Z3639,(R (R Z7297 u16 16) u80 80),Z190⟩,⟨Z1122,(R (R Z4628 u42 42) u102 102),(R (R Z7795 u64 64) u94 94),Z1122⟩,⟨Z1888,(R Z5277 u102 102),Z1888,Z1888⟩,⟨(R u113 Z2714 113),Z5986,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z398,Z3866,(R (R Z7386 u16 16) u80 80),Z398⟩,⟨(R u90 Z1287 90),(R (R Z4808 u8 8) u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2101 u102 102),Z5387,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2882,(R Z6697 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R Z614 u80 80),(R Z4196 u22 22),(R Z7511 u64 64),(R Z614 u80 80)⟩,⟨Z1447,Z4928,Z1447,Z1447⟩,⟨(R u109 Z2314 109),(R Z5523 u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z6869,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R (R (R Z7067 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z996,(R Z4524 u102 102),Z7718,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5198,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),Z5744,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3716,(R (R Z7316 u16 16) u80 80),Z244⟩,⟨Z1149,Z4696,(R Z7841 u64 64),Z1149⟩,⟨Z1965,(R Z5300 u42 42),Z1965,Z1965⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R Z3975 u8 8),Z7408,(R u78 Z486 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4841 u8 8) u102 102),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z5421 u22 22) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R (R Z6773 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z664 109),Z4244,Z7548,(R u109 Z664 109)⟩,⟨Z1471,Z4949,Z1471,Z1471⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5552 u87 87),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 Z3239 127),(R (R Z6920 u16 16) u80 80),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,Z7111,(R u65 Z118 65)⟩,⟨Z1018,Z4564,Z7748,Z1018⟩,⟨(R u107 Z1827 107),(R Z5218 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z5776 u42 42),Z2648,Z2648⟩⟩,⟨⟨Z300,Z3773,(R (R Z7340 u16 16) u80 80),Z300⟩,⟨Z1168,(R Z4748 u8 8),Z1168,Z1168⟩,⟨(R Z2043 u111 111),(R Z5329 u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2821 127),Z6450,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4024 u8 8),(R Z7452 u64 64),(R u43 Z522 43)⟩,⟨Z1393,(R Z4861 u8 8),Z1393,Z1393⟩,⟨(R u107 Z2234 107),(R Z5455 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z6794,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4324 u22 22),(R Z7600 u94 94),(R (R Z772 u80 80) u111 111)⟩,⟨Z1572,(R (R Z4971 u87 87) u102 102),Z1572,Z1572⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z5655 u102 102),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨(R u127 Z3299 127),Z6949,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R Z7006 u94 94),(R u1 Z12 1)⟩,⟨Z921,(R Z4386 u87 87),(R Z7651 u64 64),Z921⟩,⟨(R u127 Z1614 127),Z5014,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2519 113),(R Z5687 u42 42),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z177,Z3601,(R (R Z7180 u16 16) u80 80),Z177⟩,⟨(R Z1064 u22 22),Z4604,(R Z7777 u94 94),(R Z1064 u22 22)⟩,⟨Z1875,(R Z5260 u102 102),Z1875,Z1875⟩,⟨Z2677,(R (R Z5825 u42 42) u102 102),Z2677,Z2677⟩⟩,⟨⟨(R Z350 u87 87),Z3830,(R (R (R Z7367 u16 16) u80 80) u94 94),(R Z350 u87 87)⟩,⟨(R Z1250 u87 87),(R (R Z4793 u8 8) u42 42),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2083,Z5373,Z2083,Z2083⟩,⟨Z2869,(R Z6574 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R Z588 u16 16),Z4088,(R Z7482 u64 64),(R Z588 u16 16)⟩,⟨Z1431,(R (R Z4889 u8 8) u42 42),Z1431,Z1431⟩,⟨(R u107 Z2277 107),(R (R (R Z5482 u22 22) u42 42) u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3090,(R Z6839 u94 94),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R Z7036 u64 64),(R u1 Z36 1)⟩,⟨(R Z983 u87 87),(R Z4490 u42 42),Z7675,(R Z983 u87 87)⟩,⟨Z1660,Z5037,Z1660,Z1660⟩,⟨(R u113 Z2552 113),Z5721,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3654,(R (R Z7301 u16 16) u80 80),Z194⟩,⟨Z1128,(R Z4640 u102 102),(R Z7816 u64 64),Z1128⟩,⟨(R u45 Z1898 45),Z5281,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2725 113),Z6022,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3875,(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1335 90),(R (R Z4815 u8 8) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5393 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,Z6727,Z2886,Z2886⟩⟩,⟨⟨Z618,Z4210,Z7524,Z618⟩,⟨(R u90 Z1451 90),Z4933,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2322 109),(R Z5532 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z6877 u64 64),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7074,(R u65 Z69 65)⟩,⟨Z1000,Z4535,(R Z7726 u64 64),Z1000⟩,⟨(R Z1755 u42 42),Z5203,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2614 113),Z5756,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3735,(R (R Z7322 u16 16) u80 80),(R (R Z270 u8 8) u22 22)⟩,⟨Z1153,(R Z4735 u8 8),(R Z7848 u64 64),Z1153⟩,⟨Z1969,(R (R Z5313 u22 22) u87 87),Z1969,Z1969⟩,⟨Z2790,(R (R Z6277 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z496 78),(R Z3986 u8 8),Z7424,(R u78 Z496 78)⟩,⟨Z1362,(R Z4845 u8 8),Z1362,Z1362⟩,⟨(R u43 Z2217 43),(R (R (R Z5425 u22 22) u42 42) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2970 u26 26) u42 42),(R (R Z6777 u16 16) u80 80),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4260 u87 87),Z7557,(R (R u78 Z719 78) u80 80)⟩,⟨Z1492,(R Z4956 u22 22),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5559 u87 87) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 Z3246 127),(R (R Z6929 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R Z7136 u64 64),(R u65 Z128 65)⟩,⟨Z1023,Z4570,Z7755,Z1023⟩,⟨Z1847,(R Z5225 u87 87),Z1847,Z1847⟩,⟨Z2659,(R Z5789 u102 102),Z2659,Z2659⟩⟩,⟨⟨Z318,Z3795,(R (R Z7347 u16 16) u80 80),Z318⟩,⟨Z1210,(R Z4772 u8 8),Z1210,Z1210⟩,⟨(R Z2048 u111 111),(R Z5335 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2840,Z6470,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4028 u8 8) u42 42),(R Z7456 u94 94),(R u107 Z545 107)⟩,⟨Z1400,(R Z4865 u8 8),Z1400,Z1400⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5459 u22 22),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3041 107),Z6798,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4332 u22 22),Z7608,(R Z776 u111 111)⟩,⟨Z1577,Z4991,Z1577,Z1577⟩,⟨(R u49 Z2499 49),Z5660,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3309,Z6966,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z7015 u64 64),(R u65 Z21 65)⟩,⟨(R u90 Z926 90),(R (R Z4400 u42 42) u87 87),(R Z7655 u94 94),(R u90 Z926 90)⟩,⟨Z1626,Z5018,Z1626,Z1626⟩,⟨(R u49 Z2523 49),Z5698,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3614,(R Z7193 u94 94),Z181⟩,⟨Z1076,Z4608,(R Z7783 u94 94),Z1076⟩,⟨Z1879,Z5265,Z1879,Z1879⟩,⟨Z2681,(R Z5839 u42 42),Z2681,Z2681⟩⟩,⟨⟨Z382,Z3854,(R (R Z7373 u16 16) u80 80),Z382⟩,⟨(R Z1275 u26 26),(R (R (R Z4799 u8 8) u22 22) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2093,Z5377,Z2093,Z2093⟩,⟨Z2873,(R Z6590 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z593,Z4104,(R Z7492 u94 94),Z593⟩,⟨(R Z1437 u26 26),(R Z4895 u8 8),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2300 45),(R (R Z5494 u22 22) u42 42),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3096,(R Z6847 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,(R (R Z7055 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z988 u87 87),Z4498,Z7679,(R Z988 u87 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5043 u42 42),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),(R Z5728 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3674,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1137,(R Z4674 u42 42),Z7825,Z1137⟩,⟨(R Z1939 u102 102),(R Z5287 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u62 Z2736 62),(R Z6066 u94 94),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u1 Z414 1)⟩,⟨(R u90 Z1342 90),(R (R Z4819 u8 8) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2199,Z5400,Z2199,Z2199⟩,⟨Z2890,(R Z6739 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4218,(R Z7530 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1455 90),Z4940,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2326 109),(R Z5537 u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 Z3178 62),(R Z6883 u64 64),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7079,Z88⟩,⟨Z1004,Z4540,(R Z7735 u94 94),Z1004⟩,⟨(R Z1780 u102 102),(R Z5210 u22 22),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2628,(R (R Z5762 u42 42) u102 102),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z275 78),Z3760,(R (R Z7332 u16 16) u80 80),(R u78 Z275 78)⟩,⟨Z1157,(R Z4740 u8 8),Z1157,Z1157⟩,⟨Z2018,(R Z5318 u22 22),Z2018,Z2018⟩,⟨(R Z2809 u63 63),Z6354,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z500,(R Z4006 u8 8),Z7431,Z500⟩,⟨Z1382,(R (R Z4851 u8 8) u102 102),Z1382,Z1382⟩,⟨(R u43 Z2224 43),(R Z5443 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2988 90),Z6783,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4292 u42 42),(R Z7563 u64 64),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R Z1513 u94 94),(R (R Z4960 u22 22) u42 42),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5572 u42 42) u87 87),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z6937 u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z156,Z3559,(R Z7142 u94 94),Z156⟩,⟨Z1031,Z4574,(R Z7762 u64 64),Z1031⟩,⟨Z1856,(R Z5230 u87 87),Z1856,Z1856⟩,⟨Z2663,Z5797,Z2663,Z2663⟩⟩,⟨⟨(R Z324 u8 8),Z3813,(R (R Z7354 u16 16) u80 80),(R Z324 u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4776 u8 8) u102 102),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2052,Z5353,Z2052,Z2052⟩,⟨Z2846,Z6494,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z554 107),(R Z4036 u8 8),(R (R Z7460 u64 64) u94 94),(R u107 Z554 107)⟩,⟨Z1409,(R Z4871 u8 8),Z1409,Z1409⟩,⟨(R u43 Z2249 43),(R (R Z5465 u22 22) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3052,(R Z6805 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4348 u22 22) u42 42),(R Z7622 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,Z4995,Z1584,Z1584⟩,⟨(R u113 Z2507 113),Z5667,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z6979,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z7025,(R u65 Z25 65)⟩,⟨Z941,Z4470,Z7663,Z941⟩,⟨(R Z1646 u16 16),Z5025,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2528 49),Z5710,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z186,Z3619,(R Z7282 u64 64),Z186⟩,⟨(R Z1090 u87 87),Z4612,(R Z7788 u94 94),(R Z1090 u87 87)⟩,⟨Z1884,(R Z5271 u42 42),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z5854 u42 42),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z389,Z3861,(R (R (R Z7382 u16 16) u64 64) u80 80),Z389⟩,⟨(R u90 Z1281 90),(R (R Z4804 u8 8) u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2097 u102 102),Z5383,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2877,Z6637,Z2877,Z2877⟩⟩,⟨⟨Z606,Z4112,(R Z7503 u94 94),Z606⟩,⟨(R u90 Z1443 90),(R Z4923 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2309 45),(R Z5500 u22 22),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3101,(R Z6853 u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R (R Z7060 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z992,Z4516,Z7693,Z992⟩,⟨Z1678,(R Z5193 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2576 49),Z5735,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R (R (R Z7311 u16 16) u80 80) u94 94),(R u65 Z232 65)⟩,⟨Z1144,(R Z4679 u42 42),Z7834,Z1144⟩,⟨Z1959,Z5293,Z1959,Z1959⟩,⟨(R Z2757 u22 22),(R (R Z6242 u16 16) u80 80),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z455,Z3927,(R Z7402 u94 94),Z455⟩,⟨(R u90 Z1349 90),(R (R Z4823 u8 8) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2204,Z5409,Z2204,Z2204⟩,⟨(R u49 Z2902 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4232 u42 42),(R Z7536 u94 94),(R u109 Z657 109)⟩,⟨Z1464,(R Z4944 u102 102),Z1464,Z1464⟩,⟨(R u45 Z2331 45),(R (R Z5545 u42 42) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z6892 u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R Z7098 u94 94),(R u1 Z100 1)⟩,⟨Z1008,Z4556,(R (R Z7740 u64 64) u94 94),Z1008⟩,⟨(R u43 Z1789 43),(R (R Z5214 u22 22) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2642,(R Z5768 u42 42),Z2642,Z2642⟩⟩,⟨⟨Z285,Z3764,(R (R Z7336 u16 16) u80 80),Z285⟩,⟨Z1161,(R Z4744 u8 8),Z1161,Z1161⟩,⟨Z2025,(R Z5322 u22 22),Z2025,Z2025⟩,⟨(R u127 Z2815 127),Z6374,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4011 u8 8),Z7445,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1387,(R Z4855 u8 8),Z1387,Z1387⟩,⟨(R u107 Z2229 107),(R Z5449 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),Z6789,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4304,(R Z7588 u94 94),(R Z748 u16 16)⟩,⟨(R Z1517 u94 94),(R Z4967 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2482 u111 111),(R Z5578 u87 87),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u127 Z3295 127),Z6942,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z165,Z3578,Z7154,Z165⟩,⟨Z1036,Z4580,(R Z7767 u64 64),Z1036⟩,⟨Z1862,Z5249,Z1862,Z1862⟩,⟨Z2668,(R Z5803 u42 42),Z2668,Z2668⟩⟩,⟨⟨Z331,Z3820,(R (R Z7359 u16 16) u80 80),Z331⟩,⟨Z1241,(R Z4781 u8 8),Z1241,Z1241⟩,⟨Z2060,Z5360,Z2060,Z2060⟩,⟨Z2853,(R Z6534 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z559,Z4060,Z7470,Z559⟩,⟨Z1413,(R (R (R Z4877 u8 8) u42 42) u102 102),Z1413,Z1413⟩,⟨(R u107 Z2269 107),(R Z5469 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3074 u64 64),Z6813,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4357 u22 22),Z7636,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1599,Z4999,Z1599,Z1599⟩,⟨(R u113 Z2511 113),Z5673,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3324,Z6995,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,(R Z7003 u94 94),(R u1 Z4 1)⟩,⟨(R Z906 u22 22),(R Z4376 u87 87),Z7648,(R Z906 u22 22)⟩,⟨(R u127 Z1608 127),Z5008,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2516 113),(R Z5682 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z174,Z3591,(R Z7171 u64 64),Z174⟩,⟨Z1041,(R Z4598 u42 42),(R Z7774 u94 94),Z1041⟩,⟨Z1870,Z5255,Z1870,Z1870⟩,⟨Z2674,(R Z5819 u102 102),Z2674,Z2674⟩⟩,⟨⟨(R Z347 u87 87),Z3827,(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z347 u87 87)⟩,⟨Z1246,(R Z4789 u8 8),Z1246,Z1246⟩,⟨Z2080,Z5368,Z2080,Z2080⟩,⟨(R Z2865 u64 64),Z6558,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z585,Z4076,Z7479,Z585⟩,⟨Z1422,(R Z4884 u8 8),Z1422,Z1422⟩,⟨(R u107 Z2274 107),(R Z5476 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3083,Z6823,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7031,(R u65 Z30 65)⟩,⟨Z970,(R Z4484 u102 102),(R Z7672 u64 64),Z970⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5032 u102 102),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z5717 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z191,Z3641,(R (R (R Z7298 u16 16) u80 80) u94 94),Z191⟩,⟨Z1124,(R Z4630 u102 102),(R Z7802 u64 64),Z1124⟩,⟨Z1889,Z5278,Z1889,Z1889⟩,⟨(R u113 Z2718 113),Z5990,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3868,(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z400 u80 80)⟩,⟨Z1292,(R (R Z4809 u8 8) u22 22),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5390 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2883,Z6716,Z2883,Z2883⟩⟩,⟨⟨Z615,(R Z4200 u87 87),Z7514,Z615⟩,⟨Z1448,(R Z4929 u102 102),Z1448,Z1448⟩,⟨(R u109 Z2315 109),(R (R Z5526 u42 42) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6873 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z7068,(R u65 Z66 65)⟩,⟨Z997,Z4528,Z7719,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5199,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z5747,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3719,(R (R Z7317 u16 16) u80 80),Z247⟩,⟨Z1150,Z4700,Z7843,Z1150⟩,⟨Z1966,Z5303,Z1966,Z1966⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6265 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3976 u8 8),(R Z7410 u64 64),(R u90 Z488 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4842 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z5422 u22 22) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R (R Z6774 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z702 78),(R Z4254 u22 22),Z7552,(R u78 Z702 78)⟩,⟨Z1477,(R (R Z4952 u22 22) u87 87),Z1477,Z1477⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5553 u42 42) u87 87),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 Z3241 127),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3525,(R Z7119 u94 94),(R u65 Z125 65)⟩,⟨Z1019,(R Z4566 u42 42),Z7750,Z1019⟩,⟨(R u107 Z1828 107),(R Z5219 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,Z5779,Z2650,Z2650⟩⟩,⟨⟨Z314,Z3774,(R (R Z7341 u16 16) u80 80),Z314⟩,⟨Z1201,(R Z4768 u8 8),Z1201,Z1201⟩,⟨(R Z2044 u111 111),(R Z5330 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2827 127),Z6454,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4025 u8 8) u42 42),(R Z7453 u94 94),(R u43 Z525 43)⟩,⟨Z1394,(R (R Z4862 u8 8) u42 42),Z1394,Z1394⟩,⟨(R u107 Z2238 107),(R (R Z5456 u22 22) u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3033 107),Z6795,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4326 u22 22),(R Z7601 u94 94),(R (R Z773 u80 80) u111 111)⟩,⟨Z1573,(R (R Z4973 u42 42) u87 87),Z1573,Z1573⟩,⟨(R u49 Z2490 49),(R Z5657 u42 42),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 Z3300 127),(R Z6950 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R (R Z7008 u64 64) u94 94),(R u1 Z18 1)⟩,⟨Z922,(R Z4388 u87 87),(R Z7652 u94 94),Z922⟩,⟨(R u127 Z1617 127),(R Z5015 u42 42),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2520 113),Z5688,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z178,Z3602,(R (R Z7182 u16 16) u80 80),Z178⟩,⟨(R Z1065 u22 22),Z4605,(R Z7779 u94 94),(R Z1065 u22 22)⟩,⟨Z1876,Z5261,Z1876,Z1876⟩,⟨Z2678,(R Z5829 u102 102),Z2678,Z2678⟩⟩,⟨⟨(R Z351 u87 87),Z3831,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R Z351 u87 87)⟩,⟨(R Z1251 u87 87),(R Z4794 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2084,(R Z5374 u102 102),Z2084,Z2084⟩,⟨Z2870,(R Z6578 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z589,(R Z4092 u102 102),Z7483,Z589⟩,⟨Z1432,(R (R Z4890 u8 8) u42 42),Z1432,Z1432⟩,⟨(R u107 Z2278 107),(R (R Z5483 u22 22) u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3091,Z6843,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7044 u94 94),(R u1 Z37 1)⟩,⟨(R Z984 u87 87),(R Z4492 u42 42),Z7676,(R Z984 u87 87)⟩,⟨Z1669,Z5038,Z1669,Z1669⟩,⟨(R u113 Z2553 113),Z5722,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R (R Z7302 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1131,(R Z4652 u42 42),(R Z7822 u64 64),Z1131⟩,⟨(R u45 Z1899 45),Z5282,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2726 113),Z6046,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3876,(R (R Z7392 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1336 90),(R (R Z4816 u8 8) u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5394 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2887,(R Z6730 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u45 Z631 45),Z4212,Z7526,(R u45 Z631 45)⟩,⟨(R u90 Z1452 90),Z4934,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2323 109),(R Z5533 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),Z6878,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,Z7075,(R u65 Z70 65)⟩,⟨Z1001,Z4536,(R Z7729 u64 64),Z1001⟩,⟨(R Z1756 u42 42),Z5204,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2616 113),Z5757,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3756,(R (R Z7326 u16 16) u80 80),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1154,(R (R Z4736 u8 8) u22 22),(R Z7850 u64 64),Z1154⟩,⟨Z1996,(R Z5315 u22 22),Z1996,Z1996⟩,⟨Z2793,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2793,Z2793⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z3988 u8 8),(R Z7425 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1365,(R Z4846 u8 8),Z1365,Z1365⟩,⟨(R u43 Z2218 43),(R (R Z5426 u22 22) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2976 90),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4266,Z7558,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1503,(R Z4957 u22 22),Z1503,Z1503⟩,⟨Z2435,(R (R (R Z5560 u42 42) u87 87) u102 102),Z2435,Z2435⟩,⟨(R u127 Z3252 127),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R Z7138 u94 94),(R u65 Z130 65)⟩,⟨Z1024,Z4571,(R Z7758 u64 64),Z1024⟩,⟨Z1849,(R Z5226 u87 87),Z1849,Z1849⟩,⟨Z2660,(R (R Z5790 u42 42) u102 102),Z2660,Z2660⟩⟩,⟨⟨Z320,Z3799,(R (R Z7349 u16 16) u80 80),Z320⟩,⟨Z1219,(R Z4773 u8 8),Z1219,Z1219⟩,⟨Z2049,(R Z5336 u87 87),Z2049,Z2049⟩,⟨Z2841,Z6478,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R Z4030 u8 8),(R Z7457 u94 94),(R u107 Z547 107)⟩,⟨Z1403,(R (R Z4868 u8 8) u102 102),Z1403,Z1403⟩,⟨Z2242,(R Z5460 u22 22),Z2242,Z2242⟩,⟨(R u127 (R u107 Z3042 107) 127),Z6801,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z830,(R (R Z4340 u22 22) u102 102),Z7613,Z830⟩,⟨Z1578,Z4992,Z1578,Z1578⟩,⟨(R u49 Z2503 49),(R Z5664 u102 102),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3310,(R Z6973 u94 94),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z7018,(R u65 Z22 65)⟩,⟨(R u90 Z927 90),(R Z4404 u87 87),(R Z7657 u94 94),(R u90 Z927 90)⟩,⟨Z1627,(R Z5021 u102 102),Z1627,Z1627⟩,⟨(R u49 Z2525 49),Z5699,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,Z3615,Z7232,Z182⟩,⟨Z1077,Z4609,(R Z7784 u94 94),Z1077⟩,⟨Z1880,Z5268,Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z5844,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z3858,(R (R Z7375 u16 16) u80 80),Z383⟩,⟨(R Z1276 u26 26),(R (R Z4801 u8 8) u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2094,Z5378,Z2094,Z2094⟩,⟨Z2874,(R (R Z6598 u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨Z594,Z4105,Z7493,Z594⟩,⟨(R u90 Z1440 90),(R Z4898 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2301 45),(R (R Z5495 u22 22) u42 42),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3097,(R Z6849 u94 94),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R (R Z7056 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z989,Z4500,Z7682,Z989⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5044 u42 42),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2557 113),(R Z5729 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3677,(R (R Z7307 u16 16) u80 80),(R u65 Z225 65)⟩,⟨Z1140,(R Z4675 u42 42),(R Z7826 u64 64),Z1140⟩,⟨Z1950,(R Z5288 u102 102),Z1950,Z1950⟩,⟨(R u62 Z2742 62),Z6126,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨(R u90 Z1343 90),(R (R (R Z4820 u8 8) u42 42) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2201,(R Z5403 u42 42),Z2201,Z2201⟩,⟨Z2891,(R Z6747 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,(R Z7531 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1457,Z4941,Z1457,Z1457⟩,⟨(R u109 Z2327 109),(R Z5539 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z6885 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R Z7081 u64 64),(R u1 Z89 1)⟩,⟨Z1005,Z4542,(R Z7736 u94 94),Z1005⟩,⟨Z1781,(R Z5211 u22 22),Z1781,Z1781⟩,⟨Z2633,(R Z5763 u102 102),Z2633,Z2633⟩⟩,⟨⟨Z276,Z3761,(R (R Z7333 u16 16) u80 80),Z276⟩,⟨Z1158,(R Z4741 u8 8),Z1158,Z1158⟩,⟨Z2020,(R (R Z5319 u22 22) u102 102),Z2020,Z2020⟩,⟨Z2810,Z6358,Z2810,Z2810⟩⟩,⟨⟨(R u90 Z501 90),(R Z4008 u8 8),(R Z7433 u64 64),(R u90 Z501 90)⟩,⟨Z1383,(R Z4852 u8 8),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R Z5444 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2992 90),(R Z6784 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z724,Z4296,(R Z7569 u94 94),Z724⟩,⟨(R Z1514 u94 94),(R Z4961 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5573 u42 42) u87 87),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z6938,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3572,(R Z7143 u94 94),Z161⟩,⟨Z1032,Z4576,Z7763,Z1032⟩,⟨Z1857,(R Z5232 u87 87),Z1857,Z1857⟩,⟨Z2665,Z5798,Z2665,Z2665⟩⟩,⟨⟨(R Z325 u8 8),Z3816,(R (R Z7356 u16 16) u80 80),(R Z325 u8 8)⟩,⟨Z1238,(R (R Z4778 u8 8) u42 42),Z1238,Z1238⟩,⟨Z2054,Z5354,Z2054,Z2054⟩,⟨Z2847,Z6514,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z556 107),(R Z4038 u8 8),(R Z7467 u64 64),(R u107 Z556 107)⟩,⟨Z1410,(R Z4872 u8 8),Z1410,Z1410⟩,⟨(R u43 Z2250 43),(R Z5466 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3061,Z6806,Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4350 u22 22),Z7624,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1586,(R Z4996 u42 42),Z1586,Z1586⟩,⟨(R u113 Z2508 113),Z5668,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,(R Z6981 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7026 u64 64),(R u65 Z26 65)⟩,⟨Z954,Z4472,(R Z7666 u64 64),Z954⟩,⟨(R Z1647 u64 64),Z5026,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2529 49),(R Z5711 u42 42),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z187,Z3620,(R Z7286 u64 64),Z187⟩,⟨(R Z1091 u87 87),(R Z4624 u102 102),(R (R Z7790 u64 64) u94 94),(R Z1091 u87 87)⟩,⟨Z1885,Z5272,Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R Z5857 u42 42),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,Z3862,(R (R Z7383 u16 16) u80 80),Z391⟩,⟨(R u90 Z1283 90),(R (R (R Z4805 u8 8) u22 22) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2098 u102 102),(R Z5384 u42 42),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2878,(R Z6670 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z607,Z4190,Z7504,Z607⟩,⟨Z1444,Z4925,Z1444,Z1444⟩,⟨(R u45 Z2310 45),(R Z5503 u22 22),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3102,(R (R Z6855 u64 64) u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R Z7062 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z993,Z4518,(R Z7696 u64 64),Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5194 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),(R Z5738 u42 42),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7312 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1145 u94 94),(R Z4680 u42 42),(R Z7836 u64 64),(R Z1145 u94 94)⟩,⟨Z1961,Z5295,Z1961,Z1961⟩,⟨Z2764,(R (R Z6246 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z459,Z3962,Z7405,Z459⟩,⟨(R u90 Z1353 90),(R Z4838 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2205,Z5412,Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4236,(R (R Z7538 u64 64) u94 94),(R u109 Z659 109)⟩,⟨Z1466,(R Z4946 u42 42),Z1466,Z1466⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5546 u87 87),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 Z3183 62),(R Z6900 u64 64),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,Z7102,(R u65 Z115 65)⟩,⟨Z1009,(R Z4557 u102 102),Z7743,Z1009⟩,⟨Z1807,(R Z5215 u22 22),Z1807,Z1807⟩,⟨Z2645,Z5769,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z287 78),Z3765,(R (R Z7337 u16 16) u80 80),(R u78 Z287 78)⟩,⟨Z1162,(R (R Z4745 u8 8) u42 42),Z1162,Z1162⟩,⟨Z2028,(R Z5323 u22 22),Z2028,Z2028⟩,⟨Z2816,Z6378,Z2816,Z2816⟩⟩,⟨⟨(R u90 Z505 90),(R Z4012 u8 8),Z7447,(R u90 Z505 90)⟩,⟨Z1388,(R Z4856 u8 8),Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R Z5450 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3007 43),Z6790,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4314 u22 22) u87 87),Z7593,(R Z749 u16 16)⟩,⟨Z1518,(R Z4968 u87 87),Z1518,Z1518⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z5581 u87 87),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨(R u127 Z3296 127),Z6943,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3581,Z7163,(R Z166 u8 8)⟩,⟨Z1037,(R Z4590 u102 102),(R Z7770 u94 94),Z1037⟩,⟨Z1864,(R Z5250 u102 102),Z1864,Z1864⟩,⟨Z2669,(R Z5804 u42 42),Z2669,Z2669⟩⟩,⟨⟨Z333,Z3821,(R (R Z7360 u16 16) u80 80),Z333⟩,⟨Z1242,(R (R Z4784 u8 8) u22 22),Z1242,Z1242⟩,⟨Z2061,Z5363,Z2061,Z2061⟩,⟨Z2856,Z6542,Z2856,Z2856⟩⟩,⟨⟨Z565,(R Z4062 u22 22),Z7471,Z565⟩,⟨Z1418,(R (R Z4878 u8 8) u102 102),Z1418,Z1418⟩,⟨(R u107 Z2270 107),(R Z5470 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3075 u64 64),Z6819,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4358 u22 22),Z7637,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1601,Z5003,Z1601,Z1601⟩,⟨(R u113 Z2512 113),(R Z5674 u42 42),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z6997,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7004 u94 94),(R u1 Z5 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z4380 u87 87),Z7649,(R (R Z908 u22 22) u26 26)⟩,⟨Z1610,Z5009,Z1610,Z1610⟩,⟨(R u113 Z2517 113),(R Z5683 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3596,(R Z7172 u64 64),Z175⟩,⟨Z1042,(R Z4600 u42 42),(R (R Z7775 u64 64) u94 94),Z1042⟩,⟨Z1873,Z5258,Z1873,Z1873⟩,⟨Z2675,(R (R Z5823 u42 42) u102 102),Z2675,Z2675⟩⟩,⟨⟨Z348,Z3828,(R (R (R Z7365 u16 16) u80 80) u94 94),Z348⟩,⟨Z1247,(R Z4790 u8 8),Z1247,Z1247⟩,⟨Z2081,Z5369,Z2081,Z2081⟩,⟨(R Z2866 u64 64),Z6562,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4080,Z7480,(R Z586 u16 16)⟩,⟨Z1423,(R Z4885 u8 8),Z1423,Z1423⟩,⟨(R u107 Z2275 107),(R Z5477 u22 22),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3085,Z6824,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R Z7033 u64 64),(R u65 Z32 65)⟩,⟨Z971,Z4486,Z7673,Z971⟩,⟨Z1656,(R Z5033 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2550 113),Z5718,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z192,Z3651,(R (R Z7299 u16 16) u80 80),Z192⟩,⟨Z1125,(R Z4632 u102 102),Z7803,Z1125⟩,⟨Z1890,(R Z5279 u42 42),Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R Z5994 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3873,(R (R Z7388 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1293,(R (R Z4810 u8 8) u22 22),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5391 u42 42) u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2884,(R Z6722 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R Z616 u80 80),Z4206,Z7517,(R Z616 u80 80)⟩,⟨Z1449,(R Z4931 u42 42),Z1449,Z1449⟩,⟨(R u109 Z2316 109),(R Z5527 u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z6874,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7070,(R u65 Z67 65)⟩,⟨Z998,(R Z4532 u42 42),Z7723,Z998⟩,⟨Z1731,Z5201,Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z5754,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3722,(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1151,Z4712,Z7844,Z1151⟩,⟨Z1967,Z5304,Z1967,Z1967⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z6269 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3982 u8 8),(R Z7414 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4843 u8 8) u42 42),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2214 43),(R (R (R Z5423 u22 22) u87 87) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z2947 62),(R (R Z6775 u16 16) u80 80),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4256 u22 22),Z7553,(R u78 Z715 78)⟩,⟨Z1489,(R Z4954 u22 22),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5555 u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 Z3242 127),(R (R Z6924 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,Z7123,(R u65 Z126 65)⟩,⟨Z1021,(R Z4568 u42 42),(R Z7753 u64 64),Z1021⟩,⟨(R u107 Z1830 107),(R Z5223 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,Z5780,Z2651,Z2651⟩⟩,⟨⟨Z315,Z3793,(R (R (R Z7342 u16 16) u64 64) u80 80),Z315⟩,⟨Z1206,(R (R Z4769 u8 8) u22 22),Z1206,Z1206⟩,⟨(R Z2046 u111 111),(R (R Z5332 u87 87) u102 102),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2830 127),(R Z6458 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4026 u8 8) u42 42),(R Z7454 u94 94),(R u43 Z531 43)⟩,⟨Z1395,(R Z4863 u8 8),Z1395,Z1395⟩,⟨(R u107 Z2239 107),(R Z5457 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3035 107),Z6796,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4328 u22 22),(R Z7602 u94 94),(R (R Z774 u80 80) u111 111)⟩,⟨Z1574,(R Z4974 u87 87),Z1574,Z1574⟩,⟨(R u49 Z2491 49),Z5658,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3307,Z6955,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z7009,(R u65 Z19 65)⟩,⟨(R u90 Z923 90),(R (R Z4392 u87 87) u102 102),(R Z7653 u94 94),(R u90 Z923 90)⟩,⟨(R Z1619 u87 87),Z5016,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),(R Z5693 u42 42),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z3610,(R (R Z7183 u16 16) u80 80),Z179⟩,⟨(R Z1067 u22 22),Z4606,(R (R Z7781 u64 64) u94 94),(R Z1067 u22 22)⟩,⟨Z1877,(R Z5262 u42 42),Z1877,Z1877⟩,⟨Z2679,(R Z5832 u102 102),Z2679,Z2679⟩⟩,⟨⟨(R Z352 u87 87),Z3832,(R (R Z7371 u16 16) u80 80),(R Z352 u87 87)⟩,⟨(R Z1252 u87 87),(R Z4795 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2085,Z5375,Z2085,Z2085⟩,⟨Z2871,(R Z6582 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z590 u16 16),Z4096,(R Z7485 u64 64),(R Z590 u16 16)⟩,⟨Z1433,(R (R Z4891 u8 8) u42 42),Z1433,Z1433⟩,⟨Z2294,(R (R Z5488 u22 22) u42 42),Z2294,Z2294⟩,⟨Z3093,Z6844,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3436,(R (R Z7053 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z985 u87 87),Z4494,(R Z7677 u64 64),(R Z985 u87 87)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5039,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z5726 u42 42) u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,(R (R Z7303 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1133,Z4656,Z7823,Z1133⟩,⟨(R u109 Z1930 109),(R Z5285 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z6054,Z2731,Z2731⟩⟩,⟨⟨(R Z405 u80 80),Z3877,(R (R Z7393 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1337 90),(R (R Z4817 u8 8) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5397 u42 42),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨(R u45 Z633 45),Z4214,Z7527,(R u45 Z633 45)⟩,⟨(R u90 Z1453 90),(R Z4937 u22 22),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2324 109),(R (R Z5534 u87 87) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),(R Z6880 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z7077,(R u65 Z71 65)⟩,⟨Z1002,Z4537,(R Z7733 u94 94),Z1002⟩,⟨Z1772,Z5205,Z1772,Z1772⟩,⟨(R u113 Z2617 113),Z5758,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3758,(R (R Z7329 u16 16) u80 80),(R (R Z272 u14 14) u22 22)⟩,⟨Z1155,(R (R Z4737 u8 8) u87 87),(R Z7851 u64 64),Z1155⟩,⟨Z2006,(R Z5316 u22 22),Z2006,Z2006⟩,⟨Z2797,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3996 u8 8) u87 87),Z7427,(R u78 Z498 78)⟩,⟨Z1371,(R Z4849 u8 8),Z1371,Z1371⟩,⟨(R u43 Z2222 43),(R (R Z5427 u22 22) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2982 90),Z6779,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4272,(R Z7560 u64 64),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1506,(R (R Z4958 u22 22) u102 102),Z1506,Z1506⟩,⟨(R Z2456 u64 64),(R (R Z5561 u87 87) u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 Z3255 127),Z6932,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R Z7139 u94 94),Z139⟩,⟨Z1027,Z4572,Z7759,Z1027⟩,⟨Z1850,(R (R Z5227 u87 87) u102 102),Z1850,Z1850⟩,⟨Z2661,(R Z5792 u102 102),Z2661,Z2661⟩⟩,⟨⟨(R Z321 u8 8),Z3800,(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z321 u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4774 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2050,(R Z5337 u87 87),Z2050,Z2050⟩,⟨Z2843,Z6486,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R Z4032 u8 8),(R Z7458 u94 94),(R u107 Z548 107)⟩,⟨Z1407,(R Z4869 u8 8),Z1407,Z1407⟩,⟨(R u43 Z2247 43),(R Z5461 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z6802,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4344 u22 22),Z7618,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,Z4993,Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z5665,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u126 126),Z6977,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7020,(R u65 Z23 65)⟩,⟨Z932,(R Z4408 u87 87),(R (R Z7659 u64 64) u94 94),Z932⟩,⟨Z1630,Z5022,Z1630,Z1630⟩,⟨(R u49 Z2526 49),Z5702,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z3616,(R Z7258 u94 94),Z184⟩,⟨Z1078,Z4610,(R (R Z7786 u64 64) u94 94),Z1078⟩,⟨Z1881,(R Z5269 u102 102),Z1881,Z1881⟩,⟨(R u49 Z2687 49),Z5847,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z385,Z3859,(R (R (R Z7376 u16 16) u64 64) u80 80),Z385⟩,⟨(R Z1278 u26 26),(R (R Z4802 u8 8) u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2095,Z5379,Z2095,Z2095⟩,⟨Z2875,(R Z6625 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z599,Z4107,Z7496,Z599⟩,⟨(R u90 Z1441 90),Z4921,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2306 45),(R (R Z5496 u22 22) u42 42),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3099,(R Z6850 u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R (R Z7058 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z990,Z4504,(R Z7684 u64 64),Z990⟩,⟨(R Z1676 u80 80),Z5048,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2558 113),(R Z5732 u42 42),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R (R Z7308 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1142 u94 94),(R Z4676 u42 42),(R Z7829 u64 64),(R Z1142 u94 94)⟩,⟨Z1955,(R Z5289 u102 102),Z1955,Z1955⟩,⟨(R u62 Z2748 62),(R Z6166 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3918 u87 87),Z7399,(R u65 Z440 65)⟩,⟨(R u90 Z1347 90),(R (R Z4821 u8 8) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2202,(R Z5404 u42 42),Z2202,Z2202⟩,⟨Z2892,(R (R Z6765 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4224 u102 102),(R Z7533 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1458,Z4942,Z1458,Z1458⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z5543 u87 87) u102 102),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R (R u62 Z3180 62) u64 64),Z6886,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R Z7086 u94 94),(R u1 Z91 1)⟩,⟨Z1006,Z4544,(R Z7737 u94 94),Z1006⟩,⟨(R Z1782 u102 102),(R Z5212 u22 22),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2636,(R Z5764 u102 102),Z2636,Z2636⟩⟩,⟨⟨(R u78 Z281 78),Z3762,(R (R (R Z7334 u16 16) u80 80) u94 94),(R u78 Z281 78)⟩,⟨Z1159,(R Z4742 u8 8),Z1159,Z1159⟩,⟨Z2021,(R Z5320 u22 22),Z2021,Z2021⟩,⟨(R Z2811 u63 63),Z6362,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4009 u8 8),Z7439,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1384,(R (R Z4853 u8 8) u42 42),Z1384,Z1384⟩,⟨(R u107 Z2226 107),(R (R Z5446 u22 22) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2993 u126 126),Z6786,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4298,Z7571,(R Z746 u16 16)⟩,⟨(R Z1515 u94 94),(R Z4962 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5574 u42 42) u87 87),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z6939,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3575,(R (R Z7144 u64 64) u94 94),(R Z162 u8 8)⟩,⟨Z1033,Z4577,(R Z7765 u64 64),Z1033⟩,⟨Z1858,Z5247,Z1858,Z1858⟩,⟨Z2666,Z5799,Z2666,Z2666⟩⟩,⟨⟨Z328,Z3817,(R (R Z7357 u16 16) u80 80),Z328⟩,⟨Z1239,(R Z4779 u8 8),Z1239,Z1239⟩,⟨Z2055,(R Z5357 u42 42),Z2055,Z2055⟩,⟨Z2850,Z6518,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z557 107),(R Z4040 u8 8),Z7468,(R u107 Z557 107)⟩,⟨Z1411,(R Z4873 u8 8),Z1411,Z1411⟩,⟨(R u43 Z2251 43),(R (R Z5467 u22 22) u42 42),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3067,(R Z6809 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4352 u22 22),(R Z7629 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,Z4997,Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z5669,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,(R Z6992 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,Z7027,(R u65 Z27 65)⟩,⟨Z959,Z4474,Z7667,Z959⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5029 u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z5712,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z188,Z3632,(R (R Z7293 u16 16) u80 80),Z188⟩,⟨Z1093,(R (R Z4625 u42 42) u102 102),(R Z7791 u94 94),Z1093⟩,⟨Z1886,Z5273,Z1886,Z1886⟩,⟨(R u113 Z2712 113),Z5863,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z392,Z3863,(R (R Z7384 u16 16) u80 80),Z392⟩,⟨(R u90 Z1284 90),(R (R Z4806 u8 8) u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2099 u102 102),Z5385,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2879,Z6674,Z2879,Z2879⟩⟩,⟨⟨(R Z612 u80 80),Z4192,Z7505,(R Z612 u80 80)⟩,⟨Z1445,Z4926,Z1445,Z1445⟩,⟨(R u45 Z2311 45),(R Z5521 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3103,(R Z6862 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R (R Z7064 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z994,Z4520,(R Z7701 u94 94),Z994⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5196,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R Z5739 u42 42),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R (R Z7314 u16 16) u80 80),(R u65 Z237 65)⟩,⟨(R Z1146 u94 94),(R Z4684 u42 42),Z7837,(R Z1146 u94 94)⟩,⟨Z1962,(R Z5298 u42 42),Z1962,Z1962⟩,⟨Z2773,(R (R Z6254 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3973 u8 8),Z7406,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4839 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2206,(R (R Z5419 u22 22) u87 87),Z2206,Z2206⟩,⟨(R u113 Z2928 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4238,Z7542,(R u109 Z660 109)⟩,⟨Z1467,Z4947,Z1467,Z1467⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5547 u87 87),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z6917 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z7106 u64 64),(R u65 Z116 65)⟩,⟨Z1014,(R Z4558 u102 102),Z7744,Z1014⟩,⟨(R u107 Z1815 107),(R (R Z5216 u22 22) u42 42),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,(R Z5774 u42 42),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z290 78),Z3767,(R (R Z7338 u16 16) u80 80),(R u78 Z290 78)⟩,⟨Z1164,(R Z4746 u8 8),Z1164,Z1164⟩,⟨Z2032,(R Z5324 u22 22),Z2032,Z2032⟩,⟨(R u127 Z2818 127),Z6386,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z512,(R Z4016 u8 8),Z7448,Z512⟩,⟨Z1391,(R Z4859 u8 8),Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R Z5451 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),(R Z6792 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z750,(R (R Z4316 u22 22) u87 87),(R Z7596 u64 64),Z750⟩,⟨(R u62 Z1523 62),(R Z4969 u87 87),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R (R Z2484 u80 80) u111 111),Z5653,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R u127 Z3297 127),(R Z6945 u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3582,Z7164,(R Z167 u8 8)⟩,⟨Z1038,(R Z4592 u102 102),(R Z7771 u94 94),Z1038⟩,⟨Z1866,(R Z5252 u42 42),Z1866,Z1866⟩,⟨Z2671,Z5808,Z2671,Z2671⟩⟩,⟨⟨Z335,Z3823,(R (R (R Z7361 u16 16) u64 64) u80 80),Z335⟩,⟨Z1243,(R (R Z4785 u8 8) u87 87),Z1243,Z1243⟩,⟨Z2063,Z5364,Z2063,Z2063⟩,⟨Z2859,Z6550,Z2859,Z2859⟩⟩,⟨⟨Z567,(R Z4064 u22 22),Z7474,Z567⟩,⟨Z1419,(R (R Z4879 u8 8) u102 102),Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R (R Z5473 u22 22) u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3076,(R Z6820 u94 94),Z3076,Z3076⟩⟩,⟨⟨Z883,(R Z4359 u22 22),(R Z7643 u94 94),Z883⟩,⟨(R u127 Z1602 127),(R Z5004 u102 102),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2513 113),Z5675,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,(R Z7000 u64 64),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R Z7005 u94 94),(R u1 Z8 1)⟩,⟨(R u90 Z920 90),(R Z4384 u87 87),Z7650,(R u90 Z920 90)⟩,⟨(R u127 Z1611 127),(R Z5013 u102 102),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2518 113),(R Z5684 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3598,(R (R Z7176 u16 16) u80 80),Z176⟩,⟨(R Z1063 u22 22),Z4602,(R Z7776 u94 94),(R Z1063 u22 22)⟩,⟨Z1874,Z5259,Z1874,Z1874⟩,⟨Z2676,(R (R Z5824 u42 42) u102 102),Z2676,Z2676⟩⟩,⟨⟨(R Z349 u87 87),Z3829,(R (R (R Z7366 u16 16) u80 80) u94 94),(R Z349 u87 87)⟩,⟨(R Z1249 u87 87),(R (R Z4791 u8 8) u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2082,Z5370,Z2082,Z2082⟩,⟨Z2868,(R Z6566 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z587 u16 16),Z4086,Z7481,(R Z587 u16 16)⟩,⟨Z1430,(R Z4886 u8 8),Z1430,Z1430⟩,⟨(R u107 Z2276 107),(R Z5478 u22 22),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,Z6834,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R Z7035 u64 64),(R u65 Z34 65)⟩,⟨Z982,Z4488,Z7674,Z982⟩,⟨Z1658,(R Z5036 u42 42),Z1658,Z1658⟩,⟨(R u113 Z2551 113),(R Z5719 u42 42),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z193,Z3653,(R (R Z7300 u16 16) u80 80),Z193⟩,⟨Z1127,(R Z4636 u102 102),(R Z7811 u64 64),Z1127⟩,⟨(R u45 Z1892 45),Z5280,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z6014,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z402,Z3874,(R (R Z7389 u16 16) u80 80),Z402⟩,⟨Z1306,(R (R Z4814 u8 8) u87 87),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5392 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,Z6724,Z2885,Z2885⟩⟩,⟨⟨(R Z617 u80 80),Z4208,(R Z7522 u94 94),(R Z617 u80 80)⟩,⟨(R u90 Z1450 90),Z4932,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2317 109),(R Z5529 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z6875,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R Z7073 u94 94),(R u65 Z68 65)⟩,⟨Z999,Z4533,Z7724,Z999⟩,⟨Z1754,(R Z5202 u42 42),Z1754,Z1754⟩,⟨(R u113 Z2605 113),(R Z5755 u42 42),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3733,(R (R Z7320 u16 16) u80 80),(R (R Z269 u8 8) u14 14)⟩,⟨Z1152,(R Z4734 u8 8),(R Z7845 u64 64),Z1152⟩,⟨Z1968,Z5307,Z1968,Z1968⟩,⟨Z2787,(R (R Z6270 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),(R Z3984 u8 8),Z7418,(R u78 Z492 78)⟩,⟨Z1360,(R Z4844 u8 8),Z1360,Z1360⟩,⟨(R u43 Z2216 43),(R (R Z5424 u22 22) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z2957 62),(R (R Z6776 u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4258 u87 87),(R Z7556 u64 64),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1490,(R Z4955 u22 22),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5556 u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 Z3244 127),(R (R Z6926 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R Z7128 u94 94),(R u65 Z127 65)⟩,⟨Z1022,Z4569,Z7754,Z1022⟩,⟨Z1837,(R Z5224 u87 87),Z1837,Z1837⟩,⟨Z2652,Z5783,Z2652,Z2652⟩⟩,⟨⟨Z317,Z3794,(R (R Z7345 u16 16) u80 80),Z317⟩,⟨Z1208,(R (R Z4770 u8 8) u87 87),Z1208,Z1208⟩,⟨(R Z2047 u111 111),(R (R Z5334 u42 42) u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2836 u87 87),Z6466,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4027 u8 8) u42 42),(R Z7455 u94 94),(R u107 Z542 107)⟩,⟨Z1397,(R Z4864 u8 8),Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R (R Z5458 u22 22) u42 42),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z6797 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4330 u22 22),(R (R Z7604 u64 64) u94 94),(R (R Z775 u80 80) u111 111)⟩,⟨Z1575,(R Z4976 u87 87),Z1575,Z1575⟩,⟨(R u49 Z2495 49),Z5659,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3308,(R Z6958 u64 64),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7010,(R u65 Z20 65)⟩,⟨(R u90 Z924 90),(R Z4396 u87 87),(R Z7654 u94 94),(R u90 Z924 90)⟩,⟨Z1625,Z5017,Z1625,Z1625⟩,⟨Z2522,(R Z5694 u42 42),Z2522,Z2522⟩⟩,⟨⟨Z180,Z3613,(R (R (R Z7187 u16 16) u64 64) u80 80),Z180⟩,⟨Z1068,Z4607,(R Z7782 u94 94),Z1068⟩,⟨Z1878,Z5263,Z1878,Z1878⟩,⟨Z2680,(R Z5838 u42 42),Z2680,Z2680⟩⟩,⟨⟨Z380,Z3845,(R (R Z7372 u16 16) u80 80),Z380⟩,⟨Z1254,(R Z4796 u8 8),Z1254,Z1254⟩,⟨Z2092,(R Z5376 u42 42),Z2092,Z2092⟩,⟨Z2872,(R Z6586 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R Z591 u16 16),(R Z4100 u42 42),(R Z7487 u64 64),(R Z591 u16 16)⟩,⟨(R Z1435 u26 26),(R Z4894 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2299 45),(R Z5489 u22 22),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3095,Z6845,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R (R Z7054 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z986,Z4496,Z7678,Z986⟩,⟨(R Z1673 u94 94),(R Z5042 u42 42),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2555 113),(R Z5727 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R (R Z7304 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1134,(R Z4673 u42 42),Z7824,Z1134⟩,⟨(R u109 Z1931 109),(R (R Z5286 u42 42) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z6062,Z2734,Z2734⟩⟩,⟨⟨Z406,Z3878,(R (R (R Z7394 u16 16) u64 64) u80 80),Z406⟩,⟨(R u90 Z1341 90),(R (R (R Z4818 u8 8) u87 87) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2198,Z5398,Z2198,Z2198⟩,⟨Z2889,Z6736,Z2889,Z2889⟩⟩,⟨⟨(R u45 Z634 45),Z4216,Z7528,(R u45 Z634 45)⟩,⟨(R u90 Z1454 90),(R Z4938 u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2325 109),(R (R Z5536 u42 42) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 Z3176 62),(R Z6882 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨Z87,Z3501,Z7078,Z87⟩,⟨Z1003,Z4539,(R Z7734 u94 94),Z1003⟩,⟨(R Z1779 u102 102),(R (R Z5208 u22 22) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2626,(R Z5761 u102 102),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3759,(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1156,(R Z4739 u8 8),(R Z7852 u64 64),Z1156⟩,⟨Z2017,(R Z5317 u22 22),Z2017,Z2017⟩,⟨(R Z2808 u63 63),(R Z6314 u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4004 u8 8),Z7429,(R u90 Z499 90)⟩,⟨Z1381,(R Z4850 u8 8),Z1381,Z1381⟩,⟨(R u43 Z2223 43),(R (R Z5428 u22 22) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2987 90),Z6781,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4280,Z7561,(R (R u78 Z722 78) u94 94)⟩,⟨Z1510,(R Z4959 u22 22),Z1510,Z1510⟩,⟨(R Z2457 u16 16),(R Z5567 u87 87),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z6934,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R Z7140 u94 94),Z141⟩,⟨Z1029,Z4573,Z7760,Z1029⟩,⟨Z1853,(R (R Z5229 u42 42) u87 87),Z1853,Z1853⟩,⟨Z2662,(R Z5796 u42 42),Z2662,Z2662⟩⟩,⟨⟨(R Z323 u8 8),Z3811,(R (R (R Z7353 u16 16) u80 80) u94 94),(R Z323 u8 8)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4775 u8 8),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2051,Z5352,Z2051,Z2051⟩,⟨Z2844,(R Z6490 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),(R Z4033 u8 8),(R Z7459 u94 94),(R u107 Z551 107)⟩,⟨Z1408,(R (R Z4870 u8 8) u42 42),Z1408,Z1408⟩,⟨(R u43 Z2248 43),(R Z5464 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),Z6803,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4346 u22 22) u42 42),Z7619,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1583,(R Z4994 u102 102),Z1583,Z1583⟩,⟨(R u113 Z2506 113),(R Z5666 u42 42),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z6978,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R Z7021 u64 64),(R u65 Z24 65)⟩,⟨Z936,(R Z4412 u87 87),Z7660,Z936⟩,⟨Z1636,(R Z5023 u42 42),Z1636,Z1636⟩,⟨(R u49 Z2527 49),(R Z5709 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z185,Z3618,(R (R Z7264 u64 64) u94 94),Z185⟩,⟨(R Z1089 u87 87),Z4611,(R Z7787 u94 94),(R Z1089 u87 87)⟩,⟨Z1882,Z5270,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z5853 u42 42),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z386,Z3860,(R (R Z7377 u16 16) u80 80),Z386⟩,⟨(R Z1279 u26 26),(R (R Z4803 u8 8) u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2096 u102 102),(R Z5382 u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2876,(R Z6626 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z605,Z4108,Z7502,Z605⟩,⟨(R u90 Z1442 90),(R Z4922 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2308 45),(R Z5499 u22 22),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3100,(R Z6851 u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R (R (R Z7059 u16 16) u80 80) u94 94),(R u1 Z44 1)⟩,⟨Z991,Z4514,(R Z7686 u64 64),Z991⟩,⟨(R (R Z1677 u80 80) u94 94),Z5051,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2574,Z5733,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R (R Z7310 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1143 u94 94),(R Z4678 u42 42),Z7833,(R Z1143 u94 94)⟩,⟨Z1956,(R Z5292 u42 42),Z1956,Z1956⟩,⟨(R u62 Z2751 62),(R (R Z6169 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z449 65),Z3926,Z7401,(R u65 Z449 65)⟩,⟨(R u90 Z1348 90),(R (R Z4822 u8 8) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2203,Z5408,Z2203,Z2203⟩,⟨Z2893,(R (R Z6766 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4228,(R Z7534 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1459,Z4943,Z1459,Z1459⟩,⟨Z2329,(R Z5544 u87 87),Z2329,Z2329⟩,⟨(R (R u62 Z3181 62) u64 64),Z6889,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,Z7091,(R u1 Z92 1)⟩,⟨Z1007,Z4554,(R Z7738 u94 94),Z1007⟩,⟨Z1784,(R Z5213 u22 22),Z1784,Z1784⟩,⟨Z2639,(R Z5765 u102 102),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z284 78),Z3763,(R (R Z7335 u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1160,(R (R Z4743 u8 8) u102 102),Z1160,Z1160⟩,⟨Z2022,(R (R Z5321 u22 22) u42 42),Z2022,Z2022⟩,⟨(R Z2812 u63 63),(R Z6366 u94 94),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4010 u8 8),(R Z7444 u94 94),(R u78 Z503 78)⟩,⟨Z1385,(R Z4854 u8 8),Z1385,Z1385⟩,⟨(R u107 Z2228 107),(R (R Z5448 u22 22) u42 42),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z6788,Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4300,Z7584,(R Z747 u16 16)⟩,⟨(R Z1516 u94 94),(R Z4963 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2478,(R Z5577 u87 87),Z2478,Z2478⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6941,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3577,(R Z7151 u64 64),(R Z164 u8 8)⟩,⟨Z1035,Z4579,Z7766,Z1035⟩,⟨Z1861,Z5248,Z1861,Z1861⟩,⟨Z2667,(R Z5802 u42 42),Z2667,Z2667⟩⟩,⟨⟨Z330,Z3818,(R (R Z7358 u16 16) u80 80),Z330⟩,⟨Z1240,(R Z4780 u8 8),Z1240,Z1240⟩,⟨Z2057,Z5358,Z2057,Z2057⟩,⟨Z2852,Z6522,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z558 107),Z4056,Z7469,(R u107 Z558 107)⟩,⟨Z1412,(R (R Z4876 u8 8) u102 102),Z1412,Z1412⟩,⟨(R u43 Z2252 43),(R Z5468 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3073 u64 64),Z6810,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4356 u22 22),Z7635,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1594 u63 63),Z4998,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2510 113),(R Z5672 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,Z6994,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3390,Z7028,(R u65 Z28 65)⟩,⟨Z960,Z4476,Z7668,Z960⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5030 u42 42) u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z5713,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z3635,(R (R Z7295 u16 16) u80 80),Z189⟩,⟨(R Z1094 u87 87),(R (R Z4626 u42 42) u102 102),(R (R Z7793 u64 64) u94 94),(R Z1094 u87 87)⟩,⟨Z1887,Z5274,Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z5974,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z395,Z3864,(R (R Z7385 u16 16) u80 80),Z395⟩,⟨(R u90 Z1286 90),(R (R (R Z4807 u8 8) u22 22) u42 42),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2100,Z5386,Z2100,Z2100⟩,⟨Z2880,Z6682,Z2880,Z2880⟩⟩,⟨⟨(R Z613 u80 80),(R Z4194 u22 22),Z7507,(R Z613 u80 80)⟩,⟨Z1446,Z4927,Z1446,Z1446⟩,⟨(R u45 Z2312 45),(R Z5522 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3104,Z6865,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R (R Z7065 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z995,(R Z4522 u102 102),Z7708,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5197,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5740 u42 42),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3694,(R (R Z7315 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R Z1147 u94 94),Z4694,(R Z7839 u64 64),(R Z1147 u94 94)⟩,⟨Z1964,(R Z5299 u42 42),Z1964,Z1964⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6255 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R Z3974 u8 8),Z7407,(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4840 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2210 43),(R (R Z5420 u22 22) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2937 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4240,(R Z7545 u64 64),(R u109 Z663 109)⟩,⟨Z1468,Z4948,Z1468,Z1468⟩,⟨(R u109 Z2356 109),(R Z5548 u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 Z3238 127),(R (R Z6918 u16 16) u80 80),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3522,(R Z7109 u94 94),(R u65 Z117 65)⟩,⟨Z1016,(R Z4560 u102 102),(R Z7747 u64 64),Z1016⟩,⟨(R u107 Z1819 107),(R Z5217 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z5775 u42 42),Z2647,Z2647⟩⟩,⟨⟨(R Z296 u102 102),Z3769,(R (R Z7339 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1167,(R Z4747 u8 8),Z1167,Z1167⟩,⟨Z2038,(R Z5328 u87 87),Z2038,Z2038⟩,⟨Z2819,Z6394,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4020 u8 8) u102 102),Z7450,(R u43 Z519 43)⟩,⟨Z1392,(R (R Z4860 u8 8) u102 102),Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R Z5454 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3028 107),Z6793,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z767,(R Z4322 u22 22),(R Z7599 u94 94),Z767⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4970 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R (R Z2485 u80 80) u111 111),Z5654,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨(R u127 Z3298 127),Z6947,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z172,Z3585,(R Z7166 u64 64),Z172⟩,⟨Z1039,Z4594,(R Z7772 u94 94),Z1039⟩,⟨Z1867,Z5253,Z1867,Z1867⟩,⟨Z2672,Z5811,Z2672,Z2672⟩⟩,⟨⟨Z341,Z3825,(R (R (R Z7362 u16 16) u80 80) u94 94),Z341⟩,⟨Z1244,(R Z4787 u8 8),Z1244,Z1244⟩,⟨Z2066,(R Z5365 u102 102),Z2066,Z2066⟩,⟨(R Z2861 u64 64),Z6553,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z573,(R Z4068 u87 87),Z7475,Z573⟩,⟨Z1420,(R (R Z4880 u8 8) u102 102),Z1420,Z1420⟩,⟨(R u107 Z2272 107),(R Z5474 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3077 u64 64),Z6821,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4360 u22 22),Z7644,(R (R Z904 u22 22) u26 26)⟩,⟨Z1604,(R Z5006 u42 42),Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z5677,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,(R Z7001 u94 94),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35346 ok35346)
