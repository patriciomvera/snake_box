import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33156 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215325) (lf 32791128174) (lf 3589)) (node (lf 41760395) (lf 17482178690124) (lf 41760395) (lf 41760395)) (node (lf 11056284949046298) (lf 58769448) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 108187) (lf 15972899016766) (lf 108187) (lf 108187))) (node (node (lf 5509489161) (lf 200005) (lf 12254904869930) (lf 5509489161)) (node (lf 5299825684777029154) (lf 14038120562704) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 101059) (lf 27696077876) (lf 101059) (lf 101059)) (node (lf 26511909) (lf 8175024672367624) (lf 26511909) (lf 26511909))) (node (node (lf 10611335695) (lf 218023) (lf 16798721301608) (lf 10611335695)) (node (lf 31856089765) (lf 21220572188) (lf 31856089765) (lf 31856089765)) (node (lf 14651005509) (lf 55617600) (lf 14651005509) (lf 14651005509)) (node (lf 17074789935) (lf 11703823127566) (lf 17074789935) (lf 17074789935))) (node (node (lf 7400970914441363) (lf 28505319452) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 23802501777) (lf 8948808938970142) (lf 23802501777) (lf 23802501777)) (node (lf 45651) (lf 29979912212) (lf 45651) (lf 45651)) (node (lf 33355371) (lf 15962810130452) (lf 33355371) (lf 33355371)))) (node (node (node (lf 83591) (lf 197927) (lf 12116660609060) (lf 83591)) (node (lf 5155429569463331854) (lf 65095288) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832938) (lf 26888671276) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 49759) (lf 11015016163336) (lf 49759) (lf 49759))) (node (node (lf 13763258682500) (lf 213327) (lf 12255710176304) (lf 13763258682500)) (node (lf 14105727525) (lf 8951006083193872) (lf 14105727525) (lf 14105727525)) (node (lf 7473132551373956) (lf 30089969718) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64869095) (lf 15961201102856) (lf 64869095) (lf 64869095))) (node (node (lf 23529856647) (lf 221567) (lf 23529856647) (lf 23529856647)) (node (lf 8468586027) (lf 23370685468) (lf 8468586027) (lf 8468586027)) (node (lf 16245364197516) (lf 28507678796) (lf 16245364197516) (lf 16245364197516)) (node (lf 64349875) (lf 13081970768910) (lf 64349875) (lf 64349875))) (node (node (lf 24333593221) (lf 30115938344) (lf 24333593221) (lf 24333593221)) (node (lf 12806028870802) (lf 14589757521950) (lf 12806028870802) (lf 12806028870802)) (node (lf 108183) (lf 55394384) (lf 108183) (lf 108183)) (node (lf 34290121918) (lf 25276530726) (lf 34290121918) (lf 34290121918)))) (node (node (node (lf 9710085) (lf 216367) (lf 8600951750447140) (lf 9710085)) (node (lf 30107054224) (lf 15412515321872) (lf 30107054224) (lf 30107054224)) (node (lf 8740695599) (lf 12805193364526) (lf 8740695599) (lf 8740695599)) (node (lf 52837) (lf 25274945544) (lf 52837) (lf 52837))) (node (node (lf 72205) (lf 221527) (lf 16791205093424) (lf 72205)) (node (lf 31590275755) (lf 14588952203288) (lf 31590275755) (lf 31590275755)) (node (lf 102985) (lf 48791610) (lf 102985) (lf 102985)) (node (lf 65393381) (lf 13490529011724) (lf 65393381) (lf 65393381))) (node (node (lf 10884489743) (lf 51191824) (lf 10884489743) (lf 10884489743)) (node (lf 14910508559) (lf 30089969692) (lf 14910508559) (lf 14910508559)) (node (lf 10892384841) (lf 33344778336) (lf 10892384841) (lf 10892384841)) (node (lf 33484557013) (lf 21513674772) (lf 33484557013) (lf 33484557013))) (node (node (lf 41759383) (lf 26221245494) (lf 41759383) (lf 41759383)) (node (lf 49638053) (lf 8953894180286494) (lf 49638053) (lf 49638053)) (node (lf 31765065) (lf 28362988580) (lf 31765065) (lf 31765065)) (node (lf 209815) (lf 22859013162) (lf 209815) (lf 209815)))) (node (node (node (lf 10228231) (lf 214327) (lf 16243073013798) (lf 10228231)) (node (lf 5263726381305709572) (lf 8737563386861584) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 5733016363415919646) (lf 8951422426589230) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 124651) (lf 12941577440264) (lf 124651) (lf 124651))) (node (node (lf 23257750155) (lf 207203) (lf 26355998788) (lf 23257750155)) (node (lf 14642600485) (lf 17062862815256) (lf 14642600485) (lf 14642600485)) (node (lf 14870436743304) (lf 15420031537216) (lf 14870436743304) (lf 14870436743304)) (node (lf 121453) (lf 8174887770284044) (lf 121453) (lf 121453))) (node (node (lf 21647137417) (lf 51195928) (lf 21647137417) (lf 21647137417)) (node (lf 13080368862350) (lf 55617564) (lf 13080368862350) (lf 13080368862350)) (node (lf 108227) (lf 15971274248200) (lf 108227) (lf 108227)) (node (lf 65400551) (lf 8596414117465108) (lf 65400551) (lf 65400551))) (node (node (lf 21649238665) (lf 32803) (lf 21649238665) (lf 21649238665)) (node (lf 10915272581735446) (lf 30089969704) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 63059) (lf 16795916888106) (lf 63059) (lf 63059)) (node (lf 215313) (lf 49365102) (lf 215313) (lf 215313))))) (node (node (node (node (lf 5639) (lf 210207) (lf 12941584780324) (lf 5639)) (node (lf 12803069781130) (lf 55617571) (lf 12803069781130) (lf 12803069781130)) (node (lf 25685227179) (lf 66649128) (lf 25685227179) (lf 25685227179)) (node (lf 8811378329097370) (lf 16798746208360) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 4757210232804084740) (lf 209221) (lf 13494294972458) (lf 4757210232804084740)) (node (lf 31050256007) (lf 37781520) (lf 31050256007) (lf 31050256007)) (node (lf 11428729413) (lf 33333243956) (lf 11428729413) (lf 11428729413)) (node (lf 61196965) (lf 25268625416) (lf 61196965) (lf 61196965))) (node (node (lf 4866635141830415366) (lf 207221) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25412586125) (lf 17063668104220) (lf 25412586125) (lf 25412586125)) (node (lf 5984586550283113540) (lf 65073216) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12886153763527726) (lf 13490529536014) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 7121154581) (lf 99868) (lf 7121154581) (lf 7121154581)) (node (lf 23802239120) (lf 21223205918) (lf 23802239120) (lf 23802239120)) (node (lf 42567) (lf 22053699108) (lf 42567) (lf 42567)) (node (lf 66975467) (lf 12254120535076) (lf 66975467) (lf 66975467)))) (node (node (node (lf 99979) (lf 207143) (lf 8175028430464036) (lf 99979)) (node (lf 7824008820896918) (lf 10464695169040) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8809174868251802) (lf 7895890987624492) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 115423) (lf 6273006981097480) (lf 115423) (lf 115423))) (node (node (lf 71179) (lf 201041) (lf 13494296545328) (lf 71179)) (node (lf 10421727417093156) (lf 8953892301238288) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 101959) (lf 53516342) (lf 101959) (lf 101959)) (node (lf 60657319) (lf 9776977157132) (lf 60657319) (lf 60657319))) (node (node (lf 6132957785691270) (lf 21915252752) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 6589009423) (lf 47212572) (lf 6589009423) (lf 6589009423)) (node (lf 106063) (lf 28508203086) (lf 106063) (lf 106063)) (node (lf 8813030826419378) (lf 16243066722318) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 12389946041476) (lf 15419380383788) (lf 12389946041476) (lf 12389946041476)) (node (lf 16655124874386) (lf 17475986554910) (lf 16655124874386) (lf 16655124874386)) (node (lf 126663) (lf 31733923948) (lf 126663) (lf 126663)) (node (lf 31769153) (lf 15965240741926) (lf 31769153) (lf 31769153)))) (node (node (node (lf 39129733) (lf 204081) (lf 6697147621204006) (lf 39129733)) (node (lf 26147) (lf 6555170228419600) (lf 26147) (lf 26147)) (node (lf 17062723119) (lf 14179586572334) (lf 17062723119) (lf 17062723119)) (node (lf 58983) (lf 21510544392) (lf 58983) (lf 58983))) (node (node (lf 10339228165) (lf 221531) (lf 16243076159538) (lf 10339228165)) (node (lf 8245948290520738) (lf 23125317656) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14112033289) (lf 27429214266) (lf 14112033289) (lf 14112033289)) (node (lf 17073763371208) (lf 6274107029604364) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 10884489737) (lf 21917363224) (lf 10884489737) (lf 10884489737)) (node (lf 25682075307) (lf 14045636759580) (lf 25682075307) (lf 25682075307)) (node (lf 10892382737) (lf 9639002118152) (lf 10892382737) (lf 10892382737)) (node (lf 17075377129684) (lf 5851895635134484) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 10878118077574) (lf 30107549750) (lf 10878118077574) (lf 10878118077574)) (node (lf 64318117) (lf 45636648) (lf 64318117) (lf 64318117)) (node (lf 56994505) (lf 15349988228134) (lf 56994505) (lf 56994505)) (node (lf 206089) (lf 13492681738288) (lf 206089) (lf 206089)))) (node (node (node (lf 39654023) (lf 215355) (lf 8176265649489958) (lf 39654023)) (node (lf 30783392389) (lf 11976533105680) (lf 30783392389) (lf 30783392389)) (node (lf 34275679903) (lf 33331671086) (lf 34275679903) (lf 34275679903)) (node (lf 124579) (lf 6204150064894984) (lf 124579) (lf 124579))) (node (node (lf 27560059533) (lf 207209) (lf 31187849296) (lf 27560059533)) (node (lf 23801976485) (lf 26883428376) (lf 23801976485) (lf 23801976485)) (node (lf 15971962423432) (lf 14183613110336) (lf 15971962423432) (lf 15971962423432)) (node (lf 25028547090476) (lf 8315762698642444) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 6203464102779016) (lf 42749980) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737021485) (lf 66649116) (lf 8737021485) (lf 8737021485)) (node (lf 15725791765) (lf 14521858017292) (lf 15725791765) (lf 15725791765)) (node (lf 127609) (lf 12942922768404) (lf 127609) (lf 127609))) (node (node (lf 56963733) (lf 14045667956808) (lf 56963733) (lf 56963733)) (node (lf 92312) (lf 14183076237352) (lf 92312) (lf 92312)) (node (lf 63003) (lf 15972895346736) (lf 63003) (lf 63003)) (node (lf 198933) (lf 16793095694398) (lf 198933) (lf 198933))))) (node (node (node (node (lf 4650039322884967428) (lf 218399) (lf 8596416264948772) (lf 4650039322884967428)) (node (lf 19528687039500) (lf 17483244043348) (lf 19528687039500) (lf 19528687039500)) (node (lf 25416263323) (lf 24204306476) (lf 25416263323) (lf 25416263323)) (node (lf 25475613) (lf 12938087766024) (lf 25475613) (lf 25475613))) (node (node (lf 4758337233298133508) (lf 214345) (lf 25277553706) (lf 4758337233298133508)) (node (lf 30913938566) (lf 26881331216) (lf 30913938566) (lf 30913938566)) (node (lf 5840189336935760900) (lf 15418152481846) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342725) (lf 16792820967432) (lf 64342725) (lf 64342725))) (node (node (lf 21378702983) (lf 215971) (lf 21378702983) (lf 21378702983)) (node (lf 6626779844921484) (lf 26862440476) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 27567950477) (lf 28506630216) (lf 27567950477) (lf 27567950477)) (node (lf 61984944) (lf 12941310576654) (lf 61984944) (lf 61984944))) (node (node (lf 11416119813) (lf 13770109259806) (lf 11416119813) (lf 11416119813)) (node (lf 5514450355327091730) (lf 17475986549790) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6165082517612825622) (lf 29975199786) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17488499299514) (lf 22053691428) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 68101) (lf 197931) (lf 25275965476) (lf 68101)) (node (lf 21650813585) (lf 10877012555792) (lf 21650813585) (lf 21650813585)) (node (lf 49640620) (lf 8952246791880748) (lf 49640620) (lf 49640620)) (node (lf 115297) (lf 10188757149704) (lf 115297) (lf 115297))) (node (node (lf 37558923) (lf 214357) (lf 25279126576) (lf 37558923)) (node (lf 5370334616419582986) (lf 13764315330584) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 27037191) (lf 55617590) (lf 27037191) (lf 27037191)) (node (lf 12674634408839240) (lf 6906326220285964) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 7259959083474566) (lf 21915258896) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14911036943) (lf 34124360732) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853485732878) (lf 33340059726) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16271067733) (lf 11291507836948) (lf 16271067733) (lf 16271067733))) (node (node (lf 14592727393412) (lf 13425308103726) (lf 14592727393412) (lf 14592727393412)) (node (lf 15717393941) (lf 27690310686) (lf 15717393941) (lf 15717393941)) (node (lf 111193) (lf 15346766466084) (lf 111193) (lf 111193)) (node (lf 199555) (lf 12117486886954) (lf 199555) (lf 199555)))) (node (node (node (lf 43326085) (lf 202035) (lf 12943195923494) (lf 43326085)) (node (lf 91811) (lf 11839088906256) (lf 91811) (lf 91811)) (node (lf 17062196791) (lf 45645870) (lf 17062196791) (lf 17062196791)) (node (lf 118501) (lf 6274106492733448) (lf 118501) (lf 118501))) (node (node (lf 10342373893) (lf 215393) (lf 15966838247474) (lf 10342373893)) (node (lf 88621) (lf 20417899544) (lf 88621) (lf 88621)) (node (lf 5912387943877872648) (lf 8951424037201978) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29152843) (lf 8174063136557068) (lf 29152843) (lf 29152843))) (node (node (lf 9575653213215752) (lf 21917368344) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25682075279) (lf 52465692) (lf 25682075279) (lf 25682075279)) (node (lf 13040392721) (lf 15346490689544) (lf 13040392721) (lf 13040392721)) (node (lf 17075373451444) (lf 11289879398420) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 19253271211028) (lf 34134096950) (lf 19253271211028) (lf 19253271211028)) (node (lf 32930876053) (lf 16804904) (lf 32930876053) (lf 32930876053)) (node (lf 65389273) (lf 28369310762) (lf 65389273) (lf 65389273)) (node (lf 206093) (lf 25279676466) (lf 206093) (lf 206093)))) (node (node (node (lf 43851399) (lf 211265) (lf 16789862916134) (lf 43851399)) (node (lf 15692243223684) (lf 24196966416) (lf 15692243223684) (lf 15692243223684)) (node (lf 17480431525022) (lf 14042952400948) (lf 17480431525022) (lf 17480431525022)) (node (lf 30724709) (lf 11700593513480) (lf 30724709) (lf 30724709))) (node (node (lf 7189451020506244) (lf 203117) (lf 16248984361064) (lf 7189451020506244)) (node (lf 25412589221) (lf 28494047256) (lf 25412589221) (lf 25412589221)) (node (lf 28089931) (lf 17482160576576) (lf 28089931) (lf 28089931)) (node (lf 31871310509) (lf 15968188289036) (lf 31871310509) (lf 31871310509))) (node (node (lf 12116140825736) (lf 26221245468) (lf 12116140825736) (lf 12116140825736)) (node (lf 8737020457) (lf 41439262) (lf 8737020457) (lf 8737020457)) (node (lf 32940337813) (lf 15349981412364) (lf 32940337813) (lf 32940337813)) (node (lf 13237654830239832) (lf 8597101312237588) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 56963721) (lf 52512328) (lf 56963721) (lf 56963721)) (node (lf 127128) (lf 15420568410152) (lf 127128) (lf 127128)) (node (lf 113355) (lf 29980457022) (lf 113355) (lf 113355)) (node (lf 211225) (lf 16793901000772) (lf 211225) (lf 211225))))) (node (node (node (node (lf 83589) (lf 202021) (lf 8174478674646052) (lf 83589)) (node (lf 10069194215795726) (lf 58769475) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25684698795) (lf 25009615916) (lf 25684698795) (lf 25684698795)) (node (lf 59095765) (lf 6202225919532040) (lf 59095765) (lf 59095765))) (node (node (lf 27017941637) (lf 212301) (lf 15965762920490) (lf 27017941637)) (node (lf 6587436553) (lf 27418204176) (lf 6587436553) (lf 6587436553)) (node (lf 28641168005) (lf 26862452790) (lf 28641168005) (lf 28641168005)) (node (lf 29151847) (lf 15961199517704) (lf 29151847) (lf 29151847))) (node (node (lf 27824824975) (lf 213919) (lf 27824824975) (lf 27824824975)) (node (lf 8316454338906252) (lf 15416273426460) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 31863442061) (lf 33338486856) (lf 31863442061) (lf 31863442061)) (node (lf 124531) (lf 11426520910862) (lf 124531) (lf 124531))) (node (node (lf 4974933053049678340) (lf 42810398) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 5516420955310408722) (lf 8949633572697118) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 126681) (lf 29977296946) (lf 126681) (lf 126681)) (node (lf 34291445439) (lf 16789606033444) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 18092549) (lf 207147) (lf 16792828307492) (lf 18092549)) (node (lf 21650550928) (lf 19344144400) (lf 21650550928) (lf 21650550928)) (node (lf 8740697655) (lf 12805191789614) (lf 8740697655) (lf 8740697655)) (node (lf 15491736383648) (lf 11428943645704) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 44899979) (lf 210263) (lf 8598067143015472) (lf 44899979)) (node (lf 5372024291182003210) (lf 10878095211544) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 52792967) (lf 17484844941366) (lf 52792967) (lf 52792967)) (node (lf 12674634408300584) (lf 11703822603276) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 6581132813) (lf 14044983498768) (lf 6581132813) (lf 6581132813)) (node (lf 8468059663) (lf 26862452764) (lf 8468059663) (lf 8468059663)) (node (lf 15283559959694) (lf 30120394836) (lf 15283559959694) (lf 15283559959694)) (node (lf 13096641922902068) (lf 12253580518420) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14430743) (lf 17068649934900) (lf 14430743) (lf 14430743)) (node (lf 47539877) (lf 8741138678726686) (lf 47539877) (lf 47539877)) (node (lf 23374361) (lf 29979920420) (lf 23374361) (lf 23374361)) (node (lf 205711) (lf 13491876431914) (lf 205711) (lf 205711)))) (node (node (node (lf 51726981) (lf 214325) (lf 13081977060390) (lf 51726981)) (node (lf 5262036981152760836) (lf 14175560028176) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8470158879) (lf 27426068526) (lf 8470158879) (lf 8470158879)) (node (lf 117411) (lf 8174062599686152) (lf 117411) (lf 117411))) (node (node (lf 4830535838627795972) (lf 221537) (lf 15968469307454) (lf 4830535838627795972)) (node (lf 6051088909) (lf 13764315349016) (lf 6051088909) (lf 6051088909)) (node (lf 29178038921) (lf 34140126266) (lf 29178038921) (lf 29178038921)) (node (lf 62248619) (lf 12942115361804) (lf 62248619) (lf 62248619))) (node (node (lf 23794622093) (lf 14594741413912) (lf 23794622093) (lf 23794622093)) (node (lf 25681546895) (lf 17482160576540) (lf 25681546895) (lf 25681546895)) (node (lf 43603) (lf 29979906056) (lf 43603) (lf 43603)) (node (lf 31254071) (lf 12941580586004) (lf 31254071) (lf 31254071))) (node (node (lf 40185493) (lf 48842298) (lf 40185493) (lf 40185493)) (node (lf 7395364375) (lf 26862452776) (lf 7395364375) (lf 7395364375)) (node (lf 65385113) (lf 15971283161130) (lf 65385113) (lf 65385113)) (node (lf 206095) (lf 26356039748) (lf 206095) (lf 206095)))) (node (node (node (lf 70153) (lf 219457) (lf 12117465915434) (lf 70153)) (node (lf 7392742919) (lf 12801166832656) (lf 7392742919) (lf 7392742919)) (node (lf 42966744112) (lf 7472854959427636) (lf 42966744112) (lf 42966744112)) (node (lf 28625477) (lf 8174887233413128) (lf 28625477) (lf 28625477))) (node (node (lf 73231) (lf 201071) (lf 13494539814974) (lf 73231)) (node (lf 31859235499) (lf 8953893374980120) (lf 31859235499) (lf 31859235499)) (node (lf 61710027) (lf 54041664) (lf 61710027) (lf 61710027)) (node (lf 31869737645) (lf 8600948529221644) (lf 31869737645) (lf 31869737645))) (node (node (lf 40708755) (lf 26894700572) (lf 40708755) (lf 40708755)) (node (lf 10700453750265896) (lf 6556271619103774) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 7755433910044820) (lf 29967834126) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65399513) (lf 25271771156) (lf 65399513) (lf 65399513))) (node (node (lf 7616011) (lf 14595952257100) (lf 7616011) (lf 7616011)) (node (lf 7932237339) (lf 15421642156072) (lf 7932237339) (lf 7932237339)) (node (lf 128735) (lf 31730792556) (lf 128735) (lf 128735)) (node (lf 218393) (lf 32791128144) (lf 218393) (lf 218393)))))) (node (node (node (node (node (lf 5637) (lf 217373) (lf 5992772710976548) (lf 5637)) (node (lf 49102491) (lf 54101582) (lf 49102491) (lf 49102491)) (node (lf 11056284949042202) (lf 17484844941352) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 128715) (lf 16247776925758) (lf 128715) (lf 128715))) (node (node (lf 9804456457) (lf 202053) (lf 8175029235770410) (lf 9804456457)) (node (lf 5299825134215644166) (lf 14175560040464) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 102083) (lf 28501387316) (lf 102083) (lf 102083)) (node (lf 62247653) (lf 8597237140579336) (lf 62247653) (lf 62247653))) (node (node (lf 10615529999) (lf 199029) (lf 10615529999) (lf 10615529999)) (node (lf 25413638797) (lf 21223193628) (lf 25413638797) (lf 25413638797)) (node (lf 10891856397) (lf 17483234322496) (lf 10891856397) (lf 10891856397)) (node (lf 12886153764588590) (lf 12253578945550) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 76309) (lf 17948) (lf 76309) (lf 76309)) (node (lf 46489261) (lf 12390729017374) (lf 46489261) (lf 46489261)) (node (lf 45639) (lf 15349983509524) (lf 45639) (lf 45639)) (node (lf 33355323) (lf 11429486808100) (lf 33355323) (lf 33355323)))) (node (node (node (lf 99975) (lf 200999) (lf 8174890991509540) (lf 99975)) (node (lf 25677872791) (lf 65111672) (lf 25677872791) (lf 25677872791)) (node (lf 8809175004832922) (lf 27425544236) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 48719) (lf 5780425768183816) (lf 48719) (lf 48719))) (node (node (lf 13764332424324) (lf 215375) (lf 8175030041076784) (lf 13764332424324)) (node (lf 14103628297) (lf 28491950096) (lf 14103628297) (lf 14103628297)) (node (lf 8036082504795268) (lf 32822) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198023) (lf 8600947992350728) (lf 61198023) (lf 61198023))) (node (node (lf 27824823943) (lf 203137) (lf 27824823943) (lf 27824823943)) (node (lf 6589011471) (lf 17065815596060) (lf 6589011471) (lf 6589011471)) (node (lf 16247378252940) (lf 30118297676) (lf 16247378252940) (lf 16247378252940)) (node (lf 65924851) (lf 13494287632398) (lf 65924851) (lf 65924851))) (node (node (lf 28628560517) (lf 83496) (lf 28628560517) (lf 28628560517)) (node (lf 16655125145250) (lf 15414394388510) (lf 16655125145250) (lf 16655125145250)) (node (lf 114375) (lf 58540112) (lf 114375) (lf 114375)) (node (lf 33354337) (lf 13079022697510) (lf 33354337) (lf 33354337)))) (node (node (node (lf 18098693) (lf 198961) (lf 12942122177574) (lf 18098693)) (node (lf 18979) (lf 17061789054992) (lf 18979) (lf 18979)) (node (lf 8740695583) (lf 8738529486074926) (lf 8740695583) (lf 8740695583)) (node (lf 54885) (lf 21510529032) (lf 54885) (lf 54885))) (node (node (lf 3896777227) (lf 210267) (lf 8600953361059888) (lf 3896777227)) (node (lf 25144678027) (lf 15413589069848) (lf 25144678027) (lf 25144678027)) (node (lf 11966648901) (lf 17479744651322) (lf 11966648901) (lf 11966648901)) (node (lf 61197001) (lf 21511577612) (lf 61197001) (lf 61197001))) (node (node (lf 6581131785) (lf 21917349912) (lf 6581131785) (lf 6581131785)) (node (lf 5444222897855681550) (lf 33317486620) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 13040393805) (lf 8953903038656608) (lf 13040393805) (lf 13040393805)) (node (lf 33484556981) (lf 16239310198804) (lf 33484556981) (lf 33484556981))) (node (node (lf 40185479) (lf 26894700598) (lf 40185479) (lf 40185479)) (node (lf 49638037) (lf 34132786206) (lf 49638037) (lf 49638037)) (node (lf 23368217) (lf 14522670142502) (lf 23368217) (lf 23368217)) (node (lf 222127) (lf 16790411339818) (lf 222127) (lf 222127)))) (node (node (node (lf 10231303) (lf 219447) (lf 25276505126) (lf 10231303)) (node (lf 24338844293) (lf 23123220496) (lf 24338844293) (lf 24338844293)) (node (lf 25684696735) (lf 8741140826210350) (lf 25684696735) (lf 25684696735)) (node (lf 120515) (lf 11425707740168) (lf 120515) (lf 120515))) (node (node (lf 27552717451) (lf 209251) (lf 15969274613828) (lf 27552717451)) (node (lf 14642600461) (lf 39878680) (lf 14642600461) (lf 14642600461)) (node (lf 15969948371080) (lf 17069305270336) (lf 15969948371080) (lf 15969948371080)) (node (lf 25028547102796) (lf 12943189107724) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 23794621065) (lf 17480959458328) (lf 23794621065) (lf 23794621065)) (node (lf 13080368860302) (lf 17483234322460) (lf 13080368860302) (lf 13080368860302)) (node (lf 124627) (lf 15972884860936) (lf 124627) (lf 124627)) (node (lf 66973427) (lf 12942117458964) (lf 66973427) (lf 66973427))) (node (node (lf 42283669) (lf 83520) (lf 42283669) (lf 42283669)) (node (lf 10915271640894486) (lf 33317486632) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 42523) (lf 29979926576) (lf 42523) (lf 42523)) (node (lf 216337) (lf 32798490740) (lf 216337) (lf 216337))))) (node (node (node (node (lf 9735) (lf 213279) (lf 11429465836580) (lf 9735)) (node (lf 19520230533132) (lf 55658068) (lf 19520230533132) (lf 19520230533132)) (node (lf 25685227163) (lf 23398997036) (lf 25685227163) (lf 25685227163)) (node (lf 113245) (lf 16798749354088) (lf 113245) (lf 113245))) (node (node (lf 4758337232222555140) (lf 209223) (lf 25277538346) (lf 4758337232222555140)) (node (lf 23397745798) (lf 17474107506704) (lf 23397745798) (lf 23397745798)) (node (lf 11428727301) (lf 34138553396) (lf 11428727301) (lf 11428727301)) (node (lf 64346853) (lf 15968187240456) (lf 64346853) (lf 64346853))) (node (node (lf 21378702987) (lf 209269) (lf 21378702987) (lf 21378702987)) (node (lf 31859235493) (lf 41434140) (lf 31859235493) (lf 31859235493)) (node (lf 5984022775292528652) (lf 66649152) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62247601) (lf 16239308625934) (lf 62247601) (lf 62247601))) (node (node (lf 11416121877) (lf 21918936094) (lf 11416121877) (lf 11416121877)) (node (lf 91699) (lf 14589757516830) (lf 91699) (lf 91699)) (node (lf 61011) (lf 29973626916) (lf 61011) (lf 61011)) (node (lf 66975419) (lf 25276006436) (lf 66975419) (lf 66975419)))) (node (node (node (lf 83603) (lf 208167) (lf 8315765919867940) (lf 83603)) (node (lf 7824008820896910) (lf 10464704606224) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25416264365) (lf 28499290156) (lf 25416264365) (lf 25416264365)) (node (lf 114383) (lf 12939161511944) (lf 114383) (lf 114383))) (node (node (lf 3938827) (lf 203089) (lf 25279111216) (lf 3938827)) (node (lf 10421727417093128) (lf 34129116176) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 20746823) (lf 14596199980086) (lf 20746823) (lf 20746823)) (node (lf 16936190446758) (lf 11015017211916) (lf 16936190446758) (lf 16936190446758))) (node (node (lf 7258857692533894) (lf 19344930832) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14911036967) (lf 24979729436) (lf 14911036967) (lf 14911036967)) (node (lf 14919441935) (lf 8951426721556558) (lf 14919441935) (lf 14919441935)) (node (lf 125557) (lf 25270213646) (lf 125557) (lf 125557))) (node (node (lf 14588969297028) (lf 45172268) (lf 14588969297028) (lf 14588969297028)) (node (lf 92725) (lf 7472852006637598) (lf 92725) (lf 92725)) (node (lf 102039) (lf 58540142) (lf 102039) (lf 102039)) (node (lf 51572699200) (lf 16240118650918) (lf 51572699200) (lf 51572699200)))) (node (node (node (lf 43324037) (lf 207153) (lf 12116929044518) (lf 43324037)) (node (lf 84643) (lf 10877021469712) (lf 84643) (lf 84643)) (node (lf 17062723103) (lf 14591905005614) (lf 17062723103) (lf 17062723103)) (node (lf 58987) (lf 16789062871048) (lf 58987) (lf 58987))) (node (node (lf 6047408653) (lf 207763) (lf 25279650866) (lf 6047408653)) (node (lf 8245123388097674) (lf 23393754136) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14114132489) (lf 7473268081597498) (lf 14114132489) (lf 14114132489)) (node (lf 120427) (lf 12941310052364) (lf 120427) (lf 120427))) (node (node (lf 9573450028423176) (lf 26212330520) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 23802500751) (lf 14183076237340) (lf 23802500751) (lf 23802500751)) (node (lf 13040393745) (lf 28361953288) (lf 13040393745) (lf 13040393745)) (node (lf 17075377129652) (lf 6203739358644244) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 78361) (lf 30115938358) (lf 78361) (lf 78361)) (node (lf 64318101) (lf 14042952394792) (lf 64318101) (lf 64318101)) (node (lf 65385173) (lf 15972892725286) (lf 65385173) (lf 65385173)) (node (lf 208137) (lf 23664304176) (lf 208137) (lf 208137)))) (node (node (node (lf 43848327) (lf 219451) (lf 13491326453798) (lf 43848327)) (node (lf 12392634598532) (lf 7259957187075088) (lf 12392634598532) (lf 12392634598532)) (node (lf 25684434078) (lf 34136980526) (lf 25684434078) (lf 25684434078)) (node (lf 8530729332999330) (lf 12942114313224) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27560057477) (lf 209257) (lf 31724722256) (lf 27560057477)) (node (lf 25413638827) (lf 7473126079240216) (lf 25413638827) (lf 25413638827)) (node (lf 104011) (lf 15420568410176) (lf 104011) (lf 104011)) (node (lf 25028545517612) (lf 13081970244620) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 11014615144584) (lf 42757148) (lf 11014615144584) (lf 11014615144584)) (node (lf 8737021481) (lf 21223198750) (lf 8737021481) (lf 8737021481)) (node (lf 6128983214411523140) (lf 14522663326732) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31780469) (lf 6697145205284884) (lf 31780469) (lf 31780469))) (node (node (lf 42283657) (lf 14183106911304) (lf 42283657) (lf 42283657)) (node (lf 127156) (lf 14595394670632) (lf 127156) (lf 127156)) (node (lf 6237280849675981850) (lf 15349991373874) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 202005) (lf 26348658756) (lf 202005) (lf 202005))))) (node (node (node (node (lf 69253) (lf 220447) (lf 6274522567693348) (lf 69253)) (node (lf 9998687764228108) (lf 17483252431956) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33738290867) (lf 15416273431596) (lf 33738290867) (lf 33738290867)) (node (lf 24422989) (lf 6905775927597064) (lf 24422989) (lf 24422989))) (node (node (lf 20573393543) (lf 216393) (lf 16792829880362) (lf 20573393543)) (node (lf 6587436581) (lf 8950593766330384) (lf 6587436581) (lf 6587436581)) (node (lf 28642218693) (lf 17067426214966) (lf 28642218693) (lf 28642218693)) (node (lf 64342693) (lf 13074975194120) (lf 64342693) (lf 64342693))) (node (node (lf 23526186631) (lf 217465) (lf 23526186631) (lf 23526186631)) (node (lf 8316454742348964) (lf 30089957404) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 31863445133) (lf 8951425916250184) (lf 31863445133) (lf 31863445133)) (node (lf 121008) (lf 12941579013134) (lf 121008) (lf 121008))) (node (node (lf 11422415381) (lf 14044987168798) (lf 11422415381) (lf 11422415381)) (node (lf 5516420955310679586) (lf 12803045880862) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 111315) (lf 28366159920) (lf 111315) (lf 111315)) (node (lf 130687) (lf 15964972306468) (lf 130687) (lf 130687)))) (node (node (node (lf 3412485) (lf 199979) (lf 15968194580516) (lf 3412485)) (node (lf 30241275545) (lf 19337852944) (lf 30241275545) (lf 30241275545)) (node (lf 25416001708) (lf 33331146796) (lf 25416001708) (lf 25416001708)) (node (lf 12391577405141072) (lf 8313700577454088) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 40704651) (lf 217429) (lf 16792831453232) (lf 40704651)) (node (lf 5372024291182269986) (lf 14039194286104) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5876288089845695494) (lf 17483234322486) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12674634408839208) (lf 10189294020620) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 7259959083209862) (lf 26210233360) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8468059687) (lf 24981304348) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853485730830) (lf 8953900622737486) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16271059509) (lf 11428946791444) (lf 16271059509) (lf 16271059509))) (node (node (lf 14592728181380) (lf 23396646958) (lf 14592728181380) (lf 14592728181380)) (node (lf 15717386773) (lf 7895889108576286) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 14522669618212) (lf 25473621) (lf 25473621)) (node (lf 199939) (lf 12254925841450) (lf 199939) (lf 199939)))) (node (node (node (lf 51714693) (lf 205107) (lf 12254367999014) (lf 51714693)) (node (lf 84517) (lf 19341529104) (lf 84517) (lf 84517)) (node (lf 8471207455) (lf 17478134038574) (lf 8471207455) (lf 8471207455)) (node (lf 120549) (lf 12941309003784) (lf 120549) (lf 120549))) (node (node (lf 10346576397) (lf 217441) (lf 8600953629495346) (lf 10346576397)) (node (lf 6588487205) (lf 15413589077016) (lf 6588487205) (lf 6588487205)) (node (lf 31325523653) (lf 30113579066) (lf 31325523653) (lf 31325523653)) (node (lf 29152811) (lf 12941578488844) (lf 29152811) (lf 29152811))) (node (node (lf 9575653213214728) (lf 20418691096) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25681548967) (lf 14595931543580) (lf 25681548967) (lf 25681548967)) (node (lf 13040390673) (lf 15346759126024) (lf 13040390673) (lf 13040390673)) (node (lf 126583) (lf 8174064210298900) (lf 126583) (lf 126583))) (node (node (lf 19253271211016) (lf 34142485558) (lf 19253271211016) (lf 19253271211016)) (node (lf 8597930391455892) (lf 26862447656) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 59093657) (lf 15349989276714) (lf 59093657) (lf 59093657)) (node (lf 208141) (lf 16241729263666) (lf 208141) (lf 208141)))) (node (node (node (lf 52240007) (lf 213313) (lf 15965227634726) (lf 52240007)) (node (lf 8034429470852228) (lf 19344157712) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 34141461662) (lf 14180391878708) (lf 34141461662) (lf 34141461662)) (node (lf 27576901) (lf 12942919622664) (lf 27576901) (lf 27576901))) (node (node (lf 14041896524426) (lf 207213) (lf 31187852392) (lf 14041896524426)) (node (lf 23264578189) (lf 8951419473799192) (lf 23264578189) (lf 23264578189)) (node (lf 54368971) (lf 14596199980096) (lf 54368971) (lf 54368971)) (node (lf 62245581) (lf 16243066198028) (lf 62245581) (lf 62245581))) (node (node (lf 12116140824712) (lf 42762268) (lf 12116140824712) (lf 12116140824712)) (node (lf 6588486161) (lf 23126890526) (lf 6588486161) (lf 6588486161)) (node (lf 29718055573) (lf 14522663851022) (lf 29718055573) (lf 29718055573)) (node (lf 65400565) (lf 12943191204884) (lf 65400565) (lf 65400565))) (node (node (lf 7610840062175368) (lf 52528712) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 65104024) (lf 53516328) (lf 65104024) (lf 65104024)) (node (lf 128733) (lf 29982029892) (lf 128733) (lf 128733)) (node (lf 213273) (lf 31180509264) (lf 213273) (lf 213273))))) (node (node (node (node (lf 99973) (lf 204069) (lf 6274934884556836) (lf 99973)) (node (lf 10069198377858070) (lf 58820192) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25684694683) (lf 45121580) (lf 25684694683) (lf 25684694683)) (node (lf 59095757) (lf 12938356202504) (lf 59095757) (lf 59095757))) (node (node (lf 27017945737) (lf 215373) (lf 8600952555753514) (lf 27017945737)) (node (lf 14105727527) (lf 8950868644239376) (lf 14105727527) (lf 14105727527)) (node (lf 30791801541) (lf 27400372278) (lf 30791801541) (lf 30791801541)) (node (lf 27577895) (lf 16236078473224) (lf 27577895) (lf 27577895))) (node (node (lf 27829019279) (lf 210303) (lf 27829019279) (lf 27829019279)) (node (lf 8316454742345868) (lf 45111324) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 31867640461) (lf 8953899817431112) (lf 31867640461) (lf 31867640461)) (node (lf 30729779) (lf 12942115886094) (lf 30729779) (lf 30729779))) (node (node (lf 24333593235) (lf 51199006) (lf 24333593235) (lf 24333593235)) (node (lf 25146254995) (lf 13765120655390) (lf 25146254995) (lf 25146254995)) (node (lf 111255) (lf 58554528) (lf 111255) (lf 111255)) (node (lf 34291182814) (lf 11704633152550) (lf 34291182814) (lf 34291182814)))) (node (node (node (lf 5511685) (lf 208171) (lf 13078733290532) (lf 5511685)) (node (lf 30107057304) (lf 13763241588752) (lf 30107057304) (lf 30107057304)) (node (lf 8740697647) (lf 17065815600174) (lf 8740697647) (lf 8740697647)) (node (lf 15491736383648) (lf 11703821554696) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 44906123) (lf 213335) (lf 8176266991667248) (lf 44906123)) (node (lf 25144679083) (lf 7892177451498520) (lf 25144679083) (lf 25144679083)) (node (lf 60661447) (lf 65073206) (lf 60661447) (lf 60661447)) (node (lf 65393383) (lf 12253578421260) (lf 65393383) (lf 65393383))) (node (node (lf 10876100109) (lf 15415078076432) (lf 10876100109) (lf 10876100109)) (node (lf 14914706987) (lf 27400372252) (lf 14914706987) (lf 14914706987)) (node (lf 29850702990) (lf 8952252160589908) (lf 29850702990) (lf 29850702990)) (node (lf 13096848483985460) (lf 25274951700) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 14433815) (lf 47269428) (lf 14433815) (lf 14433815)) (node (lf 47539861) (lf 30106239006) (lf 47539861) (lf 47539861)) (node (lf 25473609) (lf 15349987703844) (lf 25473609) (lf 25473609)) (node (lf 206083) (lf 22858997802) (lf 206083) (lf 206083)))) (node (node (node (lf 6907426824589445) (lf 219445) (lf 13494293923878) (lf 6907426824589445)) (node (lf 5263726381306497570) (lf 14587878461456) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 17062194735) (lf 27694505006) (lf 17062194735) (lf 17062194735)) (node (lf 120551) (lf 11288276649992) (lf 120551) (lf 120551))) (node (node (lf 4830535840239196682) (lf 197987) (lf 16243347216446) (lf 4830535840239196682)) (node (lf 14641550885) (lf 14039194304536) (lf 14641550885) (lf 14641550885)) (node (lf 31325522569) (lf 14045636759616) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 8174475453420556) (lf 65918635) (lf 65918635))) (node (node (lf 21647138441) (lf 15415080173592) (lf 21647138441) (lf 21647138441)) (node (lf 6697148857535630) (lf 54041628) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 58963) (lf 15349980363784) (lf 58963) (lf 58963)) (node (lf 33353271) (lf 6907564244618260) (lf 33353271) (lf 33353271))) (node (node (lf 21649239689) (lf 51213370) (lf 21649239689) (lf 21649239689)) (node (lf 15986353703) (lf 27400372264) (lf 15986353703) (lf 15986353703)) (node (lf 63069) (lf 16246161070122) (lf 63069) (lf 63069)) (node (lf 208143) (lf 49365072) (lf 208143) (lf 208143)))) (node (node (node (lf 3359904263) (lf 220481) (lf 8174891796815914) (lf 3359904263)) (node (lf 7394315783) (lf 25002275856) (lf 7394315783) (lf 7394315783)) (node (lf 35395) (lf 26890768436) (lf 35395) (lf 35395)) (node (lf 28625445) (lf 12112910376968) (lf 28625445) (lf 28625445))) (node (node (lf 10607664651) (lf 203119) (lf 16793084141630) (lf 10607664651)) (node (lf 31855040141) (lf 34131213336) (lf 31855040141) (lf 31855040141)) (node (lf 54367883) (lf 17482429013056) (lf 54367883) (lf 54367883)) (node (lf 16317982808236) (lf 11015017736206) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 47000211) (lf 27431573532) (lf 47000211) (lf 47000211)) (node (lf 10699422554935312) (lf 11978412153886) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 8600134121530516) (lf 29972572180) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65393369) (lf 16243068295188) (lf 65393369) (lf 65393369))) (node (node (lf 15481371) (lf 14595960645708) (lf 15481371) (lf 15481371)) (node (lf 16524273195) (lf 55617576) (lf 16524273195) (lf 16524273195)) (node (lf 114331) (lf 31733938284) (lf 114331) (lf 114331)) (node (lf 220441) (lf 16248977021032) (lf 220441) (lf 220441)))))) (node (node (node (node (node (lf 9733) (lf 218397) (lf 6203878945082404) (lf 9733)) (node (lf 49100435) (lf 15421668114516) (lf 49100435) (lf 49100435)) (node (lf 11056284544029722) (lf 65073192) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 104091) (lf 29980417086) (lf 104091) (lf 104091))) (node (node (lf 9808650761) (lf 204101) (lf 8315766725174314) (lf 9808650761)) (node (lf 5299825683971458054) (lf 15412515340304) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 104131) (lf 8951423231895604) (lf 104131) (lf 104131)) (node (lf 64344805) (lf 13081969196040) (lf 64344805) (lf 64344805))) (node (node (lf 10615537167) (lf 202101) (lf 10615537167) (lf 10615537167)) (node (lf 31859237549) (lf 13765120637980) (lf 31859237549) (lf 31859237549)) (node (lf 14651005453) (lf 58769472) (lf 14651005453) (lf 14651005453)) (node (lf 12885122300288046) (lf 25274948622) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 11415071251) (lf 83484) (lf 11415071251) (lf 11415071251)) (node (lf 46489233) (lf 24200636446) (lf 46489233) (lf 46489233)) (node (lf 61017) (lf 22053692964) (lf 61017) (lf 61017)) (node (lf 32298555) (lf 11704364717092) (lf 32298555) (lf 32298555)))) (node (node (node (lf 75403) (lf 202023) (lf 8597103459721252) (lf 75403)) (node (lf 25677872783) (lf 66668158) (lf 25677872783) (lf 25677872783)) (node (lf 8809175004828826) (lf 27693980716) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 65119) (lf 5991532002289672) (lf 65119) (lf 65119))) (node (node (lf 13764334260870) (lf 216399) (lf 8597242509288496) (lf 13764334260870)) (node (lf 14105727497) (lf 30102568976) (lf 14105727497) (lf 14105727497)) (node (lf 8036632260609156) (lf 34124365878) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197991) (lf 5217064030575628) (lf 61197991) (lf 61197991))) (node (node (lf 27829018247) (lf 205185) (lf 27829018247) (lf 27829018247)) (node (lf 14911036971) (lf 45636636) (lf 14911036971) (lf 14911036971)) (node (lf 8318657665534092) (lf 33339535436) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 64874163) (lf 25270198286) (lf 64874163) (lf 64874163))) (node (node (lf 28635902613) (lf 99880) (lf 28635902613) (lf 28635902613)) (node (lf 16654319568018) (lf 17063668121630) (lf 16654319568018) (lf 16654319568018)) (node (lf 126687) (lf 31197053032) (lf 126687) (lf 126687)) (node (lf 33354305) (lf 13491339560998) (lf 33354305) (lf 33354305)))) (node (node (node (lf 18106885) (lf 201009) (lf 11704612181030) (lf 18106885)) (node (lf 20003) (lf 37763088) (lf 20003) (lf 20003)) (node (lf 17062723127) (lf 25010140206) (lf 17062723127) (lf 17062723127)) (node (lf 51747) (lf 15964429144072) (lf 51747) (lf 51747))) (node (node (lf 10342373899) (lf 212315) (lf 16791205108784) (lf 10342373899)) (node (lf 31590276779) (lf 39866392) (lf 31590276779) (lf 31590276779)) (node (lf 14114132549) (lf 7472855764734010) (lf 14114132549) (lf 14114132549)) (node (lf 33481411273) (lf 15964430192652) (lf 33481411273) (lf 33481411273))) (node (node (lf 10876099081) (lf 26212317208) (lf 10876099081) (lf 10876099081)) (node (lf 5444222897855679502) (lf 32796) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 10892384785) (lf 34150087776) (lf 10892384785) (lf 10892384785)) (node (lf 33484548789) (lf 21513690132) (lf 33484548789) (lf 33484548789))) (node (node (lf 41758355) (lf 27431573558) (lf 41758355) (lf 41758355)) (node (lf 64322229) (lf 45111336) (lf 64322229) (lf 64322229)) (node (lf 31765017) (lf 15348109172774) (lf 31765017) (lf 31765017)) (node (lf 198921) (lf 12255731147824) (lf 198921) (lf 198921)))) (node (node (node (lf 18632199) (lf 210235) (lf 16792828831782) (lf 18632199)) (node (lf 30783396517) (lf 8948669620967440) (lf 30783396517) (lf 30783396517)) (node (lf 34275686063) (lf 30110433326) (lf 34275686063) (lf 34275686063)) (node (lf 120483) (lf 8174200038640648) (lf 120483) (lf 120483))) (node (node (lf 23257750149) (lf 199017) (lf 16244152522820) (lf 23257750149)) (node (lf 14641547789) (lf 7472851201331224) (lf 14641547789) (lf 14641547789)) (node (lf 8177644761352328) (lf 52465728) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 25028547102764) (lf 12250878338060) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 23798817421) (lf 21918923804) (lf 23798817421) (lf 23798817421)) (node (lf 13080233331854) (lf 58769436) (lf 13080233331854) (lf 13080233331854)) (node (lf 108179) (lf 21511579148) (lf 108179) (lf 108179)) (node (lf 66973415) (lf 11702196261908) (lf 66973415) (lf 66973415))) (node (node (lf 40184457) (lf 34368) (lf 40184457) (lf 40184457)) (node (lf 10915272581729302) (lf 32808) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 63051) (lf 14525357128752) (lf 63051) (lf 63051)) (node (lf 218385) (lf 13494560786494) (lf 218385) (lf 218385))))) (node (node (node (node (lf 9739) (lf 215327) (lf 8174203796737060) (lf 9739)) (node (lf 9998687764228108) (lf 55617603) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33738816187) (lf 7190004517333036) (lf 33738816187) (lf 33738816187)) (node (lf 25475669) (lf 11013942417416) (lf 25475669) (lf 25475669))) (node (node (lf 4758337233296296964) (lf 211273) (lf 15968196153386) (lf 4758337233296296964)) (node (lf 30915776162) (lf 7191375148781584) (lf 30915776162) (lf 30915776162)) (node (lf 5840188786643076100) (lf 24981304374) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245573) (lf 16243065149448) (lf 62245573) (lf 62245573))) (node (node (lf 23526186635) (lf 203659) (lf 23526186635) (lf 23526186635)) (node (lf 31855037069) (lf 17475986537500) (lf 31855037069) (lf 31855037069)) (node (lf 5984586550283113484) (lf 7473132521691208) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 121064) (lf 16789064443918) (lf 121064) (lf 121064))) (node (node (lf 11415071237) (lf 26213903390) (lf 11415071237) (lf 11415071237)) (node (lf 7933291059) (lf 17063668116510) (lf 7933291059) (lf 7933291059)) (node (lf 36375) (lf 29974151206) (lf 36375) (lf 36375)) (node (lf 65922747) (lf 13078754262052) (lf 65922747) (lf 65922747)))) (node (node (node (lf 99987) (lf 214313) (lf 13081976536100) (lf 99987)) (node (lf 7824008820894862) (lf 7469551592681488) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25416001708) (lf 8951422158153772) (lf 25416001708) (lf 25416001708)) (node (lf 130783) (lf 6695219449309192) (lf 130783) (lf 130783))) (node (node (lf 11278859) (lf 211285) (lf 15968197726256) (lf 11278859)) (node (lf 87595) (lf 20411594776) (lf 87595) (lf 87595)) (node (lf 27041351) (lf 54041654) (lf 27041351) (lf 27041351)) (node (lf 119401) (lf 5780426305054732) (lf 119401) (lf 119401))) (node (node (lf 7259957204161670) (lf 26210220048) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8468585999) (lf 16804892) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485732934) (lf 30118821966) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16271074901) (lf 13075780500494) (lf 16271074901) (lf 16271074901))) (node (node (lf 14592728181394) (lf 51206188) (lf 14592728181394) (lf 14592728181394)) (node (lf 7126927893) (lf 26885001246) (lf 7126927893) (lf 7126927893)) (node (lf 126615) (lf 32804520052) (lf 126615) (lf 126615)) (node (lf 26405222006848) (lf 22322142246) (lf 26405222006848) (lf 26405222006848)))) (node (node (node (lf 51712645) (lf 197939) (lf 8174891259944998) (lf 51712645)) (node (lf 85667) (lf 21244165136) (lf 85667) (lf 85667)) (node (lf 8471211567) (lf 15416541872174) (lf 8471211567) (lf 8471211567)) (node (lf 54851) (lf 5851894024521736) (lf 54851) (lf 54851))) (node (node (lf 10342375949) (lf 211297) (lf 16792831977522) (lf 10342375949)) (node (lf 8245948021818506) (lf 12389923711000) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5912387943877872708) (lf 27697650746) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29153899) (lf 6907425731921932) (lf 29153899) (lf 29153899))) (node (node (lf 9575649051678728) (lf 13425302336536) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25682075303) (lf 14595394670620) (lf 25682075303) (lf 25682075303)) (node (lf 13040392777) (lf 29972566024) (lf 13040392777) (lf 13040392777)) (node (lf 17075377121460) (lf 12941312149524) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 19244814706696) (lf 83510) (lf 19244814706696) (lf 19244814706696)) (node (lf 32932981413) (lf 14592710305832) (lf 32932981413) (lf 32932981413)) (node (lf 56994457) (lf 14523476500522) (lf 56994457) (lf 56994457)) (node (lf 199949) (lf 15966582919216) (lf 199949) (lf 199949)))) (node (node (node (lf 52236935) (lf 197951) (lf 15965226049574) (lf 52236935)) (node (lf 15692245060258) (lf 23391656976) (lf 15692245060258) (lf 15692245060258)) (node (lf 34141467822) (lf 47213620) (lf 34141467822) (lf 34141467822)) (node (lf 117349) (lf 6696731277808648) (lf 117349) (lf 117349))) (node (node (lf 11839114384516) (lf 199021) (lf 49339472) (lf 11839114384516)) (node (lf 23801976461) (lf 27420301336) (lf 23801976461) (lf 23801976461)) (node (lf 20748875) (lf 17069842143296) (lf 20748875) (lf 20748875)) (node (lf 62248653) (lf 13494287108108) (lf 62248653) (lf 62248653))) (node (node (lf 12114126772360) (lf 51145756) (lf 12114126772360) (lf 12114126772360)) (node (lf 6589010449) (lf 13765120643102) (lf 6589010449) (lf 6589010449)) (node (lf 6128138514200037396) (lf 29979908108) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31779433) (lf 6908251439390740) (lf 31779433) (lf 31779433))) (node (node (lf 29167530633) (lf 14595423774792) (lf 29167530633) (lf 29167530633)) (node (lf 65104024) (lf 15420031537192) (lf 65104024) (lf 65104024)) (node (lf 114397) (lf 15971285258290) (lf 114397) (lf 114397)) (node (lf 205077) (lf 16244145182788) (lf 205077) (lf 205077))))) (node (node (node (node (lf 71301) (lf 198949) (lf 12942121653284) (lf 71301)) (node (lf 19528687036428) (lf 58769443) (lf 19528687036428) (lf 19528687036428)) (node (lf 25416259227) (lf 45116460) (lf 25416259227) (lf 25416259227)) (node (lf 24422941) (lf 9639001331720) (lf 24422941) (lf 24422941))) (node (node (lf 27017941639) (lf 221513) (lf 8598066337709098) (lf 27017941639)) (node (lf 5513169417) (lf 7262018771392528) (lf 5513169417) (lf 5513169417)) (node (lf 30789702341) (lf 48788534) (lf 30789702341) (lf 30789702341)) (node (lf 60132005) (lf 13074983058440) (lf 60132005) (lf 60132005))) (node (node (lf 27821153927) (lf 199555) (lf 27821153927) (lf 27821153927)) (node (lf 8315629705185420) (lf 20508) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 31867640517) (lf 30117249096) (lf 31867640517) (lf 31867640517)) (node (lf 118960) (lf 11426513046542) (lf 118960) (lf 118960))) (node (node (lf 4973805503337735172) (lf 14594742986782) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 5516420680164066322) (lf 8738527338591262) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 114393) (lf 29976772656) (lf 114393) (lf 114393)) (node (lf 33349183) (lf 16239850215460) (lf 33349183) (lf 33349183)))) (node (node (node (lf 5509637) (lf 203051) (lf 16243072489508) (lf 5509637)) (node (lf 30241275537) (lf 11976528377872) (lf 30241275537) (lf 30241275537)) (node (lf 49637548) (lf 34136456236) (lf 49637548) (lf 49637548)) (node (lf 30257033889) (lf 8595175556261896) (lf 30257033889) (lf 30257033889))) (node (node (lf 44898955) (lf 218453) (lf 6909217270168624) (lf 44898955)) (node (lf 5372023466279846922) (lf 14588952197144) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54366919) (lf 17072526508086) (lf 54366919) (lf 54366919)) (node (lf 12673603213496360) (lf 11291505739788) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 74257) (lf 19344949264) (lf 74257) (lf 74257)) (node (lf 6319525391) (lf 48788508) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853350202382) (lf 34145369166) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 13096848487663668) (lf 11703824700436) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 77335) (lf 45696558) (lf 77335) (lf 77335)) (node (lf 21181182010388) (lf 28495620126) (lf 21181182010388) (lf 21181182010388)) (node (lf 23374409) (lf 14523474927652) (lf 23374409) (lf 23374409)) (node (lf 201987) (lf 25277579306) (lf 201987) (lf 201987)))) (node (node (node (lf 43330181) (lf 207155) (lf 8175028698899494) (lf 43330181)) (node (lf 7125357093) (lf 19344150544) (lf 7125357093) (lf 7125357093)) (node (lf 17062196783) (lf 7261747920015406) (lf 17062196783) (lf 17062196783)) (node (lf 124645) (lf 6907425195051016) (lf 124645) (lf 124645))) (node (node (lf 4829408839209325572) (lf 218465) (lf 13494568126526) (lf 4829408839209325572)) (node (lf 6588487181) (lf 39873560) (lf 6588487181) (lf 6588487181)) (node (lf 31325523593) (lf 33334816826) (lf 31325523593) (lf 31325523593)) (node (lf 65919723) (lf 8174200575511564) (lf 65919723) (lf 65919723))) (node (node (lf 19499129481) (lf 13770107686936) (lf 19499129481) (lf 19499129481)) (node (lf 23533014671) (lf 15420568410140) (lf 23533014671) (lf 23533014671)) (node (lf 11827525788405776) (lf 14522662278152) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 33354359) (lf 6203876797598740) (lf 33354359) (lf 33354359))) (node (node (lf 19253271209992) (lf 14044994508858) (lf 19253271209992) (lf 19253271209992)) (node (lf 8470160935) (lf 27688) (lf 8470160935) (lf 8470160935)) (node (lf 65385161) (lf 14526160865322) (lf 65385161) (lf 65385161)) (node (lf 200975) (lf 16791485081650) (lf 200975) (lf 200975)))) (node (node (node (lf 43855495) (lf 215361) (lf 8600952018882598) (lf 43855495)) (node (lf 85543) (lf 13763241602064) (lf 85543) (lf 85543)) (node (lf 17480431525022) (lf 47218740) (lf 17480431525022) (lf 17480431525022)) (node (lf 27576869) (lf 6697143594672136) (lf 27576869) (lf 27576869))) (node (node (lf 14041895736452) (lf 209261) (lf 31724723308) (lf 14041895736452)) (node (lf 31855040165) (lf 30104666136) (lf 31855040165) (lf 31855040165)) (node (lf 61709003) (lf 15420836846656) (lf 61709003) (lf 61709003)) (node (lf 62245549) (lf 25269689356) (lf 62245549) (lf 62245549))) (node (node (lf 13380115) (lf 51150876) (lf 13380115) (lf 13380115)) (node (lf 8737020433) (lf 8948671500015646) (lf 8737020433) (lf 8737020433)) (node (lf 32939281045) (lf 29979909134) (lf 32939281045) (lf 32939281045)) (node (lf 65400553) (lf 13081972341780) (lf 65400553) (lf 65400553))) (node (node (lf 8141339) (lf 17481641819208) (lf 8141339) (lf 8141339)) (node (lf 95803) (lf 15420836846632) (lf 95803) (lf 95803)) (node (lf 113307) (lf 58554448) (lf 113307) (lf 113307)) (node (lf 214297) (lf 31717382224) (lf 214297) (lf 214297))))) (node (node (node (node (lf 71303) (lf 207141) (lf 12942926962724) (lf 71303)) (node (lf 10069198377858062) (lf 17484854656096) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33738815147) (lf 7191378906877996) (lf 33738815147) (lf 33738815147)) (node (lf 58043085) (lf 6694807132445704) (lf 58043085) (lf 58043085))) (node (node (lf 10464723799172) (lf 216397) (lf 16790399802410) (lf 10464723799172)) (node (lf 14103629321) (lf 7895474912664592) (lf 14103629321) (lf 14103629321)) (node (lf 28642216581) (lf 27669332022) (lf 28642216581) (lf 28642216581)) (node (lf 29150759) (lf 18282487816) (lf 29150759) (lf 29150759))) (node (node (lf 23529856651) (lf 211867) (lf 23529856651) (lf 23529856651)) (node (lf 89647) (lf 23368064028) (lf 89647) (lf 89647)) (node (lf 16247378252996) (lf 34143796296) (lf 16247378252996) (lf 16247378252996)) (node (lf 64875251) (lf 12942921195534) (lf 64875251) (lf 64875251))) (node (node (lf 28628560531) (lf 26886311976) (lf 28628560531) (lf 28628560531)) (node (lf 32664021683) (lf 14039999610910) (lf 32664021683) (lf 32664021683)) (node (lf 108231) (lf 28369829950) (lf 108231) (lf 108231)) (node (lf 17557085600958) (lf 12116950016038) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 9705989) (lf 212269) (lf 15964957614116) (lf 9705989)) (node (lf 30107057296) (lf 14038120544272) (lf 30107057296) (lf 30107057296)) (node (lf 8740697631) (lf 45640750) (lf 8740697631) (lf 8740697631)) (node (lf 30257297568) (lf 12116138418184) (lf 30257297568) (lf 30257297568))) (node (node (lf 53302923) (lf 214359) (lf 15966568226864) (lf 53302923)) (node (lf 31587130027) (lf 21246262296) (lf 31587130027) (lf 31587130027)) (node (lf 54365831) (lf 17488066179126) (lf 54365831) (lf 54365831)) (node (lf 61198025) (lf 25274947596) (lf 61198025) (lf 61198025))) (node (node (lf 6581132809) (lf 15419373043728) (lf 6581132809) (lf 6581132809)) (node (lf 14910510607) (lf 27669331996) (lf 14910510607) (lf 14910510607)) (node (lf 29850700942) (lf 33341632596) (lf 29850700942) (lf 29850700942)) (node (lf 33484564181) (lf 13078214245396) (lf 33484564181) (lf 33484564181))) (node (node (lf 14429703) (lf 51210292) (lf 14429703) (lf 14429703)) (node (lf 64318131) (lf 8952244912832542) (lf 64318131) (lf 64318131)) (node (lf 31769177) (lf 15971281588260) (lf 31769177) (lf 31769177)) (node (lf 207763) (lf 15965777612842) (lf 207763) (lf 207763)))) (node (node (node (lf 69127) (lf 210231) (lf 25276489766) (lf 69127)) (node (lf 5263725831013024772) (lf 15412515328016) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062194719) (lf 7895891256059950) (lf 17062194719) (lf 17062194719)) (node (lf 124647) (lf 8596275067897864) (lf 124647) (lf 124647))) (node (node (lf 4830535840238408708) (lf 202083) (lf 25550707774) (lf 4830535840238408708)) (node (lf 14641550861) (lf 14176633782296) (lf 14641550861) (lf 14641550861)) (node (lf 31329718921) (lf 14183076237376) (lf 31329718921) (lf 31329718921)) (node (lf 61707947) (lf 6274931663331340) (lf 61707947) (lf 61707947))) (node (node (lf 23794622089) (lf 15419375140888) (lf 23794622089) (lf 23794622089)) (node (lf 13080368862374) (lf 17482429013020) (lf 13080368862374) (lf 13080368862374)) (node (lf 42515) (lf 28355633160) (lf 42515) (lf 42515)) (node (lf 65400563) (lf 11427318352916) (lf 65400563) (lf 65400563))) (node (node (lf 42283671) (lf 28496930880) (lf 42283671) (lf 42283671)) (node (lf 10911423350197270) (lf 27669332008) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 47643) (lf 28364561450) (lf 47643) (lf 47643)) (node (lf 211217) (lf 31187877992) (lf 211217) (lf 211217)))) (node (node (node (lf 5507387911) (lf 222127) (lf 8597104265027626) (lf 5507387911)) (node (lf 13838868007) (lf 8949631693648912) (lf 13838868007) (lf 13838868007)) (node (lf 36419) (lf 7473129837336628) (lf 36419) (lf 36419)) (node (lf 30722629) (lf 12943188059144) (lf 30722629) (lf 30722629))) (node (node (lf 10607664647) (lf 205711) (lf 16793084156990) (lf 10607664647)) (node (lf 25413638821) (lf 21216902172) (lf 25413638821) (lf 25413638821)) (node (lf 8247326714725514) (lf 15421642156096) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074804303) (lf 5850795318192142) (lf 17074804303) (lf 17074804303))) (node (node (lf 47001235) (lf 27691621404) (lf 47001235) (lf 47001235)) (node (lf 10700453750265872) (lf 7893277768440862) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 8599858840176788) (lf 14522665423892) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17144231350488) (lf 16792824113172) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 15482395) (lf 15420594372684) (lf 15482395) (lf 15482395)) (node (lf 11052161375425562) (lf 17483234322472) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 108235) (lf 32807680116) (lf 108235) (lf 108235)) (node (lf 211229) (lf 31717383276) (lf 211229) (lf 211229)))))) (node (node (node (node (node (lf 34309) (lf 220445) (lf 6274247689784356) (lf 34309)) (node (lf 49100427) (lf 17070935568468) (lf 49100427) (lf 49100427)) (node (lf 25685227187) (lf 17488066179112) (lf 25685227187) (lf 25685227187)) (node (lf 128667) (lf 16797532743742) (lf 128667) (lf 128667))) (node (node (lf 9808654857) (lf 206149) (lf 13081978108970) (lf 9808654857)) (node (lf 5299825684776764422) (lf 17061789073424) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 100933) (lf 30112006196) (lf 100933) (lf 100933)) (node (lf 61196997) (lf 13494286059528) (lf 61196997) (lf 61196997))) (node (node (lf 4865508142411944966) (lf 205173) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 31856089741) (lf 14589757504540) (lf 31856089741) (lf 31856089741)) (node (lf 14649952781) (lf 17484844941376) (lf 14649952781) (lf 14649952781)) (node (lf 12886153764576302) (lf 13078212672526) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 11416119827) (lf 34332) (lf 11416119827) (lf 11416119827)) (node (lf 46488209) (lf 12803044305950) (lf 46488209) (lf 46488209)) (node (lf 45591) (lf 28363014180) (lf 45591) (lf 45591)) (node (lf 66975475) (lf 12116681580580) (lf 66975475) (lf 66975475)))) (node (node (node (lf 83595) (lf 204071) (lf 12943195399204) (lf 83595)) (node (lf 7821947101064334) (lf 66684542) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8809037429298330) (lf 8951009841290284) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 48671) (lf 6202638236395528) (lf 48671) (lf 48671))) (node (node (lf 13764334260868) (lf 221519) (lf 13081979681840) (lf 13764334260868)) (node (lf 10417878186084360) (lf 33323806736) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 8036632797480068) (lf 52465718) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 12938357251084) (lf 64868007) (lf 64868007))) (node (node (lf 27829026447) (lf 13420736819216) (lf 27829026447) (lf 27829026447)) (node (lf 8468586023) (lf 17478134029340) (lf 8468586023) (lf 8468586023)) (node (lf 16247378249868) (lf 34144844876) (lf 16247378249868) (lf 16247378249868)) (node (lf 65922739) (lf 15968188813326) (lf 65922739) (lf 65922739))) (node (node (lf 28635900549) (lf 15416291016748) (lf 28635900549) (lf 28635900549)) (node (lf 8527424074368146) (lf 41451550) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 114327) (lf 31730778220) (lf 114327) (lf 114327)) (node (lf 33342017) (lf 22322126886) (lf 33342017) (lf 33342017)))) (node (node (node (lf 37032581) (lf 203057) (lf 12942927487014) (lf 37032581)) (node (lf 22051) (lf 17474107488272) (lf 22051) (lf 22051)) (node (lf 8740691487) (lf 8949635720180782) (lf 8740691487) (lf 8740691487)) (node (lf 54887) (lf 16239307053064) (lf 54887) (lf 54887))) (node (node (lf 3896777221) (lf 215387) (lf 13081980206130) (lf 3896777221)) (node (lf 6556273527833738) (lf 7893139524179992) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 10890807817) (lf 26892341306) (lf 10890807817) (lf 10890807817)) (node (lf 65393353) (lf 16789063919628) (lf 65393353) (lf 65393353))) (node (node (lf 10884489741) (lf 13421544225816) (lf 10884489741) (lf 10884489741)) (node (lf 23802500775) (lf 34124365852) (lf 23802500775) (lf 23802500775)) (node (lf 13040393801) (lf 34156379256) (lf 13040393801) (lf 13040393801)) (node (lf 32943483573) (lf 16789066016788) (lf 32943483573) (lf 32943483573))) (node (node (lf 41758343) (lf 28505319478) (lf 41758343) (lf 41758343)) (node (lf 47532693) (lf 23370685480) (lf 47532693) (lf 47532693)) (node (lf 59093717) (lf 29979921446) (lf 59093717) (lf 59093717)) (node (lf 201993) (lf 25279152176) (lf 201993) (lf 201993)))) (node (node (node (lf 37556871) (lf 212283) (lf 6909215927991334) (lf 37556871)) (node (lf 30781295237) (lf 6556269740055568) (lf 30781295237) (lf 30781295237)) (node (lf 34275686047) (lf 8952247060316206) (lf 34275686047) (lf 34275686047)) (node (lf 124611) (lf 11425715604488) (lf 124611) (lf 124611))) (node (node (lf 27552717445) (lf 202089) (lf 26356014148) (lf 27552717445)) (node (lf 10562739784402956) (lf 7895063669542936) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 15971962424456) (lf 17481623703616) (lf 15971962424456) (lf 15971962424456)) (node (lf 12814616116631596) (lf 8175025209238540) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23798817417) (lf 26213891100) (lf 23798817417) (lf 23798817417)) (node (lf 90673) (lf 65073180) (lf 90673) (lf 90673)) (node (lf 109141) (lf 29972568076) (lf 109141) (lf 109141)) (node (lf 17488097961190) (lf 6274932737073172) (lf 17488097961190) (lf 17488097961190))) (node (node (lf 29165431433) (lf 99904) (lf 29165431433) (lf 29165431433)) (node (lf 65366681) (lf 34124365864) (lf 65366681) (lf 65366681)) (node (lf 38427) (lf 15349990849584) (lf 38427) (lf 38427)) (node (lf 220433) (lf 16243339876414) (lf 220433) (lf 220433))))) (node (node (node (node (lf 34323) (lf 217375) (lf 11429473700900) (lf 34323)) (node (lf 19528687039508) (lf 55674452) (lf 19528687039508) (lf 19528687039508)) (node (lf 25416263339) (lf 7893691964352556) (lf 25416263339) (lf 25416263339)) (node (lf 25475661) (lf 6272457225279496) (lf 25475661) (lf 25475661))) (node (node (lf 4758337233298133510) (lf 213321) (lf 16243074062378) (lf 4758337233298133510)) (node (lf 15828877395078) (lf 7472850127589392) (lf 15828877395078) (lf 15828877395078)) (node (lf 5840189336398889988) (lf 14593515615286) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245541) (lf 25268640776) (lf 62245541) (lf 62245541))) (node (node (lf 27821153931) (lf 214393) (lf 27821153931) (lf 27821153931)) (node (lf 31859235469) (lf 16797724) (lf 31859235469) (lf 31859235469)) (node (lf 31863445189) (lf 27432884296) (lf 31863445189) (lf 31863445189)) (node (lf 61984944) (lf 5851894829828110) (lf 61984944) (lf 61984944))) (node (node (lf 11422413333) (lf 21918941214) (lf 11422413333) (lf 11422413333)) (node (lf 7933290003) (lf 41446430) (lf 7933290003) (lf 7933290003)) (node (lf 60951) (lf 28364587050) (lf 60951) (lf 60951)) (node (lf 65918651) (lf 13491071125540) (lf 65918651) (lf 65918651)))) (node (node (node (lf 6836920372497540) (lf 216361) (lf 13494293399588) (lf 6836920372497540)) (node (lf 7824008685366414) (lf 20438855696) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 49640628) (lf 30109909036) (lf 49640628) (lf 49640628)) (node (lf 114335) (lf 6906325683415048) (lf 114335) (lf 114335))) (node (node (lf 11279883) (lf 212309) (lf 16243075635248) (lf 11279883)) (node (lf 7931189803) (lf 20417886232) (lf 7931189803) (lf 7931189803)) (node (lf 20745735) (lf 15421642156086) (lf 20745735) (lf 20745735)) (node (lf 16267907625) (lf 12939162560524) (lf 16267907625) (lf 16267907625))) (node (node (lf 7259959083474570) (lf 13421542128656) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14914708015) (lf 27676) (lf 14914708015) (lf 14914708015)) (node (lf 6020121941324106766) (lf 8952251355283534) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15733664309) (lf 16236883779598) (lf 15733664309) (lf 15733664309))) (node (node (lf 7471476828873860) (lf 12805194150958) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 15717393957) (lf 27421874206) (lf 15717393957) (lf 15717393957)) (node (lf 8670640303869078) (lf 32807665780) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 197891) (lf 16789874468902) (lf 197891) (lf 197891)))) (node (node (node (lf 39131781) (lf 199987) (lf 12116936908838) (lf 39131781)) (node (lf 87715) (lf 8947707548285968) (lf 87715) (lf 87715)) (node (lf 8471211551) (lf 17065815605294) (lf 8471211551) (lf 8471211551)) (node (lf 6381115388755739682) (lf 6203737748031496) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10346570253) (lf 213345) (lf 15966836662322) (lf 10346570253)) (node (lf 8245948290253962) (lf 24199063576) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5911824443228325896) (lf 28502960186) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28628523) (lf 11288805656588) (lf 28628523) (lf 28628523))) (node (node (lf 9575653213215756) (lf 20417889816) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 23802498703) (lf 17069305270300) (lf 23802498703) (lf 23802498703)) (node (lf 10891858449) (lf 14521856968712) (lf 10891858449) (lf 10891858449)) (node (lf 16868812368052) (lf 6907426805663764) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 9857674860046344) (lf 99894) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32932981397) (lf 47212584) (lf 32932981397) (lf 32932981397)) (node (lf 59093705) (lf 14523744937002) (lf 59093705) (lf 59093705)) (node (lf 203021) (lf 16791216646192) (lf 203021) (lf 203021)))) (node (node (node (lf 39657095) (lf 209815) (lf 22309019686) (lf 39657095)) (node (lf 15691169481860) (lf 12388849969168) (lf 15691169481860) (lf 15691169481860)) (node (lf 34141467806) (lf 25011713076) (lf 34141467806) (lf 34141467806)) (node (lf 28627557) (lf 11700585649160) (lf 28627557) (lf 28627557))) (node (node (lf 14038137640068) (lf 200045) (lf 32798468176) (lf 14038137640068)) (node (lf 31856089771) (lf 27688737816) (lf 31856089771) (lf 31856089771)) (node (lf 28088907) (lf 53516352) (lf 28088907) (lf 28088907)) (node (lf 62248621) (lf 25269673996) (lf 62248621) (lf 62248621))) (node (node (lf 12116140825740) (lf 25007256604) (lf 12116140825740) (lf 12116140825740)) (node (lf 8737021457) (lf 14589757509662) (lf 8737021457) (lf 8737021457)) (node (lf 6128983214411523092) (lf 14525347691532) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31779417) (lf 12114513125396) (lf 31779417) (lf 31779417))) (node (node (lf 56967833) (lf 15420049113160) (lf 56967833) (lf 56967833)) (node (lf 65104024) (lf 14595931543592) (lf 65104024) (lf 65104024)) (node (lf 113363) (lf 15972895871026) (lf 113363) (lf 113363)) (node (lf 206101) (lf 26348674116) (lf 206101) (lf 206101))))) (node (node (node (node (lf 75397) (lf 199973) (lf 11704343745572) (lf 75397)) (node (lf 81439) (lf 58803808) (lf 81439) (lf 81439)) (node (lf 33738290859) (lf 7894104281216044) (lf 33738290859) (lf 33738290859)) (node (lf 24418845) (lf 5991119685426184) (lf 24418845) (lf 24418845))) (node (node (lf 20573393541) (lf 211277) (lf 8176266186360874) (lf 20573393541)) (node (lf 14103629349) (lf 7895337473710096) (lf 14103629349) (lf 14103629349)) (node (lf 30791799493) (lf 17479744648246) (lf 30791799493) (lf 30791799493)) (node (lf 118375) (lf 13487292057608) (lf 118375) (lf 118375))) (node (node (lf 23529857679) (lf 201607) (lf 23529857679) (lf 23529857679)) (node (lf 8316454742348940) (lf 34124353564) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 29715958413) (lf 8952250549977160) (lf 29715958413) (lf 29715958413)) (node (lf 61984944) (lf 8174200843947022) (lf 61984944) (lf 61984944))) (node (node (lf 4974933052512019460) (lf 15419376713758) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420955041973266) (lf 25005945886) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 111303) (lf 28366684210) (lf 111303) (lf 111303)) (node (lf 6885977045520137278) (lf 22053706788) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 9703941) (lf 204075) (lf 25275980836) (lf 9703941)) (node (lf 30241272465) (lf 19341522960) (lf 30241272465) (lf 30241272465)) (node (lf 97855) (lf 24204830766) (lf 97855) (lf 97855)) (node (lf 30257297624) (lf 11291504691208) (lf 30257297624) (lf 30257297624))) (node (node (lf 53287563) (lf 221525) (lf 13080343903280) (lf 53287563)) (node (lf 5372024290913567754) (lf 39860248) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 60658375) (lf 58769462) (lf 60658375) (lf 60658375)) (node (lf 12674634408824872) (lf 11428944694284) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 2285640201) (lf 13770105589776) (lf 2285640201) (lf 2285640201)) (node (lf 14910510631) (lf 17479744648220) (lf 14910510631) (lf 14910510631)) (node (lf 29850703046) (lf 8741145926484052) (lf 29850703046) (lf 29850703046)) (node (lf 6705586425683814452) (lf 12116141563924) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 8139287) (lf 51207214) (lf 8139287) (lf 8139287)) (node (lf 49638067) (lf 8951420279105566) (lf 49638067) (lf 49638067)) (node (lf 31765077) (lf 15348108648484) (lf 31765077) (lf 31765077)) (node (lf 203659) (lf 13079559568426) (lf 203659) (lf 203659)))) (node (node (node (lf 51718789) (lf 208179) (lf 8597241167111206) (lf 51718789)) (node (lf 13569905189) (lf 13763241594896) (lf 13569905189) (lf 13569905189)) (node (lf 17062196767) (lf 7262022797924398) (lf 17062196767) (lf 17062196767)) (node (lf 117443) (lf 11288268785672) (lf 117443) (lf 117443))) (node (node (lf 4830534739116168196) (lf 220075) (lf 25550692414) (lf 4830534739116168196)) (node (lf 14642600491) (lf 25004373016) (lf 14642600491) (lf 14642600491)) (node (lf 31329718981) (lf 8953897938382906) (lf 31329718981) (lf 31329718981)) (node (lf 62248651) (lf 6274519346467852) (lf 62248651) (lf 62248651))) (node (node (lf 21647138445) (lf 14044985595928) (lf 21647138445) (lf 21647138445)) (node (lf 25681548943) (lf 53516316) (lf 25681548943) (lf 25681548943)) (node (lf 11828556983210000) (lf 15348101308424) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 31780407) (lf 6274245542300692) (lf 31780407) (lf 31780407))) (node (node (lf 21649239701) (lf 14594750326842) (lf 21649239701) (lf 21649239701)) (node (lf 8470160919) (lf 48788520) (lf 8470160919) (lf 8470160919)) (node (lf 56988313) (lf 28364546090) (lf 56988313) (lf 56988313)) (node (lf 203023) (lf 25550733374) (lf 203023) (lf 203023)))) (node (node (node (lf 52252295) (lf 217409) (lf 12942928535594) (lf 52252295)) (node (lf 7394316839) (lf 37776400) (lf 7394316839) (lf 7394316839)) (node (lf 17071665) (lf 7191379980619828) (lf 17071665) (lf 17071665)) (node (lf 30726757) (lf 12112902512648) (lf 30726757) (lf 30726757))) (node (node (lf 14041896524420) (lf 197999) (lf 16799277049964) (lf 14041896524420)) (node (lf 25412589197) (lf 33325903896) (lf 25412589197) (lf 25412589197)) (node (lf 53843595) (lf 17070110579776) (lf 53843595) (lf 53843595)) (node (lf 62233261) (lf 16792822016012) (lf 62233261) (lf 62233261))) (node (node (lf 13383187) (lf 26886311964) (lf 13383187) (lf 13383187)) (node (lf 8737018385) (lf 11978409532446) (lf 8737018385) (lf 8737018385)) (node (lf 8600134121530564) (lf 15349981936654) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65399529) (lf 13494289205268) (lf 65399529) (lf 65399529))) (node (node (lf 7616019) (lf 14183643782220) (lf 7616019) (lf 7616019)) (node (lf 8471209515) (lf 54041640) (lf 8471209515) (lf 8471209515)) (node (lf 114379) (lf 31197067368) (lf 114379) (lf 114379)) (node (lf 217369) (lf 41999440) (lf 217369) (lf 217369))))) (node (node (node (node (lf 75399) (lf 208165) (lf 6697147352768548) (lf 75399)) (node (lf 10069198377856014) (lf 17484863044704) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 6697975103968410) (lf 7472853885685804) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 30122813644) (lf 9776440286216) (lf 30122813644) (lf 30122813644))) (node (node (lf 7047339141565572) (lf 210255) (lf 6697286402335792) (lf 7047339141565572)) (node (lf 6587435529) (lf 27686640656) (lf 6587435529) (lf 6587435529)) (node (lf 8036632798268098) (lf 28476211254) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27037223) (lf 16785836384264) (lf 27037223) (lf 27037223))) (node (node (lf 27824823947) (lf 217471) (lf 27824823947) (lf 27824823947)) (node (lf 6589011495) (lf 12805191785500) (lf 6589011495) (lf 6589011495)) (node (lf 15145852569740) (lf 8739907902151756) (lf 15145852569740) (lf 15145852569740)) (node (lf 65923827) (lf 12943189632014) (lf 65923827) (lf 65923827))) (node (node (lf 28635900563) (lf 30107549736) (lf 28635900563) (lf 28635900563)) (node (lf 32664020627) (lf 14177439088670) (lf 32664020627) (lf 32664020627)) (node (lf 126675) (lf 29980442686) (lf 126675) (lf 126675)) (node (lf 34291170494) (lf 12254388970534) (lf 34291170494) (lf 34291170494)))) (node (node (node (lf 18094597) (lf 210223) (lf 15964959199268) (lf 18094597)) (node (lf 15414813339792) (lf 14175560022032) (lf 15414813339792) (lf 15414813339792)) (node (lf 17062723131) (lf 17478134033454) (lf 17062723131) (lf 17062723131)) (node (lf 30257295520) (lf 12253577372680) (lf 30257295520) (lf 30257295520))) (node (node (lf 7118946179815563) (lf 217431) (lf 23651196976) (lf 7118946179815563)) (node (lf 25144153739) (lf 20417892376) (lf 25144153739) (lf 25144153739)) (node (lf 8106588688450694) (lf 66649142) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481412297) (lf 13078212148236) (lf 33481412297) (lf 33481412297))) (node (node (lf 10876100105) (lf 42803216) (lf 10876100105) (lf 10876100105)) (node (lf 14914706983) (lf 28476211228) (lf 14914706983) (lf 14914706983)) (node (lf 15283559959694) (lf 34146942036) (lf 15283559959694) (lf 15283559959694)) (node (lf 33484564149) (lf 13490531108884) (lf 33484564149) (lf 33484564149))) (node (node (lf 40185491) (lf 17480966798388) (lf 40185491) (lf 40185491)) (node (lf 25414690453) (lf 33327476766) (lf 25414690453) (lf 25414690453)) (node (lf 25473561) (lf 15972892200996) (lf 25473561) (lf 25473561)) (node (lf 208131) (lf 16240655521834) (lf 208131) (lf 208131)))) (node (node (node (lf 3936775) (lf 213303) (lf 15968195104806) (lf 3936775)) (node (lf 5263726380768838660) (lf 37769232) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17062190623) (lf 28499814446) (lf 17062190623) (lf 17062190623)) (node (lf 118467) (lf 6203875186985992) (lf 118467) (lf 118467))) (node (node (lf 4830535840239196676) (lf 204131) (lf 16793103034430) (lf 4830535840239196676)) (node (lf 6588484109) (lf 14588952215576) (lf 6588484109) (lf 6588484109)) (node (lf 15971962424516) (lf 14595394670656) (lf 15971962424516) (lf 15971962424516)) (node (lf 17211606275242) (lf 12942920671244) (lf 17211606275242) (lf 17211606275242))) (node (node (lf 23798817423) (lf 42807320) (lf 23798817423) (lf 23798817423)) (node (lf 12118160657550) (lf 17070915889180) (lf 12118160657550) (lf 12118160657550)) (node (lf 109267) (lf 29966245896) (lf 109267) (lf 109267)) (node (lf 66974455) (lf 8174201649253396) (lf 66974455) (lf 66974455))) (node (node (lf 40185481) (lf 30107549760) (lf 40185481) (lf 40185481)) (node (lf 10915272581735462) (lf 28476211240) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 42571) (lf 29975174186) (lf 42571) (lf 42571)) (node (lf 213265) (lf 31724748908) (lf 213265) (lf 213265)))) (node (node (node (lf 3359904261) (lf 198981) (lf 12943196972074) (lf 3359904261)) (node (lf 5298136284355380230) (lf 13763241607184) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 38467) (lf 27427641396) (lf 38467) (lf 38467)) (node (lf 30722597) (lf 12250341467144) (lf 30722597) (lf 30722597))) (node (node (lf 6316368399) (lf 209263) (lf 16798721298512) (lf 6316368399)) (node (lf 23801973389) (lf 11978407427100) (lf 23801973389) (lf 23801973389)) (node (lf 105037) (lf 17070915889216) (lf 105037) (lf 105037)) (node (lf 17074802255) (lf 11291506264078) (lf 17074802255) (lf 17074802255))) (node (node (lf 47003283) (lf 28496930844) (lf 47003283) (lf 47003283)) (node (lf 10700453749739536) (lf 23395327006) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 8600133718083732) (lf 28369299476) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128635) (lf 13076585806868) (lf 128635) (lf 128635))) (node (node (lf 41760403) (lf 53577292) (lf 41760403) (lf 41760403)) (node (lf 11056284949046314) (lf 17072526508072) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 128723) (lf 15350799829054) (lf 128723) (lf 128723)) (node (lf 212253) (lf 16799269709932) (lf 212253) (lf 212253)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b49d2e253a38f27f8dcd8e2dcde8d48d3a74e63871339cae16885a61669cdd8dfc4ce72ba37e8e0c5a68c6637f1fa84ce72b8486159a3193e8c4ce72b90624109cc673b848632385060048fa21faa31a8ddc48616985613e8cd9601284a23e89d368dda37b8bd9cdd8ddc59a17c9d118dcce1674c636f2e48b5d8daceee3a563673778cd58d6e35a74b636303b85218d7c49a3908ee61d2803e0be85223548b5d8d6c4ce72b875a1d79c6274f921702ba2693e0cf8248551cf48691cd8d5c40e102805d8d4c48e4109062141801215a4f9b48b8f99738d06a8c89ce13d7cf5e008634f10288458d2cf660086347122863a14085061ea80c674986ae70f4a1f02884962876343240a2a328c894d28ac8f633e8ad22484a1f1e084e5134ca2a2878c11133c49613385a28a884ce1349cee3479d361719c2a744a33f1e0a309133c4ce744633348a90993fdc3a63e1cf863fd632f3f792118c9d0a248690698c3cd9a34c8dca32791da48a91b5606e31e1f9510b240894d3dbc0ee2d7479b23d892239c85e3442856f47e920d133c7821e69d3e133a32a74b8cfa3db8d1e74da30a70a8a42283981a1789cde15b8f618c2c49602886121354f63367848e0568a0e3d84f6f1e69d3e8ca9d2e33e88f612584da13885e2184861601880aa737856e70a9d36718848e0568d9e2838ad215a8922418922a43f479b1258d263db9d121e685e213662af038851d8a9cf9a8a3d22e4225107145851a00e8cb61674f7b34984963de4f6f34984963db8f7b1e484d93dbcd2613484968c28f6e18b80a21e484e13dbdcde8c29d36367856e123879a184a32a70a9d2e0568a0e33c8f6374a856915bdcde1349cee1929d39133e2ae16884ce74fa30a3de44cf1d5849613384e202a9c6200ba33215b87ea1d8a2a5133e2ae8cba2ae1688d1e8c39cde1349d363499d3e8c984ce3368ca21d5a32a74b88f68cc849601f815a2838dce47691e23d88f6e418910615a892218ea28e2b38ad21479c6200f83618cecf8247a633748a90418ccc48e737a30f8c3a2ad15bc7561349cee125856e16884da1358d1e0289d361719c2915bc756125856e347a30a136456f3de9d3e8aba30e737a32674d8cee1d5a32a74b856e8cbdc2a1849d1115bc15a2839d2a15b632b12580b234a84e18abc7561349cee12584da344a2ae74c632774d8fa33669d393dedd361d5849634984da138806202880b202a9c2a74b9c623de8d9e8c94f7b74d8cf228388f637391e24798f6e3de91063e889220c981ba056a3278c39cdd8c8cf6e41251c73278f82471631f0f19c858c6e2b27376317367856536bcdaa36b8c118c4d04248a90858c3c5e274462eb207a2e98c2c61674462d705685aa15844d38b584d18c1d22e4194a4f125868e8c084de3288ca62936303009802a1478cb616562ff0ba87218bec15a15ca2f73699d393dccf7242962f324080b234a89458bbc90202c8d2a25262eb36c85998b9cb962be62e30cb8fdf3de8fdd8b7d22a41862db411922e4274a4f147803a1654a432938be229062d717e9d118b4d1e68b3d1963e862cb3e7a2c34869105134c4968af9d2e8b084d28a8e2a213662c71a4858d134c0aa71880a270a806200b802a23d84963298caa3368d123478d261349d3274d9d3e2838ad224890fe3d8906246da2c6737848e367815a16e856e1fa88672199d118b1c5961a39d3a7318d9a34c848a3278e361d29cfd8b0c4968a884d58afc49602c8d2a13762bb48690318adccf602084c18acc81e74462af356a2ab1b38e298a9c74273f62a31e09d118a7cf6e46e8c9d8a6c65674e5d2b373906248a91d973dcc322e38c71738c48e031866a1415cdb3ee9cd348e9011098cb22406922245e425f097803a0985c3b0308d361415c3370c9c3a73a867673d5c3b192864274a5c337349ce21979cd970bdc3270b9cda1919c3970bc65a1909c2d70cdcea70c8672734629705c8db216762933148f363018a6d449d202449628f7319cee18f9cdd8a2cc522e78c7172cc5361499cb18a1cc522e88c7572ee28671a875a72e62871d8875e711624b314a2498a0cc56891627f1228486123a00589ec16a17681d96b8c9ae2698b5d6b7dade6b88b5d391cb5e3048e463358f123b36277213a2733c78f1a335626f887845e274c402017450b34d8509271c9d22cb89c589ac9022ba8d222534d7348c915d35bcd723208d6d899cc2a2b6841a898d162897d222400625b308841a319a2573ff923246762532768a15893cb9e314a2422f88c6d892c9e629c624725a8a79890c96a3148a7188fcf163cf623b30c976988dcc5230d8c6d88cc9e628e622f404923a3f8622b0fd880120ac82a05d8599889c98e2468aae210d10248b915120fc842303883d888cd323698e09887c38a0ff845d886cc4e0faa20d885c40611462131c687c11dac71a1da620f221816f0dd8435059c16605b8c11882c2f61d25cab12184b9709dcaa01e806e7095cab766806672a620702781dd) (ReplayFast.packedGroup 6 0xbc856273f84ce72b848640c91ba39191ea1a69cc674e852e3698d3a74c800e74f8eee73887d674d87568a884c1003c4861d78e3600384c1738c4ce72b84863bb9ce147ace4640c82f21339cae73b854274c91ea3895ce31f587561e5a2b671851eb1589cfe1339cae12191ea74f875e130808201e9c6270a9d121e1861e21a51eb1339cae1218eee8a884c23e8c7561f54e471339cae33f8cea74f9d3274489af3bb89a71e287d50bcc56273f84ce72b84860bc9cc61a686a61ac9cee7379d3a70f85a6369a39641a907648690de40c91ea12d87561d6875e7189d3e1348cda3408cea205dd2e74c8aea3bb8ea1134c56273f84ce72b84b61d79d3e1d69c6212184ba018808a8a89d2e74da38e89a42f318e856273f84ce72b84868d19cde1349d3633d8d9e16da3521d5875a1d79c6274f82f21c68816486906a15a800600484ba8e484fd205c48640c904a12e800213f42f31339cae16d8cf61219aba6afa3163e8906a48a921a40a904a12e8062000808a01e850674b9c2a34b8d362408d222baa26a28b9d32252836628883623bb89ae26983b201582f239144d3744a346737863a1339cae121a35a1fa84d21699cee1a89c3e74e815e3698d3a7388571134dd128d6881a20587ea8d19cde18e856273f84ce72b84868d48fa21d6875e48a9c6274f902a134a2a212e635b8d6a3528f0c75621763538d19cde12d902a48aa35274e635b1688861003c00e32763471589cfe1339cae127869273b9d3a34ea346410922a476902a8d685be1709c2a7449d36204a3b98d6dd3a1589cfe1339cae12184b61d59d12204a3be74d8cf63668dce12e89fe022a3598efc5f221644b71339cae12184b212d8062022808201e8cf633f9d2e7189c2a74d9d3e28ca2698eecdb205a85f6166628f8a3902d8edcd1637d44d31339cae6ae9abe13463b305d8c118bdc69236c85918b1c16a8b141ef8bd84ce72b848618e86a215a815e70f41e7079802a07b44d33408cf674b9d3602b84d289a63af3928b5d8eac4a2352869a14663a73488e958d4cda68d4639f74e9c3e8e5cda619e815e15a637f1a78d4a8ab62932cb8b328a4635f057866a15a635319b8d3a8d4631f30c8af58c6c1728e562eb3238dcd8a6c8f6283892119cc5a221a45638a684ce72ba37e74d856216da319158c4ce72ba35e8ac9d3e33fa29a1fa84a21589c2a01e9d121db881e2039cde74986728ba8766718a31e1f44563158a39e1819d118e7c4ce72ba39e0209c62744877621a639f8e7a3a31d5886a744639f1339cae8d7a2b274f8cfe8a68486130a31a40a922a418a37e74d84ce72ba29a1fa84a2121a31619c9d262039d118e6c02609462b3128877a390874919cc672199a2b270f80e2731637f1589d121dba37d443d19644363971a585958e4e33640a4cc332a8cc237d635f8a684ce72b9aba6af804a00b82fe8d785a2744881e2099cde16c85b670a9d3607aa38b2898a36304635f8d79d118dac96e273635f1339cae0bd9c62020a29a1cd803e1fa856212884866ae9abe8da881e2039cde749a2b28ba876674fa37e74da31641a921a40c84ba1f58eee3bc9d328d7a38714b9cc58dfc60a21a62eb1339cae12184c240a922a418a2f615962b318e86661459cc58a6e37e2179d11882c2f6027835125ccf2a38148671688865253c97201741bb05681b9158c4a21339cae1219aba6af9cee15885261509cc674c8d4a148803a00f80ee03a894e1d087521d587761de8caa3308e4a7189d3e8e18b5e0208cfe1308ef640e8d9246589826b8910e74b8ae723d8ad2247494f73b84ce72b85621499cc6128854274c8d4a14880ea03b803e6ae9abe8a68caa392873a2d78ef61f78bae364456373b84a22538ae61faa2b2737856214884ce72b8cba3529d3a74c8cea88245631fa9aba6af802600f80ee03a80e28ba9c3e3928e421ce8b5e1589d3d8ace2b22b9620b12884ce72b8486169864a369856641a921a40c84b612e8756020a20a71862eb128803e8a6e37e1d245631339cae33f848619185a6057856241a921a40c84b61d99c620f483512b9c4a28baa29a00f8ae58bac4a232ea37e1d1629b25384a21484ae78df8741253dcee731a29a73b84a21339cae1219aba6af894e48a902a744876e8baa36a12e8062022808201e9d2e7189c2a24082f60d483620f483b22b9a38232a8e4e39281662d7805e25c89462888c1220887418e0c4a2882636b1db84ce72b8cfe74f8e428da62eb12884ce72b85a216f85a61709c2a7379d3605aa2e98dac4ce72b8cda33aa36a74c62a334584ce72b8062022808201e9d2e7189c2a2408aea8a8494f253a37f1db9d11483c15609c81a9253dcc673b84a21339cae25387428e084ce72b87ea121a31a3e8d06241085661588c8e0048505253d0627319cee12884ce72b8486012802e01682f671880823e8a37e1d18caa3308e323909d3e33f876612f903240d921a47e91e2483a3868e2859a74485f274d8e721339cae33f8ace)) (q (ReplayFast.packedGroup 6 0x3e2401b3548d4e2d740173388eda359400f1268d528d8400b1589cfe1339cae1219aba6af81ee73b84d200285a216985c216f9cde74d9c2a744849e36ca3ba05a882a20ba38a0039c62020875a0ba801600684be40a922a426872e38da3b674f401b6af9aba07b9cee1339cae00285c274d85a67379d12168849e36c882a16f9c2a8ee882e8e28cda37d401707b9cee1339cae00285c274d854274c85a26af9aba1699cde744849e36c882a16f9c2a8ee882e8e28d0637d400f02781e9002c4d207b9cee18e856273f84ce72b8486002826a13f8016731850e74c854233a84b640a922a418909a46d800e1cb801e00682ea8dd9c6273786aa74e9c3e34c82723279c2a366816a0279d3674485f2076400f13f81ee73b84ce72b850e74c854212d903248691e240b922e422902a48a91ee4269062134800e749863a1589cfe1218c963249d3a38186f2222a2fe71884fe0059cc6002826a13481ee73b863a1339cae121856673786aa70f827270a809e05a81da07785f627f9d3633d8dcd143c50e744472715e8cd517bd1ae3fc450f13f84d21589cfe1339cae12189ae74f8cfe38d85ee1e19c6202082ea14345ef13f81ee73b800e74988ee63a44ff1589cfe1339cae1d5875e74f84fe3bb87d513fc4ce72b9d12002826a13481ee73b800e749863a1219d321508cea13f908e421921a48a903241884ba018800601ea37670a9cde17b872305a81d913fc8ee1bc400b07b9cee0039d2623b8009005c1ee73b84ce72b85261589cfe0039d261ea84d218e848612d902a48a904242684fe0058721143c4c21cb85038cc9029002c4d20039d2618e856273f84ce72b800a1d5875a7188502421909248a91fa436924a74e8f2a230842e72183c61f684763b48c623d6400b13481ee73b800e749863a1589cfe1339cae74e84863ca86fa4239086486922a40c90a247b850e130800a1cb8c963248e05143cc823218e05140c1ee73b863a1be44d30039d261589cfe1fb9cde13486aa07b850273b84ce72b9c2a16f9c3e09c850e1509d32352872674d8cf601e9d121fa863a12188161be908e48690328f084c1205c00e74981ee23b9ced1cccd0e6b88d911c9dd261589cfe1fb9cde1279d121fa8db217c859a00e8521143c1ee73b800e749856273f87ee73784d21aa9c3e1409c2a09c84ce72b807a16f82da744848614384ba33d9d3617c94a1143c1ee73b800e749856273f87ee73784d21aa9c3e1409c2a09c84ce72b85be18e850b40b922e42286f5140c00e749856273f87ee7379d121fa85ee21844d30039d261589cfe1fb9cde1279d121fa81ee73b863a1339cae1219cc61ea852674e8d3a140904248a91da40a850a70aa3ba0bc9d363658cf617084d1142c4ce72b85261589cfe12185be01e84b612e87561d6875e3368d0233a9c622059d3d0bcc49e05a85ee16641ef0039d2618e856273f84ce72b84860bc9d3e1d78cfe38d81ee1fa87ee7379d121a5868e70f9cc674e80c61ea8d3a1439042411922a48b902a427872a00282ea1309c621e1886507bc56273f82f274f8e361339cae33f875e18e84861cc9cde07b9cc61a7850a74e9c3e057857241a921a40c90a246e872e002801e1308c9e16d8d3232641ef1cc9cde1589cfe0bc9d3e38d84ce72b875e0039d2618e84861ea872642991fa413906e74e8da634e81ed1ccc56273f82f274f8e361339cae1d7800e749863a12186961a39c3e7319d3a1ea80c634e87268b6850d0bcc4ce72b87320bc8cf633a8c9b8dc9d351ccdd3a1589cfe0039d261429cc61ea8c8e3268d9618e84ce72b84863698d9a7379d361278696177a2a270f80c6143904648b8f661cc87ea1669d1205480220ba9c621e7a3bd1ccc63a1339cae121850a7318c8e1589cfe0039d261ea8da6737869670f80c6143904648b909e3669d361778c968e88725142c68e8de42f30039d2618e856273f84ce72b84860bc850a1ea9cc61a3869e7379d3a70f87ee34c815e74c857241a8e164869d3640c85b6738450b74e8c920039d2618e856273f84ce72b848634e8d327319d321a3869e7379c3e1fb815e15c906a48690a21cc87260ba87567188eee60642f374e850a74d800e749863a1589cfe1339cae121904a48b906647a9cde1a5868e70f9cc603187aa0bc850d47ac4861fb85b68c5504b0039d2618e91e9142c00e749863a1589cfe1339cae1218e1674c850a73787ee4129cc61a79d3a70f815e15c906648b91eb47c8971412c00e749856273f8e1674ca2a2744860a1429cde1fb863a1339cae12187aa14b8502410904648a922e40a906612fa2fa15c875a70a81520579c6270f809e391c2b2076450b0039d2618e856273f84ce72b84861a5868e70f9cc674e80c61ea852e14282f34128f2a48691f638141ef143801215c400f1339cae0bc81ee737800e16985b673b9d361a69cc614ba37107bc2f21339cae1a486a673b8526731400f0bc84ce72b8486003921a41a81ee73b852673186b28e7400f) (ReplayFast.packedGroup 6 0x25940233df80213dacf6a00865130dd84373138435943cb7e319cc42319474f012874d2bbcb9230e8aed942c382114620f313a20d922cbae9225abf1289abd143cc5e1434a2b0218a298e5c48e8e5631b127a3198abc49a8ab6297127a29588fcc5a88f44e712584e5138c496138493f240893d252c9022524e532b18e5120ac49e20a43032b28301136c49613644df12584dd135c49613545231268521163c49e1634c7b3148c7931ccc5231c451f126851d146c49a146451712685152bfcabe2bf4af32af8af12becabe2be49fb24289f9250c9022504947240894525fc90625f459f127859d164c49e164459b1278599165c49e1654a773158a7529bcc5629b4a7b3158a7929fcc5629f4f373168f3572bc4ce72b474f128874d1d4c4a21d4474b12887491d0c4a21d047471288745116cc5e116444f317844d885cc5e88544533178451115cc5e1154f3b3168f393d0cc5a3d05ce33b19ce18eec49e8ee637f126a37d293c5d229365072e7a235887cc5e887445f317845d25bc96e2d7650310c8bce297435f00f835d74ec372134cb7e31083a674e84d193fc9e629164fb2eaa4f73638ef993cc08e04e64ef0dc87c993acd4236464e730ca371938cc5625a8b5d937c53a80464db4339015935cebe05342173178215934c71a82864cf26a8b5d8f3ca8a7775013404923a8f3515f45792323f9839931fcc5231f64cb255a2522678fff3ff9131931d03226664c30e0a31d92fcb5627364bb606839992dcc52119850d92cc7861f464af313836e10d64ab30a83166ae62db125a2d9929dd360e9512348891212b6cab20c59aba8988ad9928c8f290683a5927cb860e9649b20ba40143ee45223c500f43e900d925c10e924cc2a0c5a48f0e694a26ae5163404923a1bb916146ed0121b591b9922c38211881360f9648714c87c9920c8d290950a348690a191fe2fa0c4a47b4009d360e664773638e1991ccf06228a34591bc4620e08c5e1c2822e0b8844e049812e0ff89d191acc5211a8c79901c10a9014f3f3168f363cf8b52235823629e4a73317896a29c646731782323cd8b5229e64632c39119891cc5e89141cf073805d891c24e891645f2ac8ad9916c19a1084f5b0db831230a8e663d64c6f3148c6d915c3163d6645321990e5901e4060a891224888fc1913c956268644b2c38fb98f5cc2e8f54c9b0c98c99911c326107644340690c21f24f7700891963dd643f3418cd590ec36e0e8643704083a505bcc4e22e816d90ccc4e22c816d8fec96a29b5ccf2198fbd72dcc2e8fe516b46b91693f3d0fa3f3513f74d8fc141bdd4272d852e7334b0f48e913d0eac49e41b439b0ea8b0e0e6642f22da3e131dcc521198c7590acefa73889ad909cc5a3cf642342e90e1907cbd22ed841d906dd3643a64172a58c2231089da9028fba3f1923a480913e4698a5e2c18c65904cb0e2c287c9903cab22db83263998c2a2b74aef2af8aed902c19a2a2829d12dcabe12d64073578b8204289562a489a1900c6d68ffc88223c63fb06684298fdcec235d8ef98fccb5e3be8d8e25f5ceb73aa09214aa03d8fbccbe01763eb08b84818d6cb728d663e78308a0a76963e313b87c9420d20242063df0c5841d8f6c26e108625f52883a13facc2e0668fea89784198bec3f68be63d706684198f4c9e630463cf3fe84218f2c32630a8e6632663c72f98bea21163c31e187e58efcc5231d63b704b812601763a30fea39f1f0a38f20090bf42f90cf48c90cd8e2cab22448ad542ed23a42e4c772e98c758dec95645cd23a45c8b218ddcec63b28cd58dccc522e78c6d43dd0fa43d523f48f914b48091498d8c1060e9635b0c583a18d4ceae88463471c6a2298c7cc5e233a2158bfcac630462fb0c4841d8b9c1060e762db34484d98a8cb762a98c6589acabe8c7502743e902574fd01a1f090c348890c174ed1a274dd2223fa5cff3b08eba3355a930668b8604189566a483a62c88fe248e9171482d21a4824403100901173dcf123c38cd5738cac63c38e51737cabe8b95cc719ea16129cc23229c4af72af8c3a2bd5c3f2af8af52bbc9262bb5ae32af8aed46ad1ae46a5abf0bd87416aec3f6107581b10794a32198fe51eac3ea0db87aa10d524b88b83a1410c36e410414f31688d23d0414b052802605349af36089ad48dd01246ed23a458d0e223c50db39f8e8633550a70c58c9b2ac8c99427cd0a3a750231c6902288a91ae435509b1c6a18d100d23a466421710082161134f5b2dc8ab23d6509346a91ae43c506f36c8595419d23a48d50633638e2d413cd8e38a504b25a89cd410cc4e21e83fa10d50334578fff48c911d3fcc71a2004f8b48891613d9c78a21a4f5b2b783a2365d15e48c8fe5326cade325d162488900210749af3af8c5a35d8cd63c48f35230d1ae408486748c8ffd20bd01248e90e1205c3ea88687ab10786f3404923a3fe450f0e0a21513fcc5273d44d32df8c6512ec08a12e44b730e89262bc41ef2e283a5007c116410922a))) (q (q (ReplayFast.packedGroup 6 0x440d1023ea422b25e822a29f672f0ff838a11466479918919949c3fe949672b1958f2d9a3c18e9a350b7399a40e0c990b59c9cd6a045a7233e491d19c7c312308a25f897a2f99c6c08e07767172768a619b9c19a2449d618d4e3529b9a5c19c4c57620f670f1028749950c38e950524b0c58b720fa92498e3c71a227a38e8d4670b2db8b8257267070dc836e580670308b84599bfceda26666fb30d8c799bdcb9e2734b234498b21915cc2a0dca4559bcc3ea92b66ef2e2810695763530dda3519bac9fa30466e723090c58d4c89e8d4524b0dd924a944439f255839d9b8e2ba3e750b742d87699b5e6d69b9a6e283b66e716985be76c66e316c9dbd9b5e03a9b5a0299b7c5a6170a11d9b6c5b685766d716a9d950d7c0260d766d302a8d2613966cf9b3a6d222f88aa5c366d35bb88ae61c66cf9b288a222e96f19b2c8b222688b65cc66c70db924a92b66c302b91099afc2360b866bb04184d10e7c1060e766b73518d422d755cf2d98b722da95cd9aae6aa7f148eb3178c5a23a43a30dc83a19acc91291766af39994e19aadfa21d79f159a9c5f60ea66a315d884945ac58233550b745a90b542fc3721c688a23ada47242f87c18c1e306422667799d89bd9a7c3120e8669b0dba69a96b4403100a6690d9c1020e6435b0d9802e0d6648f043a48d48bcaa2066922d9a6e30240666972ea8d8e26f65472daa5459a4e31688ba63d9a3c19a061891a44480219a2c0a2076668705c805d471c24e29f40f747180f600866832f88c6d99fc16a165667b42e8fe193cc0d693c6677026910999cc0f2271666f04282a199acc1a31966672cb8a6d998c912870665f22c81fe10f665b73d8f35995c10213466533c5884596fc20296f8a61993c2020a665af0fea5ad992c10274e6647444903d990cba688d663f0fa816d98ec3ea10d663725f8b5d98cc202956662f3fe9cd22c3a5c7971843198ad11a26666277348439988ccba3a5661f348893d38fce3e3a5661b05881d9985c96a29b66130fa841d983c9da437660b3ae8e51981cb322d683e5980c0a625065ff3028a4597ecd2225265f72558a5997cc22a01765ef2528d1a29165eb117a5e708e824201765e31008c65977cebe3cd65db34a9109975caa231965d37f99f4e14b9f21469d14a46965cb9728add973e45e972cd724678c65971cb1a29765c322783fa94465bf2f3843196ec90e91765b72e78c7d963c19a96365b32438a1596bc8ae92b622702989450e7c36e080839e74da22596acb5a11465a724383062bc656b95a899d968cc06292659f033813d966c8ce965cf163ce6593026808e290658f30b886644ca58b1068bce285658702781d9960c166078657f335a57b27c8a6d95dcf1e8c665733768a3995bc40611762274069146889656b2c683a5959e3763cd656325a8a7d957c3720e9655b2558a5d955c09a250655327a8c11953cba231b654b2cb8c6d951c9129178a1244e9165931cc26244a4c69174fff2668ffe28465430e2805d94fcc0a29f653b1138406236653705f805d94ccd222514ea32798a6d3a6cea232a8e998a3cba231f46ff72aa28e1bf652f2f38a5d94accea72a65270e2830140cd032267652345c91598d7cc2e0c5a35d461cf76461651f30ca51b2e38c6d3f4cf5e3f4651702c8d2a1394a5b2768a59940cc2294364676b89c3e0d3894590bdae2901c0ae251635f244a45e45b8f868d6634b2e8a2358c5c3728d6630374da3598bdcdc238762d7343893d8b1cd8e8adc96a26f625b2e5a2598a8c0920268af18a6c0da2d7626f24d9ae1899cd163468efa2d489bd896cc3231b6227311a50172cc8f68895c3b2a4a4053cfe4663cf4c9b30a8c991eacc4e1ea50a730a90a51e6ccfa1e6523b317a26d48ccab2899522f310a25948aceb690b4f6316e8f61488cc428a844bb34084b9441c49e441521f176a2c5486c49e8bd5203122a35d47fccf28a651fb14c9cb147bc53a70e51df123a2d5475c48e8c551c3127a30146bc4868ad443b31384391cac4921ca472f124872d141c48a141456b1238569159c48e15945731238571246c8f6246491f23d891d248c8f624844c312184c1297cc462974adf2ac8add2b5cab22b54443313844110ccc4e10c443f313843d3cbcc4a3cb4a6b3118a69299cc462994a5b3118a59298cc4629844bf12184bd12cc48612c4fcb46b8fc9402d1ae4024f6b4868f693f5d21a3f54f8f4868f8d46fd22e8d2510348b910140bd22e40b51b748b91dd44ed20244e4fc74808fc5417d20241751174889115416d222416517f488921d42cd22242c517b48c917944cd23244c507b48c9079437d23a45f50cb48e90c941fd23a41f49674378965465d0de47f519343791d5444d0de4444fb34658fb13e4d1963e44fdb47e8fd9462d22a4624f5f48a8f5d463d22a47b4c9f46f8c9d462d1b632751874708c9d2f5d1922f551834638bd545fd1862f5517b4628bd52c8d17e2c851774608b21445d17a2c84f7f45d8b21259d116) (ReplayFast.packedGroup 6 0x148594b2f68b2a70f85d684e8c52317865a1f383d66f1a89a37a8dee11e81ca38a910a2d18b2a35289c2364591b03580ce1af570317582662fd8bf221ba6a244145d7215910617554fb5d089125cd549f527887a53e51073168c5ea1a9106a15a8525d45107a1a8c5a31797126528f6322b9919175c5d62158c5e31688dd238ccf23d845d717587826dd45d7099863a84e85a21d587861e29b06703808233f84c240aa2de1759bce150852614f9c026e49ab6197cd4a193c0d614845d71688b462d28b4e2ca85d6181860a6e99ade701815a3678569099cc5e316826621588e284e85a21d587821e1876e1e2864ea0a9b767039b066f58cfe0208e36130903615b98a2a128e69193cc5e31688e2193a6ca9b39702652464f6dd9c0e6c19bd633f808238d82ea130902a8cc872a13b9b92145910670280e26e9867a6bb426784e8c5a317a8ae6ff864e14685160998d4a03588e6a13464f6ffa8ae3168c5e239864e6e48656702464f1939b8d099c65e0995bffa20a8ae84ea8c22fd8bf22f68b2a1dc87921e39c3ea0d8846a0a9b927039b0614c85366ad9c029fa9bfe2b498bda30cc5a317851a1458d4a03587722398bf62fc8846a0aa84da20e8ae1b3a13aa22851a1458d4a035a8826dfa8bf1529aa1a20c54214fa881a2ec07a13068afa2b9bc5a2dc65a6ca68b33168c52a2ca84a6a38f4e6a068b33168c526859a0a3d19a11a2bc70ea2ae8666cd68a76c69b1614a9a99a28c772211689f0388515a13dab61529c015c0e84e5c0598722f99856e2e89a6e29aae14a9b6da26e89a14985326a8689b6a9853e6d86897624820253468933668dcd5c0cc5a317970262388965bc57033168c5e21e887e5c0682b3168c5e9b39702a0a987da23ca56888688b6dc9bc61499b8da21c0d61476883146851635280d66b1687f0358515a1ec0d6a1dcd4a1476873a1ca8766d885426e5687714d85266df68736db9bd214b9b898e4e392a0e686b317a86aa1bc896222887e5c3686b3168c5ea1a992e21e9721a1acc5a31788722219731a19cc523178479a18c576213685f11d9b35a16d6263d3962da15c8ba2289725a09c0c2a0968532279985a13cc5a317889222388765cc684b3168c523d2a8473d49a89a10c99635a5af33158c5e0589af1a0fcda615a5af30aa9af19b0cd3235a4aeb2baa6c1a0ec0c61a0a825a0dcc5a31788e5a0bcc5aa0ba8369b3988e2239985a0de82e3168c5e5cc96f2a0cc8925c9682f3168c5ea0ba83222a887e5bd6833316a82e317970221d9751a0bc8ae21e98a722998a5a0ac89e623682734e8505a08c15e8c166cf3168c5e9b34de33788cd5a07cc5231784766c5666b3148c5e0f58475862d19a84a613b84ea18a87ecc52600618b3d397c984ecc5a604612b2d9a66983ecd6a6efd1924155af30338255196cc523178475099c63a3158c5e190865a6ef9af205c80e209947bf1efa17283e867686247bf1efa1fa192a1291efc642197a1391eec7be2c787b9a06cbaa2ec8145a05c1721aa8595a04c06e72a631b36c85de8c6680b34ca809a03c15a8c1680b33aa73aa01c07a72a6307369864a1bda30615a6313031a3118a9c6f68a981b18c4cd368bac6521bda3121414c83320a2e9a00d1123e567ff056863e15a67fb2558a8e29753f34fd93f201767f739087499dfc08e0aaa77d9fcc97629b67ef30e89e6379893628e67eb26d8d0e0268949993ca8a9935f031689ede7bc9f02185861e7a89d6601e854294a67e73418d163be630f337a30d9f8ceae3578ee19f7cb9a04b83460f967db76fa03a172a15d9f5c592167816a18d67d30268d0e26d89459f3c5ea2ee67cb1d487a576bc032727c04e0765c9b727854214d854a7265c9f727854614b9cbd727ddae727639b8e681dd7d4dc8a7d4852a7c967c702481459f0c3ca0d667bf81885b277760579efa05676c85b6765605716ea0559efdde681a85b284767bb16ea1d59edc02600f83559ecc52e14da0399ebe1b684385ba77567ab0f081399e9cd1e13767a3020808a01e9d61972cb66972679f3f391b1100cb66100679b06682a5842cd261366057172a029809cfe62198415802e2561085dd316d9e8576bc53a8025d9376b9d9216d85b27745d9381585ba7645daf842a0261729dad9e5c3729c7cb7e9c7679301283612eecd1e136442b0278361109cc2e0698425105c4162ee842995dc406211883e95d84559e3ddee3b69de19e2e4263d08eca73d6787091823e0176783029a77f05881dd9dec16a077677702a8afd9dcc0aa02c8af11f1c48a12487c59dbd01e452901a313820225591162efcbbe297676b3458e959d9cbe62fa8849348cf429098b323b28be62bc9c3e3489cf59d8c026077675f27d805d9d6ca7a29d8b56302845d12dcb9212d67571658db2389675302780a62bc49d39cb845a115838e274674f8dd8f419d2c21a089805d9d1c16209667432d4a6599aecaa69ae673f32a87459cecd6a464903d9cdcc0628e67331018455)) (q (ReplayFast.packedGroup 6 0x70c1c2072805d9d7c7369b6670b3298cb636466db0df83019afc70a9af66d3854a1662b49ed186fdeea86a8ad286f572321e97219acc9ce2708d0e442531b033808e05053032ac8c2645e41234bf9302017411f4b692d60174003047800204853174c5931a01766a74cc9336017669f0e1812a0f96697231a731885c8c6885445711684562cd8bea31c665f21f887259866132cb8c71973c23629e65cb31c8b2e2cd8a7e302844d95ccc269ac572321c887e5c8631314da3118e3c3fa8e3645b30ba459957c3729a764c72daa4c5899cd0689964f3222a85592bc5aa9ff63fb024a7a98dbcc1a9726343169a6d98bac376997609b2e2a55d806cc22984496723e89656f9cc5a6f95e7302584d5758cb8a9c25d43316a3f912ec48612e521f127921d486c5de48651ff01f91fd73ccb66306a5cd681cb8e6815ccb1e8a6d1726ca7a29d897a9d75c0f3b29cf69095bff2afa36d6fec4061135beb4f38f525115be72b089062ec8ebe2d75b7f2e38c326b8506f6df906e14e85468075be32408cce32b8b9a2bc9ae20d28e953c8cf22304540f2da8b825035b7f750a0e614aa07d47edc9a6df91fa806853e7325bc79efa1156e5c4a6815483720d8c114fbe7d618953d70669d614f4d3d22a18a9a4f553d34fb8a8e4f45b93240890604d8bae2705b8f2a0a6616e2c90a2418a6d6dfdc9a73ca04614aa0996dcc902241a6956d8cc1a802a1296d2cb962bc440310084356cdc32630a88156c6de721d79e614fad4024fa89125095aa33568e1d681cc322bc59fb215857613286211ffc8ca96547fb1ff8bd21fe50a72dc90a52d1db926f14b2b009803a07842676a8865a099983667e9c0e6c68b2aa2a9b360b09b912cacc523178b2a11e9b352cac65a31497c231597ba31697ce2d18b2a6fa8a8e5ec9a0604d89ce3d18d8e5f15b1b6a89bc56c1c0a6346a3416c0ca9e6705a073149b0567ecb2a099a2be2f6878e2bc87921968c523179b3611d87ce67e9b026fe8ad26f959fb3168c5268199fa3d199fd6c1cc5ea175aa36a8870aa2a5aa32fd8bf26a89b0621b884aa0b5b07a0d9be16bbd36a4db8cd56b6cd4a34484de009851d6a8db36a1982ca099865a60da8366b69aa22939ab236c859600e85156b6cc563168c5e0af97ba5b597ce5e3820a22f9aed6a8c2661969836a0d8bf62fc87120b282ce6a8a8a26b3c58e164802aa035aa36ac8e166a85ac73158c5e07f82065d85ab36b39ad95c0c16a9a951ef36f8cd52fbc0c68ba448b12291ed196dbfe6c1865a5c082662fb82c60b29ac56a9dab26dc852a6e34bef6ff9b06196a4ae5c082662fb8bda1c49aa6a1981e66c6a8a66c5808e14b81da6d2803a385814226d8a396a9cbf62fc87821dc9aa56b1db1a6a6a8a614ea6ca6d25aa721186922135aa36a99b626df853a6a85aa76e29aa614b9ac56e2c52a1519b956c1dbfe5c0865a099a4ae6c187120b182ca95c9b166a6854687e9b496c1cbf62fc869a1a3884a1db88516adc2c693c594b0358139196dbfea2c87cea2da8b21f39b8a95c865a6529b056abdab66ab681f32d859595ce4ae5c082662fd8bf21e080a21dc84de211884e329816a1a985956e2d70295c808e0289b8a6ff65735c08266a2c9bfea07a6ca6e28eee1f397020998bf22d28bda2ca8d823638d7605282c26cd87861db9c3e394894a2fb8bda051803a010804607aa572335681f2d28b2a3be8792a1c64af3178c5a237a4ad9e9c0a29e9680f32984dd92be4ae44166cf05a858d9b2cd1299ac0a213764af0998861441d1066f863ef0af86a209761fb352851984ece361cb5c0f6b6a13a6dc5703703970184ec5be6f15c0f3148c5e11d87cea2c5c0b6178f4e61a5c073d397fd6ffcc5a87e8f4e6045bef3428d916f5c3fa92b5bd33449bcf02584dd6b3db721729bf560ed18e47257036b39bce2d28b2a5c09b361e0878a6c585ca6d4983aa2c57036cd87563168c5e1e087861db878a6c59af66cc9b5e01e8cfe13082ea38d902a8cc872a1cb87ea21c97016f3dace1d58c5a3179b2a23b9b366cf87821e1876e1e29b166bd9b326d7807a16f8cfe13082ea38d902a8cc872e1fa88dd6e9c5aaa03583b3858ef9175ca0e60e426709987061755b936ac853e6dc5ab76ad9ac614f9b7d6adc542a2f594b6c585261509b1a1979b492d3cbf22fb8dbd175cb4e1759b355c0c8de6cf4b4f2d397023168c5e65288de6f3594b2d39702099a13a2fc8b4a3168c5e652849a19683d6237a84e6ad8d4a14f85226dd804603884ca1dc87923948cd615e86c16bcc3c611d594b2d397023168c5e237a13a6e4853299a9ab52d3cbf21758bf609985762138736128a13a1de87721dd8622189994a2d39ba66ca9af26c1da9a14f9b156bcdaf26c15ba7a1c9ba66f59aaf6db9aae1519bd16f5e81e14f85426b15ba702380d604e8522070a3ed2d3cbf62fc85d60998576213877a1dc87761888626652a13a2d38b2a0f99af26f19b066fb85426dc5b0764686be6b7cd4a) (ReplayFast.packedGroup 6 0x8aea2c28b391fe06c81be2b3815678784c21d583269f09df978bccf22839e2e3e9a33a37567a333c8a0e01fa7a247891e68b0a2ce28a81b20559df99e8cdce366a0c5839c792a1c60d71e084d578cc542a015e2f8359e3201f8a0e05581b161ce0e678ba0d2366815601f8a0e61c62a703186521415d9b7c3a2a67ca5d5b9e8aa5a75680867666a5b01d807e7a767dba96a7da16f9de5a96c5ca1709dbda83e06aa83a7d98a9df2e77f9f1e75a866205585c6283a2a5a95df327988ad27c76a53006a635a93ceb61f2459336d8591a92c70638765cb0c487a994ec9da2a28206298a44b912a4098f8cabe2b18e9d116c4660e0a53a116523f3aba3e12c7c232972846a2f88bea29f8b5611344432f1844129ac43e10e8b1a2c78bce2f48a6a48f8f2d116c3821198459a91cf163cd4ccf3bb8d0a3338d91159cda619d8565a90c02e009874a32e8521a8fc0663378a0e26489190d7c6b214540df03780e62d783d20d78b961f66a3b0c99d5d36ecdba1656a370c587a9362c3fa21e843935fcd8a35f9cf59ffda023d39a7d96fcb0e734a5bd99bc6ee99b626f3a08b9689b5bd79ff9bd5972c46a97267e32e0a7e1899cbaa89965732daa5714c6c2aa4c6669f2eba69da32cdbaa3263f38fda3f19dbca929db635f2dca35d932ca829325cb301c9cb1a8cc9ea36f6a273908e9d862ca96a89a189a8bc8862259965a8acf169776a272a5a52da88cf4e5126a1f6728f4e68e6a1b6848f4e6a36a1712d9a31a84c62ea2d8621a83c5c676554b752d81065f56a0b3458e9da81c5761c0862da80caca2b18749462d18a39a4587161817da7fcfe20e969fb2e58af5a7dcd8e2715d3b0439d3994bcb0e734820210f843a2c6a52da7cc36e10f693307fa931a7bcd86a7b65f3028a5f1a7bcd7a33569eb37b8a4629089eaa32a32a18c69e737b8a45a78c6ea0a769df08da9c9a76ca9664e69d71ba86ee5e267ef2af8c56279a7f29fb63d3315a3d124ec93a2bc69d307c8a75a73cc56279a7f288c8de6376a2fda72c9e629d692f082953d96fc20296f8b1a2994d5f279a615268cd5e26865d7307a5d59fbe7eea4b69c7279a7f2315896a95ea2fe379892a88c62ff335a2728bf65c7276820297169c336189bda6fe12a4888a9667299f2a6ec9e675069b70b28e2d81ec97629e5d3374ca07a14aa0d9a6cc8b20faa5112b7c3162b75c0f7038f39a6bc95e46169ab34691095f3d7c23d197cda69c5b67da69a31ab82aa1884aff2218afd415d19641565332bca53270f440b0cd8409a67c376221843d9ffc8969ff699b0fa83129b1699714ca825a64c4a2127883da63cdeea62c70e18d499f2558a8226769871b0a9830388521a5fc5861b263e30dd88b28f864433468d166b864330dd88b290c84ee910697b528a439a5dcbe63cd65b3276a5b1936e4da2016973033805da5bc36e0dd95a9a5ac19a2449231892c97a89269675b096a224496ada42d98ea4299919d7d546548891254c440b102a75d97be5ee28f69630248355462d18a481690730b81a610862e362d820253662d3a41843961cc1b28b48dcd3a3c6de0a84aff223987124dce8e24d8afd42ac2ea01aa2e242a695f065842158ec88e22196399c4c8569c467539d481dd8a4e292a56cbe22f98a6e2d48f3597dca8297d695724989c5984cc369848ea1a54e32a18a694f223888661e694b381919640f662798990e170ec6ee70e63a72bca3a670f6913243a91198bc202276a62e108694715d8629326cb6e39983ea3264f6322e8f61a4fc912a4f69433f3916da49c9daa49693f2db8c262b565f3179a5f1a4ecd1a24f693713b98c9894ca8a89469331b7829da4be272304692b8708a0e7774fff2558ffda49ca8a29766332a789da98c69232cf8f35a47c8ca88f626b2e3a269a46cb9e25a89c1253c90625369172a782a5a44c306681667725a8b9e99d96e9a43cd1a34189bda42c9126676907736829d8a4e29231b69032769301a3fc8962219971a3ecf9204568f71b59801a3cc8e621268ef443891d296c9da2c390de2c48a59988c10e0e94ccf328a62132bccae3338e953c8c01a1484cc73338cc62428f21a3ad97222c98cda39c0ce094558304d82e5516d5820429459976c0b297668e30c29185a37d13e0a868db1e3a8d702a84e1a34c6ae8a5688302aa881a33c51614680ea00668cb05e859da31cdb216668c3125849e18868bf0bd87761d268b734784e1a2cc20229768af0338139a2acd2617fa669a29c0a644268a338082069c5689b36c8591a20cd1e13965f305a81e1087c21e97c457f15f8849a1ccd26138686f734a2e9a1acd163a4685f08d8a756ffcc5625a9bfda15c5761ae68537508e2a30189f2361a565a13d94e04194eda12d0ca20168370358141a0ac1fe10e680f15788059ffc88621e992d6f5e86e5c89731613e6b2009802a09456eb2e7904907bc87a0db9bd688b81ed532d6ea613820253267d763a8e6668067bf86da11e1fba1919eac9062b08b5d)))) (q (q (q (ReplayFast.packedGroup 6 0x6d49b4e3d5cd4a5304dcb6c89b1e480456f1f7856e269ce167d5456f1f79f426fb9f0615b8dca2699f5d372c7de6fb9f067d68d9a33d9f421d691ae40fa33a3d58dc946bdbee7c18cf67d0875a46b8f5716885ca75b8e367d68d9a0ba88621fa872e42ba33a3e08dc639c89fe2b38ad27d28d0ea29456f33d875a0ba8ed23bb9f5e38d8e6a481856e482a33240d9246aa9872e76491ae1fa9f361729d6e7d6921e7d18f2a21c8f556fbcd1275d9bee7d05d7717e87821365bef3528e16293851a344863a1c184da8afa6ca1e09bed755cd4a4805bef7ec9fbe7da88e275e54d77f39f6e75f88e27f247df2619f3a1f794d63528d126c9cd921489b039a787e161ccdee29054d73529b2a6c994c11f7df3a3529b2a6c989861f794c33bd9203003852203a8b5d1f7de6e7c380827ce8d4a6ca9b2626185221f787e203a87560e5a69e1cc8d923368d0a4809f8a1db9f8d480c7166c047df79b80823529b2a6c985221f7803e03a83969a787323649f9232a8cda342874a7e79f8a1d9a32d261cb322d68eea261865e480522740e8ad2a3b49873ba8b5a2cc8986480c3e61f851db1d991ad350c98e280891a44391e637149877ce9e6653592023508eea7ce8e167d59f5a36681527d1863a2d29f4a02194d633c80f23a98d5a1c19f4e6f48a023ca9f0661ca8925e291da4788556463a2c24178e0e2468a2a4898a922618ee2530587317285b675ba27a7cd54d73ba8d422d29f4a3859f56356826a0ae82c675b870e61c9bd21729f05480de667d68eea3508b4a7d28e167d58cf2021871238585a27d59f4e3668a0237391e28b0891a28a89826fb9f5d054c6a205451ff6fa94352d2c9b6aa448cb63498ca3d498a120ae39212f42f30a08a56535415375d8eea1978b4a1f883ca0f587d61d587821e2876e0e582f226089b604c882a1af8e1676386be38588ca02181527ca9f327c48ecf33ca32d054c08623d86be1c1a27e18e8d0247f81527ff9fa67df9f567fe9e1638d82ea0318d3a369815e461415334080860549f668cb9f85054cd0202185b63679d9240a903a8b7910e15a891a05489fe07848cb798808a232482b1a4882a38948cb77d9e661af9e6a38592027a142f375d8b4a3ba87d61db878a1e087561f883d60f283961978d429c28d92aa4a19a32a8cda3418ece3c988ca755808e0bc86be1c181d9764c5b646b5d8f7c79fda7849e7e7d29f72020920316d9201755c63a47f9d827c79fda79f9fde7d285ca46b8d9a34ea94947fdd5a47f9d5676351ff756863a47f86927649d9a8cb9ffe7e19e1a7cc9f5e1729201766de6a2389e85764dfa67649f667c49f3e4809e0547fdd5a6c091fe09c9df67859e067868a0e1e65d773ba865e2d287e20f283d61f587561e0878a1db839618e8d4209a81361c2a70a364aa921af8cda34188120bc91ff7569b029f29d767cc9d8e47f9d999f2dd767569d5676691fe798a32e7c451ff16f852647f9f55766dd9a12f85be1425d777609f1e7849fde7d285be34e85262fb5d57755a32e75d5b037e49f9e7e2a32e79b550b6c09509866c03a00a814120ac8121278b5a34185f236c859a20a8052113a3762374b4b1978eea3508b4a3418d9238586be1278db21f887d60f283d696da19aaac8cd68139bea4d0619b17a9bd1813df167e385267d05ee77b99e9a81c87628135ee78669ee61d79ef9866c7661d6a199960c03a00a81392d2ceea1f88b4a1978eea35083ca960a70a3648caa3448d0a3b388ca1f587a61d4803e012802e050870a18d859a1af658326d83d60f28b4a1978eea1f5875638986921c19bd27569f166e59f6a7829f427ef920333d84c240aa2de36792012d2cb4a3895c9f854a05e149a0b52d2ceeaaab87e21f583ca1c182c60238d426f4aab23b388ca3cc8b4a7278142364803e342a7c9727eab2727a9ee01481d92d2cb4a2cf8dbe2f889ea9606ab338e8e4a1e96aaf0b1a27b023a27926ec3e226e8149aaac2ea0cb6aa738d8729aa8ccfe1d9808212f6a9f057a3960848fb241c6a9b141801215a67839e0a77e2706a97303845d10fc20a0dd843daa4cd0e3646a8f11ba3bd8d8cb868d8494f2eb894e017812a2706a8b3078aa29436a5b08caa59aa1c3fe113515f457a571aa0cb0e73483ea9716a7f0e18462088844d8cbc2ea2b48e360cba32e39c479b2b48e361e6432b0ba8329a9ec03e0128259a84c02a05caa11a9dcc2e6915aafa33851a3529aada9cc1721676a6f233a23da00cce62648002a008919a6bc95aa6b53736f99371a9ac096a99cd121386a6305c858da97caca2af8361a96c382085844e0b883fe8ed68d71e8a8d5a83c0be019826e04568433378d36a1067db0f581399f0e40e0c9916e40384159e8e7daa835e2f0428a9e1335e1f11aa5b56d1cdb61665b436d09b46304468b13b868977ecdb236a8849094ca6e29d897a0944e9f3a79b4a3a5587333c987247f8096344a0e613887821e3a7a283251ff33c8a0e01f9e2e3668dce47891e6) (ReplayFast.packedGroup 6 0xa0ac7ea21867d737086729b7613b0baa1399f2c5a2370a7ca9b7679f9e7a7cb1e188699e7c54614a82667de4e470588e459ddc5a284264479119d797ffdf8616d9ffd6d3db1e16d9b4d774ddd279a5ff77de85b67fd66dfa699fbd9abcd366ef669f0f287e59a5df1a1a89dfd993cce23b68d6198bcb523be65c7281828a54665133be8eba1d2647b7da85b27c556a72b4a47a5a964b71e48bb9575ca0e2b495d591ec19e551644b91295320699489912c19606796ad911dfbe16e9f696ffc5a2079492f25aa2b66ffa57a24b9cfd79be41a23c5c0721e83fa79b580f2e7a68298540ff701980d03dc0fe03d6003800a57190ac0b29dd63ef120847a0e0a56d8fac88649263ab30a831621e87a98e4c1062a482998d0c87a48da5c1299c9562a48a658cbcbfe97763273afa4298c0e79e99b62b32eca29b3afa27f46b8ef989ec8c692d625f1b488f1805c31691760034568b0e97d5ffb3afa5957fbc36e8d74c131018c112b7cc2a2b75fe391e84157f7c19aaa08fba9935fdb3a2a9f97f3c8c695b5fcb00e81dd7e9cc2a0c584197e7ca929565f933808f2d7e2cc2e066a2517dfcebe9665f6f101838211884517d5c3821189bf97d2c46e3d55f2b2a2a5c57a2d0fa1085cdb79f9cdaa4c5e870fa819a2a2a62d3f4ea823fe432f3f4832d79fc88ea0a5e6f0c7a6c5799c22e9a54fcb3f290f1786cd0e3be5e178c09001784cb522705e0f2ea89cd781cd26a355e031018f16233884977dcd3a369866eaa65d9b766a01614e9d31766c4a61519d316efc5066ef8d65764c9da9128a5d709c0727095d8f30e892628e5d7f46b8e1975bc8d20938f3a3018c0e29f8b561175c932a6a129723ea028e08e4e304468b1b68689710e6d618898356fbc316043915d6d6c88621e99256d5c0420138259128c4a212788515c3c38211356ef2bf9b565c388765bb5b5721c88825bc43870e1a2992bfc87a2bf5b5314883be0065b3f553a6ae5515b2f9f59a116c9c49a12786bd305cc1631b48ef23b9fad6c0c2ca0ac844d697da5e9b7a34283b5a5f80ea06a16ba029689cb720fa83269b1457f017a35615f572330aa445572c462930551f119a3be535cbe697754cb1198f55530cc2220554b7112a3ed516c3de0ee8b5d491c3ca02482baa2b52271958e09487c9562e291763e1a36147bc0920d851db13ba0b120bc3f6a03444331391464539116409844103bc0ee147443f22088f220b843d46bc9ae3c3a5dd440c6a238a50ff0c4a25d42bcba23af8ef93d7d2369444e773798cd5373e2a294c49d30c7915d269c4528fa845d261cebe3d047df3d48f4e619a5de61a479b1aa8d4a8ab47532b08ac62fe8bfe47b45e333e85e11ccc73252d810e040951d1ccd45a572456f3438949159ca022638919099c9861f79bee15b879a1cc8e761d482661598d4a3bb8ef6269876653049a76c59201159cfa2099e37e352849a099865e1469ade1a6868e009803a00f804603a87d66c089d218e8d92aa4870a1c18f423368d0a72687e20f98b9a26985667c69c6e7c7aa567c88f2a2639a25159c08215985b67da876e7d945673668dc2130983640a903e8b7a33a37389fe07894d65c885667808f2a53249a77cb9f82724a0027f79fee16d898e26942671d48d4a3bda1fa1a68f4209992026d58f5e6cf426748082666cc4e771e69f3e39d8f831db9f4139dce761f44f5f3ca991539dce763bb9bee7c19f5e1d99f5a7d08f5e977aa463c387453d7d9163ca9f4620388da1a888de1d08382aa14e7739d9f413d5cba631f4e771db87d5269ccf6020922647647331e69bee1cc89a5178cad22b985e239d47ef2b48ae61788e6d1ccc7321d48f563859b51099c76e09947533528aca2b18bfe3009b2e8ea851aa8087521a3876e21247338df8d4a3859f2a7e99b4e6d49e1602091ea197851a6b78732723863a1a3803e02e9fea7f69f7e7fea2b2263827e340815e2959ffe08491022b9479b6fb879915bc7de6fb856e1e6de62799879a3859e851e6e37e77d8d4a197851a6b79c4218e868e02e9e6a7a285b67a0827e295aa9d15bc9861f79bee15b8d4a46b87ee1e68d0a6c94dcb2958aa91e6d1ae1fba37e35282ea124879a6d69f327869b5e47a87320208cf67f888f67fc8a021979c9602f898e24690fe3d7815e7e1868e146479b6ce91ae352851a38d87ee8df82ea18e869a1a38dca3e09b1e6c88d4a47a87327dc808242b879947acb3648050af2809f753e0dd9236785b640aa2de47a856a0579e0d372ddfe7c69f0a367921d1fbcd4a3b48eee3bda1fa1a6868e0039ade03a9b3a0ba924675b8e363e09a5e1fb8dc93e0ccee42b8f8239a5d6f6d69b5e2d75b3b1d687627cc52476cf9b3a2d751af49191ad697c72e38d9b5a530db5e48052478df8d4a0ba8d0a3419ffe7ca9e161d98e36146863a1a6868e7f39f7e7fe8da6487c15e1fb85728c9872d46be37e3528e1678591ae364a5b68a09ffa7fa8a5687e869a3d09fce3ca9a6667d8f5269751af)) (q (ReplayFast.packedGroup 6 0xa67501330b819a0fa901288358470dda76d013c04201382566c958432d48eba95f58333dbaa5160be9429e6582b0faa01a1bc8435609c37248a5823058a205605de1692a56e73b1874558dc19a8b455932bc93573a28351358c04601683929ea47df79ba3611b2d78a35886ca3af87de58d98163cd8efe3c39355531e2aa23c535b043a49d4d5cebe3d0886e053985e4d6935660a96e626b83fa970901640690ce74d94c656487ce3fc9821531db12531981f1c28e29605cd621b28ebe1f787fe60c5637358958e1b2563311aa28d1f7cd621b287de563d4d695350a38239e3a19aa0ed1f7cd621f78bb2564978a1f78d622e58baa2cb90a14d3c91293250a3617982a61098563069d3a2a38a9a6128ea261147df35886ca21687de605485b316a32ea3347df35886ca3afaa4635886ca5e290a260a84ee60d982a4d5935a35886ca1f7a29a3c38e5621687ce3a29592615a45658d485b60c982a216958e60850a35e2934e4d4982660b84ee977a29a3c390a2216981e563c74693450a31f38e8a1e2879656398527ac831658c40af02b89411b2d8367018d624288ba25e2986a58d984288d984670695926fb86c9706d78a60a888a71d94c62a79c1971dc46e8a35c1ba75810a9e68fcb3f288f1702c3728d85c0760d90a27019e1e3588ba2941978a6119636531a5b68dc8d8e30ba9d6066846630c95926158b720c581020e68fe63fb8d723f1a45e0a9890e2a2a2b66125c074288d6261a96e6225a37230c9636615921256487ce6089b3660a5bbf36390496d3cb7e9575b132df9b0f0dca435463cc3a9fb48c3230a5c1358cd624635b0b43490c21ee58f391c83f6435900a5c84d633588f561f84d6358d983635887e20f7983611b846688d96e60fa982a531984688698ef30b819a40458672a8a6495e6e62623c51bb46e8439487cc2291f521330aaa35482cc2e7a1509b21c909947ccb7270149d304189d1472ceb60dd88863c1871a8e851b78c594a292a518f3589835428dc0a60d50930faa6c53e8cc464874f7f041a8de8d84edf380a00139cc8f2424a129371d7223fe886642e90ca43987ba1fe863e23c4d636178f526194d432c2a39d23fc6de081895676448fb1b7820676447f73f88fe674d90ba419886643aaa4e907a72a23c47f33078c651edc6de1ecce0294e46cb9479855139c80e1db87450efc2520974267343a225054c6ca13985ba16b83be16881527c5a2be7ec4153054a33e8af9d81054c1527c39d6a7c79f221ec80a66c59b0e0999c6e03487b67c180d66ad83e23c847b71c48e6e0298cde1ed91ca1fc89829f247f334d8d623b487d61e2a64e7cc47b777f863a463a88e7cb42671ec80a60998fa1122cd3235a91ca8cd866e122426705780be09f82651ecc26a0b182b271b9dfe7c8815e02f82677cb867a295a2221ed8211054cd9e054979a7c39d6a7c99f2221a87561e287861db9f3279882667c480c21ec826a0ac9dfe057866a7cb87ef34e8a560848e0a1edd1963ed47b338d82ea33b9b0a6c48d9e12387127cb8d3a1fb91f647c90a2482a29e46daaa684e8e6a39c88fe23e8dc61ed87b21fc8ede3df87f64c047ef18e8e0a3818a563caa6951b2c4e616e83be16887ee48486ca350979b1e0a2da8c29d89350c07233c8d9e3509f211b2d2121fb84e616e85ae0ef85a2054d79a6c39b167c39d6a71b9f2602382c603489ba1c48e6e1b2814a05080d605483851b2cd8e1b287869a7579b1e0a30a135809670657972e69ae1324c53a3245213370a8a5411c5a21c44fa39869dfd39bc08e0b1a619324cd362648cf283e84891fbcdc20ef9f1691180a213985ae7e38cf216884d69b2a8aa1d59fba7f18fa279d80861dc9fa238d8c922608eda1fb4c933b68e360218ad233c8c9239b89924849c823f782c6aaa83960524c930218cf22b987ee4438c924748d613e8c5a202898ed139df6a1399f723e883be7c285a21e0a7767e18782135a30a136802600b80aa0259d723288caa3449e6a71d8a0e7de8ad263c904614e85227cd50475e58aee5e64ae70218ae5139c3be7c280b21688d2a6d384e53e8c3be7c28dc216890467dea2da9b28fa1411c3be7c285a24119b2302a98ef1e384d5411d04671d83be7c285a28af9f722648dc279a9b229119d72283a0d600b878284284da7e18caa2b498ee63cc7621d29f6563bd8f263b8c3a90a5b4f1e09f696c8c0a28359f69411c3be7c29f6a16880968354fa31e0a4450efcdc21689b4e1708cf616d85ca6c89f6275c9ffe71d808e0b1871218e80d20ef8142052931a02e80da03583ca0f88b5e7cd9dd202081527fd852e34d85066ef90463b4902e3e884bd0efc08e7d882c6168a8d607640d303483be04e68d77d882c616887126c89b4e058a5820ef83ca0f886caa299ff51b2c9aa0998b5e13a815305486c9a29cd5a38667d704f803a07667cb86681d99e7ceee1f95fff1688dc29b785c216da79e9f29dd23d99ffe1d9aaa240aa3329f5876e7d9a13a) (ReplayFast.packedGroup 6 0x1e58035104cb5a96643574cdaa6e4f393f201143533ab837245c405b6b887a22bc40372408036016835232b8af90a6c3824cb41238fba731047c0f20a6404701184124f394465028122501811e4e08356a8a93a50d5e34a4e29b724e190fe0d5926543fdc7683e92950d5c896080a63245390264b6813f0fa8439047d40a51194064c4a21a407914a047928271d93564b0a3ea507411f6dca34a4ffa6324f940474e594366b29446048940600d805a4d484664d58356493813e4968122501803601480468d29b72077811e43f9f7e93593ae4b8825a4d883160819d4943fc90250093ea43f93d5496d2c67df929904fc466493935604f928a4aca34a6dc8c2a4ab92aa06689122da925e932413f4d5813e8d29b9104fd24e00d805a4d58356240805204f938e8d29b720c581de4e2a6e64e1413f49383723ad9356311803601480468d29b72077813e49693f66a493d9496c3723ad8c462ac8b728d68fe245c89564f9524f4d59266551924e49692720dc9b728d7926d4d4daca4d494454b8d2e206693a94d4c1224ed94064d4939e4b0a34a6dca2860dc84fe4ff93e66f8a35e5075be330d8c324a29b936dc811d6b2d44658c940b4e594354fecc3611aa2854e5d44604893b6a8a92b94dfc1224ed53530e080520119b260969bf94d2cc3a6d253433af87fd4aed3ce3d3944d43fc31243f937d4a3cad27bd527b308a3dd2b6ce0e1b241236b28ada4f381225018f524c489020fd9be24d28c2a4a393964ae88726e4934249e86ee23c90e6219a45a10893fa06081962908dee4d4528f6f8934a30a80360168052011940a6e4928e53292824ff9e869a9540b6f892c14d2d34a502a4e64ac540b7f7941d4d2c3f64e592ba50288726e4934249e86ee23c90e6219a45a4d293f96f8dbe2507a4e650d5be360583724e7540f11883825035acb04894455c3c2025e6540f234a7014cbc4629c04adb4f38122501932e4f993122b69ac94c8c22e5c34adb9479f4a2b692c2507a3aa4ff93224cd4adb947940e7d292c2947941e30b89122b65acb6b2a51e0fd9282916900644e941e2449f896b2d28e4ff53f33d2944d4f4c876a03537307498714d2cc3a6f8532f04891fd4cac70e1b2532737b9d8d4c8cc3691a531711a84fd4bdda067329b7d4a3c90200d890a0148c3688da5062e3a5ee28e8dee076525f4b081064f950ff24083060c59ffe50950b381586c91dae5e298e441300d805a01480469a943af119925d048d3ce4e7940604884120eb90b24b0876a8d293fd1dac3fa88390fe3bfa5de1da50ff71d9b7227683fa311901640793024f9914a4c4a63230b95462409a0630c8306aa3881649650b343f943532fc6ee23c441343f8122501841250d931232f84661da90b258c928142cc3f600d805242c93fe497cc368ef50b309a8c4627f89da30ba45a06681de3fe9aca4374cc70669d811dacf0651344134ae96328d29b724d5928a49392ae4aa92b20fda45a244900644e9f890ebd40643f932e048928e0168036011805231493163b487ea2408ac28d29b7271d93264c8925e10492ce30b819a0fd8422400900642c913a7e289124ca9a066df84fe30c83060d28e560eb8cc61da937143fd0fe4cd934a21e83fa3d392f64fc93d251353f3100836a0dd9be64e953d36f9836a3af887a2408f365078be66d293120c198294d2c1224b050ff3d3944e04892c232fc3826f94123501a10a04894368428cbe4c4836a3d390fe92a8866467a12a4bdd4062a39b724f950ff317944e3afa7aa2e5941d32fd3128359406842812250da10a0e58b7e3d38c2251390fe32f941d4bcc866a414cbf3af814e2408cbe0118b964de936e3a2939e1479ae22be8efa4d28c3a92c8d8e13b93d282e41230e5935658ca34a6dc811e04893da46d9385048d2f20dc81214bcd38e4999f1e4e241230fd80360168052011981655193f291694a28d8411f00d805a0148046047812249692f64bc83722dca36204189123fb9127449899d564c90200d805a2e58c3a5649ae149ce34a49c610b0e5933684293564c4a3aa507610b4109cd2466887a0db940650d8b7e1fc93fe4c4a3aa308982a507a5ca0c19fda4de47f32a187f183ec39683e93564c4985e50760fb3d39435835d8164c4535724080360169a064d59b7d800c3ea606a4397ffcb963a28af97fdc6de23c5fdf30c9be1384c19675e4e0f9b79f15323ce0e3238e117e1df86a869a857e1e8466855f7b37aa3657dcc69e8ab4d9b46590751fbcd9a1fb5f678398ef97d8c1629d8a7457ccc95624489da267a4622975f2f44e8a152c8c9562c8899d7c7c3f62e18912066831648c5f0b9bfa93d79ae73e1385e6372985328045dff093a9c9462cade8058cfa4625dd33028a39762c3728845d730d29fd975ac382118a215706ce8a89a5c072a29fdd6c9c382885503330a8b8640ca0156c4c31e90e4fd30fa8fd28f5586b2e1a2e5617c89648458572239211614d172456a93d612e22e8d858473ab9846))) (q (q (ReplayFast.packedGroup 6 0x20808a6ec84be1299b9a070854202382c275b902a8cd862a6529b8518acd368a945c30059bc2020808a6ec856612f84a6170862a6c783d633d9b9a1509d6e40f9192070808e246a59e12689823f69b8533dc5660f584a612f85c2033808a6ec85a22c9a5820529cca2609ad633d869e6ee9b8614ba80933de2b6096462b15980166f080ce0208abe026a5fa2608f660229bb233a9b9a1509d6e40f91929b09bb9170c2ba0aa81c3188924e18a4017159801607082b66c74333026a9a9070c01612f85a2020808a6ec8cea1d984c240e910e0cc81c26ea8ae62629bad070c56612f8c022fe8ac22b2809a3f79b8612680d6070a5350ccc01633d8565005c4be16880820229bb233a8766130903e46483326ea85c20059b853f7c08a6ec8d3614b8566026903e464902a8cd84be1298abe6e6a2a66b98fde25289823f64fdf32c8d1a2468629005c08a6ec8d3614b8015170c56602680d617081393f6ccea14b9d8d0ccc4be16880820229bb233a8766130903a44390363f685662b48a2a2b9898227f8abe0cc9545022c56612f85a22afa7ea6ea808a340902e1d49afa6e8908a6f08ad25518766130903a4438fde28a8ae627f89820ccc14a86683960cc819a9c69ad5422c78a42747531d4856540bc56640b8abe9fa9baa6c784a612f85664229afa6b5826a02285a20b382b66eb862a1889ae6281924e0559bc206ca2ca28a508b2af8aca0f2a96140bdbe61594cf70b39b1d1d4d1ee6e845672fe8b3a2f78b266aa908a6eb85666b9827e33d87523418d0e6ed8a3a6ea89c2280898e54647534229aaa52e852a6e18d4a126902e6e68e161d454bb33d9bae6aa85666b9827e02f8b3a2fe8a7e6a4806e75b94b252e903a2a3a8f933dc4be40b870e6e6482b1d98829159d02e6e69d4a6aa908a40b9b9a8df9b8614a806e75b902a8cd986640fa33a40e910e6eb84be1688bfe2fe8ac62b08abe2ce8e166ed9bba29b8dbe33d8566a249b56a7b9baa27fa2d5422daaa6ec9c266ec9bae7869aaa01b854675b903e4648cea40b9b9a12f828a09f9ad66b9860e6eda8424225e1b6aa806e1519d6e40f919240e8f9233a902e6e69bae265811602f80c26b9908b6e19f7234b8d6940bdaaa01b84be168853e75b902a40f902e8cd91924229bae0a49bba76086f66e1863a87e9bb233a89969b05d8f34d8d69760c656a655d6f12f85a272a84b233f8cea1d59bc24279bb1619c63a1a79bbaa099b8505fcac22b2849a035805e3008bfa6ad813a0ae817d47bcabe2b2878647b4f674e09b1d12fcf6612f9a926fa8e562c98b3e52d8efa8fd8e1636087524f1aa2250b54b761994b5752c2be6c75beb2ffa9216a4cbde2c98c6d493c78a6a44f676f08f666e8509f2b18abe42745c30f59b1d12fdb9a6e884be6f0878a6a4924e6ed44bf6e686ca16f85c26b59bb612f8542149853e6ec9b861979aa912fc4be1d587666fa9af912fdd4a33f9ba212f902a8cc886a1db87866e79afaa0a9361752cabe022807a6ea9b066b55ccb0238b3a2c989be0515c272659bad6fec62a1b25beb027aa5d6f9c2c26c74aab2fe8abe2f7a5ee250491b0238ac22b28162a5c484324688422aa4dcb09f8dc91fbc2761fb4dcb2808dc96f8d0563825b9311882dd6e2e15e76f85ba83b5acb34c806e15189969ce9ca96a4cd168f858673b49f864ff8f4668258532daa38958dc30695c54b74ff9a114fcc2be11284724fc844a0af94b611e8ba6a568c6d502cb5229b54072f88a6d500c98e97153ff7e18f4e3d29a814fdca9e74b53f311286a223953eb67289126804e8f3f28e8d4f6d6ce3d296d120ec47211e8ba631b483720e88351fbc0c61fb4dcb159898e8b0915637247ef1a081561fb53d7101a6514ebe2e207fa92d178c93e9879e19021c08617851eb2d691e94eac67aaa742f319882f14e9c072a005397058aa11496c08a496538f2e283a10e7cb860e7538b3c48dbd307cc1e61953872dca015159ccf215953830b3a7d94dfc5be78c492334089214d8c76284e535703c9c252b7cb722b7535327ca6152b9ccfa2b95337308aa754cbc09683952e317fa6c936ec61a9e9417b05e8db94b6cc3a89b52c76e280354acc6aa8ab8cb6a0552af00da3f14aac8f69a3529b2e2a6c54a5c2baa684a5b3118a594a2cc269514f6f074a98d3d8c8963d84923022892123ac8ea14780ea3db476b308876949ce302488526f0dd9829499c08e986525f9e886361b2525b340a64612e493b30e8939493c5c21b24d433509f5a1929f35350c65618f9f8132bc382234824e75b845e2d4a53d0c8c71a22783fa0dda5ca4248bb6350404730a818e0c8841900dc0463b49bea00d4357082888e10e403701183564c483ea32b94364b0836e00d941e43fcc2a0c5981a8d640373b4890200d4caf50d940601183564c4937e2e983ea7d293ce4fc9282a47a236080a94e4db93fe1b78a8a58d47a32db8ab23118956614439f2a4839d1e5cba611c43570d5937d00dcb8e6819b7e) (ReplayFast.packedGroup 6 0x444cf16435c87a221992942dc36a2b08f162178efe42d90d666a9976408d02288650d72b08f16217836a42d83ea2f98f5232690d6474911257a51d33d48f163bf91d2669a38e65b51d33268f163bf91d2667a38e65851d34798ba63c38be6474529b4829959479cbe68ef50b75df8f525dd91e655e8ba63c38f162f9977e5cb87465c7871a42d9fa24749769479c3961f651d30f1a3a5444e51a57850d70c4929940dc67a201466b1f48ac243583ea40d86ce0da8f162178efe2ff8c5a1f58bb223596eea33a0b25e68f5e23c992a61e90e219aa849443c66a19ea0c5435c36a3c5885e3c3972e1d1971e2359099427cac20da8f165cb86ce3bf88f243890ca8d1971d40dc36a2b08f162178bfe3169036427910e5bf96e221d90d5443d09e3c38f1621e910e1d188d642697a9443cf16435c8d6287509f3c5988a5eb972e22386d60fa979a8238682858508b14c97f540de8ce1f48bb21f5502f7e89e761d89fc5402c6223f7e6d61b24fa71bb97913b3cb7668c4cdf1899a5e1b24b0b9e886c92bce51e0d647e72e887e50dac36a2b08f162178f0e3bf87462bc886e2348fa63b38cde62298ca8d18466434959674d90c29578b0a7624cdf33799a6119846a56b94f60dc83121b788f243990ea2199d36105a362066998e94199913b3cf162b0836a2bc886e2348fa63c387462178f523f784624028cde4ed93b266a95ae6d39d3643a8ecd402d88a9e595953f7cac23088c623c5836a2bc886e2348fa61128f0e1d1885e3bf84823f7988a53683f61c6a34678f90d60f5900a8f69cf93f7cf163f794f6337c71a337a1953f7cf523088f163018efe2ff8c5a1b788f243890f243291aa8d1922266a998e2ec9d425eba8ce66684ee0819e253e9cf163018efe64a987a3e995aa119846265b94ee1b78c220fd88f243890e643c90ca21991aa20b972291692221b2996265493266534fa73c5992a0fd8fa665b846a53b86de23c90e6219972294799613e9d39e4e68f1664a8f0e3088f528be997621990e63b3c9ae5314af33c5836a2b0885e3b387d21198f163c38746426996e0fd8be60f783c62bc887661ea4d665d8b7a8f2a3a66584af33c58f0e1d1909a2f9a18e7ba83261d69962816a32a2bc4ecf3c5836a2178bfe316992a1f4846666983de3d499aa935988a5eba8ce22091d90dacf162178c0e0da8fa63b384513e9cc0e3c48f16234988a3d9dfc23d9844e3b3c3821f4436b3c58f0e30387462b0885e3c48ece7e8871a0da844e11488d27f0987a3d9ea727da866ea279f410dac36a0e0a71e56a4ecf3c58f0e1d1885e2f99fa21c6996e8a1a3be1f64cf71a0866e78faa7283f4ac33c5885e3c3966a1d1965e21c871a863a1962b09616234964a7e88cdf21c871a863844a78f866219e88f21fe8c8343290e12b0cf1659a871a21c8efe0fe8802230c8c24354a2b151a011287e0b2853852614d8532816a1b2a9a9d09272c8c697a491b0f581491d4cd7652d47331b38e2517cc5f21b2462b17a86c9175c49e2b18ac21754613184854214f9ac1184da9e1529b79175cdb290f45c33448cd5159cda60188d3241d919638144bf13186c9022c6161b24063192a83d005c0166d980620259ba22fe8ac62af8aca2f7808a6ea85666b5932e6f091ee1e09afaa2d8ad26ed8a4a28398fa1d8874a6e7417f025a7d9022c0166d99ba234a808a1848a1d022cabe0059b669769ba22fe8bde29186161e0a515018dba212f9b9a0059b662fe8abe2f79aaa01883960229bb2170854a15986166b59bb60a1817e28393a5022c0166d99ba21e09aaa12f9b9a2fe8abe2f78d12422aa666f0a30a8b6a32aa3680266b586166ea8a4a6be9bb62838ad25f785326b79b85018c0166d99ba21e09aaa12f9b9a2fe8abe2f7808a344908aa999bc28c2a2da8caa8da0189ad616886166ea8a4a6be82866ed8a0e2b495d628a98fa44483123e981bd022c0166d99ba26aa84be6e69bb215285666b585c216886166ed8cde0229baa264aa3e283910e47991d23208d69022c0166d98bfa2af8bde02245c36ec85660059b666e887826aa8b3a2c9a5166ea89ca26485d6493a8826f085c26be45d76ea9ad612f9b9a2fe8bde6ed8a4a17185d5170daaa0059b666e887829459baa26484be6e6854a2af8ad25f545670059b668cf9ba112fc0166d984be0059b663de9bc215980166c89b65159c0166d985666ec8d1275d9ba1159dafa0059b668af9baa2b485666aa806a2ce8b26356899227285c20e5862a6b580a236e84d66ed87561dc8ece6e7462b2af983e2fe8bde060862a28f9a1918ac1a65a645c32ce8b261598d5a2729aaa6ea89922fe8abe2f787326c782ca6b59bae28f8a0668645670059b661599e721e09ba1159c0166d984bf17e9ba105fdbaa022ca46976401700587526be40176c780820229bb233a85660f580160b3814a260817e6e1852e34da73a75b417f15982ce0f5814a0228b3a2c9817e070c09a26f401715983d61709ae60059bc2)) (q (ReplayFast.packedGroup 6 0x46a9a5220bca96319440f62f85861b2889a10390ce439a25e680440f1038efe977458737b870e389440f226882d086c32297741c707189ee103821a1614e773768e756e7cdee3db870e4dc81d2204a9513dbd3728ca8f6d6e6c6d63d75b8b3ada4316e1cdee96441cf08b82da07181cd6dec85615d9e016d9c1961055b5b6679b4e6d5da7a3d49a016d3ea2a9ff5b1f0659b1d6d2c4aa7655b1f1b99dbd104c4128c75b0b878a0661729de1016e2f2016533f2e984660e083e54cecc368f45263498933a2a9933d304cc5e1d28742a808e4e3045afb1d29ee55e2e6d61889789557e4de72948c3028aa650c7c8c20c7955d6b9c8c69d65ad75f298123d398015f3cf4e64540ff6b580fd5f1d7ce5f15ad73d48f4a6015ac35f58429169c5a61499aab14a9ce5213cbea21345bf81ca16616f9ded6a4c76685242d3a27a87e0b45a1b009803a07a598f0308d369c95903848866278d586f242986d425cd4aa604fb33ec909516bc5ae1b258fb1ce87d963dc7368d350d3201a4a64344d7b35e8e295e6c16a5e658ef2cba62d637cc2661445a782185a6823586f2418a7e00d58670fa836e7859fa560fcc46a4057df8599dee16aa12516bdb8a16b97de16a9de55f7e11e16bc5c616b9db15f5c04a00b81e95e7c652821579b02381e9163c23229d4177163aa6205d844d5c6e6b636456ef012802e076569b00aa7911d3cca632a874e16655d70fea4da970551b15d86c9531df5214b853a71b524b565987a5bf98be492964952ecf0e38e8f394f5c01aa2153b72fa8c754e9cca232da74d4dec73a394443330e8b966b8441b30883ea3f88fe674d9cd221991a210c841a09d8c654ddd8ee98f53273c59c0d3fac3163faa35949ec19a30b9e89479d0faa5751db6d6971a21c9729474cbaa3afa4f542ddb7e901a269427c3265c8906f898a571408cb864489d3695a4f6723393d53ccc1720964f137e59c860a19d85342cbaa1f4878a3be4aab0268aa933de61a009a7451acde061ac4a2b28a9cc123ade1649e48c30c9831256f466b2e588c23a08ef90daca8e74e431f0c7967d0c8c36a0c89689111c20659243233cc836a3c5998221784463c38f123bf8746651871a865832221b88d288a902262843233cc836a3c584463c383220e08c0e2f984522618669111c36a111974d230cd0e3429ae1111cf320da8f163bf998223099450c8c4463cc906e0da974e3c599820c48322651444741b8f320da8f163d9885e682909e3c599823c38f122ff8c5a1d199461c6a1961f68ebe2618ba223484466288cf623aa0a1427cbe68a187d9426e45a691506f0da95c5230c89e230a34519ac3c619a9a020c98e9a2179b2e7be4f673c599829e599453ccc36a63a4ac300b814120ecc22488436b3c5885e0da883a5388ac26438f323d98f164dd937a3c38f5264489ae60788d53d9c36a2b0990e3d489866444f333d499123c58f12303a4d661b8f6611887d12b0c36a20e94e22f9a46a0da883a5388f16637970a21e970a5949f4a567a51e484990520ec36a3c598de59483f63018be63cc883a23498da5c2a21a405901a2199d3691698fe41b990e9418ac263d99129bba642567506f91698fe308a95e10886ca060a9e52b0c36a5948f1663783f63cc883a234970a636a21a4058866916a34a63f483b0da826a3c598de2178be62b0970a21e883a7eb4ac33cc836a93599122b08f526434ac32f9a3720da8f165948f329358be631d959e6378f0e63d810692499062bc8ac13ccc36a09a8f16637885e61b8876426990e3cc9fae120979e3d499122ec885a47698d93ccc36a594986e1b78f1663788760fd8f325c281fe5e64f330da986e3c5885e3c48c0e3d9836a4de8f0e4dd9652426990e61b98da3d4991226b8f323c598de21d826a0fd885e3bf8bfe2f98c5a12084462eca2b223a83c60f5979e1ac902e41b509b0da986e1b78f16637887609a96520fd8be68a4a37264098f60818a922559d9263fa2369be8ba611c8466636959e0dc88f243990ea2199d36916a36263fa50663d50371b3a2f540bc4ee82ca4027d090e211290ca40d9e2523ac01a23a502333d9b0928aca2a82f4e9f8ed83e52b0cb8e8e9466b2e6a3a5170c3821198451159cbe631c436b1f48f16159836a21b90d642645673c38f161d1436b2b0836a3c58efe15997aa5b890225eb456742d8bb23af866a3c5885e3c38f122ff8be631685660f183ba0f5945a9ea800e1708e9e82f9cc21518efa1aca0113a7cac242d8f162178be63a7853a14d852e7399c56729909e0c9a32a0fa8f5e6d299613a7cebe3c38be6745852a3bea0661ace32a3498e9d170ceee9ad9ee612585c1159cebe2ff9fae7f085667e3869a7d086b27ee8eee40ba6aa444c0aaa9946b3356853a14b8efa720932e7c5456718e8c5a3c986e24449f421ac86a64809e0a7da8d4a05785667ee511314c85361499c827eeaa6a7c5509b0da8f165cb885e3c38746426971d42dc36a3c590b6444972e21c971d) (ReplayFast.packedGroup 6 0x13ec3162248eb68c583721fd42ef2248eb68c5a4560dc91b63f88fe674d9e8642e906635c8cfaa9387c213e82ed460cd3e0bb50fb22288f13c0c3168c594a27f34e6b43ea4a9368c24a89240ef2d7801a03b42ef38d8b723128c2a2ac918a39a8f024818f2e8cc8da21cb82ee4605fcf6d986c97f2c406231a6a17d4c24e7624c97325a571724ceb6312a63e0dd826143dda4e57d9a3a371c3728d749a710188c626947fb1c683f6371455f6ae8ffa42e90ca1fe41771b2855e05d46f30faa21a1bca95d106c41a65d9f5243d8ba61069c927f2954e5dfa2364049a497f2d4ca7d45c9372490f548de21a2219235724df4a7d44df32daa969378cdf237858c7119a4c143ddfce631841a43d99765df83ea88683762219cd2100919a511954e1c39c926928dee3895c9351091fe2d99c921fc9a32a149a615ffe91e5ff58c7106997610690f61b29fca7f3977e0fa91da30aa21a0dd9016734840221990e2a41a95e692954e3769fde2324ddb51091fea77870a6988e262a38de63769a328dd8d7a99657ff5ff98c57f2c41a65da91e10690f67f2a21a2219cd243886ca89788c97f2c41a5df5fb3a61a855649caa20669b6143dc41a7ec99267f3aa6e61d997663490f655386de39c94472a58aa62a89fca69850f710694465108b667d48ace1189baa1c39a4aa969a621fc91b243d9fdf90098097f3c41a6a059277ec841a6a0aa6e1b29f520e0841a66a886263483f61578176118954e64981966d88aa62a89fcb68ca9ba692417705d9f697ecdf521069a827ec8cae00d88d251087069e28dea3895fb37d48cae503841a1b2a91e649d54e69899aa0658a960fd9b615ffe4025ff58872558a82931587761d992622098857e1cb72644977e0fa9b1252897217e0cc3693f5f5310687e17cdd97646d99a97a1cc2a8d68d97365938579dc596799c02a137587721d887261d5e3f79d9fb22b49fc5786c4821045d4311282e5731de3a731a0ed622cf429098b5aaa555a796688ce2d6a56d561c8ce1018851077c08e86681dd106dbae106468b0818689531d4c67d0462718988c218b557700f837e98d441b563841940be4565c7441b1f4902e0fa95763afaa2a3cd8c061068f4221b9586862a96e57784022a99d4257455875699586458a219106cb720c5836e8eaa3ea90e841a64855771f4902e10b8ebea8a8f364b18f0e55d88d63d055773af8f4221b92124af945e26b981d40bd02e55d58171b888f1573df7a387502f78f9e1a5738e561e28ef221697ae56b959656a958a0fd887613ba5de8318efe40b57af91590a60fd9929573d2c63af91d257385525eb95ae4af959656295d246b88761b58efa39c8b2e2a38a9a5778ea257657af5eb97aa64aa49665357af0c583a20dc9d3660590ea622a4025eb455315495e978fcebe966957755d9e1a78f55772d98b7255d5e3f55e96fe5c796e20c59e330e8a41a9005e1b935a91e299ca6655e5e175389b3653b460b18286c9782dcf697750fb21d90f91fec7ba18f87f9300cc021135e072fa844d780daba914a401764c3162dc83720e8981674d988a43aa3fd763d4f646d94ed69bd0fa5c859972ea8ef9154d9a646d996d130c4c215450ff0db83ea43f598b43e9ab9299d72e46d971d170c8d231d8bea170432f69e832e29998be5da99620fa8eae44fe4325fd432f69e832e680aa6e44f432f0cb9a79422db5669b432f5789a02422832e44f991e551999e1b7a2920fd887623c90e643b88663f1a45a690a5066949a2208181062a482a1647c46a91a8c7e2f98b323cd508b29998bd2efcc462e2a6ee2a489563f88b0e2ef8351299da7a0cb9d8ea479a0229995e25da999e0db904221e81ee40699624308eae8d0908a1f24a67a47a292234a4820538be63038b322d6a37291a845e88d954607c9a4230b819a5788a6675d900274d99629bb9a21299d9966478a666625d8f7639a7974ac372222a4a1475cf0621f83f60dc83a63f88fe674d90ba432886643aaa4e201a45a23c84ea1569a421b386be1ae844a9be4d9f3679d2a4755d8f680913f3d29a7d299e6ee44fa3910cbdb5669c41a30818a65062c18a068832d762c3827f35d770fd842175bc46a7995d4b149a0613fdcff644a49f327c8dbd742e77a1895cfb7de8e25733cdea3618e2d732c0267f25c872a78009296ca8a2965c278a4920a6945c0f5db9966a6c98c16f9cc0630288456f0d4165078a9a2a19a22a149a516eedb0e99e98256edc3f6a4142a71059cce0a94f0b164a5dd320cc82a03495f2f08f0a461837a25791716eac1d237b870e4dc84626ea5bb31ba91e5103c40e9ff9b566ebcebe3cd87ce0c85bab0b9a7ea38b5b5b432a345575d9629709769103c40e6d69a420fd8c221fa8c629ff99626d58986935a5de21b84765da8be63bf8c0697095d6405855a21984220608a4628f8dee21886ca8afa4796e8cf0669f440f6d69a426d599629ff95e262f840e551889a0dc8b7e3089a021b7a6ba23c9a2243ca9ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8c02265d50f775b954e23195ee77fa2369419a622cd9a322a4a56e041800a7bca59e6e188690d0c342000813e89e977e2e9a2366929f4a553901265d43430d090a7000841a6a3506f2da8a827cc47c730da9e50d0c00257b87c665d4223088846e0e082162c780360d04f8b58d933d39ccc4698343438ed805e0d0933d365c87e22597292d9c3ea0fd97291f1d1b61f1413f10693fe000c0022d98d9639c8f8a8d29c7641b83ea22590a65c88ffa734813e07c83ea5c88ffa2c39cd26cd9e166549f2a427995a893994d429d06e6369c768d28c2a0faa21a405886610898fe06694e141bd70a5c7832671da34a222975e526819a105886643988f2417c6ee5b84f8b365800239c8bd23d3990e6cd996d1bcc3ea88686f240592f254c4d972d980021068d9539cc7ce2d94d971f3978665f9b366454cbf3b08eba7de4b67000841a39c8d962d9957a56b8f4e57a8ba231b8be28d295da3c188960fa8ace32f95aaa5ba21a405901a60f90c256295de48aa85e4924d9736595f539cc0021068b6657d957a6188ba28d28c6e2f98bea57688960fa8ace56aa96e6cd8eb6886959e405901a21990c2562a90648a87c21b2924a1c58856a184b67000841a365985e39ca34a0008b665c74e730008bd1365cb720c58c2a80097852f4cf4e5dd4b67008975d2d0cb4264b887661f4b432208872623482f222887e64847fb24291c600d42ef1729d79000c2ee53282ee10680022d08bd236587fa3d38b6630a991666c83260fd922e6ae9a4e2199dfe467882e69a4d972f48d961fecf4e64599b263588761fe997d365cbd23d39556512944e91b4bd36a299a664398f265b400300082ee1068b423658f4e30a954a643996e0c98eb62228e7263286de43e9a6e43890e62f490662198d723cb9fce1058e02060819a6969a463578dee68a8a422daa5b939cd96e222990e0c983822ec8c5e76288c609098021bb90fa43988667f38706a159bca3c84d972ec8c2a6a28b66555997e645832660486ee36598d6220a40239c90e62a98a9635c9a3a69aa45e363890e8ad4d971bb99160c98b6630a9d8a7d481f269a8a963199cf249c91b22439a3a3f38d8e99c82a12d0c7ce0bb40030bb841a0009d6a08c9f6e21b8d3e101aa7e14584621f38d9623b8b423d39f426009a5a632886a38086d61c3a09d365da8a6049a6a6358a861b58e7134fda4e3d39a45000c2ee7db8406a9f9d6a1458232118826a0e5841a1f39b9e21a9f427ed8d3e36581369228d8e7209b227ee94c635ba7220004d9768e8b426534d3f0e28b426568a8e65b4b433d3a936600455365c980613b98cd0e2da8a2a39a690bbc2ee58ca34a1068c2a154838a57d945e2d095d932fe34a5768c2a5178b4356a958a56b819a22286ee245c3f67a245632a7810a9e6438b5eb8e560e2841a15883168d28b4200889152d0d99246d9951158e34a1588e560e283f1158e45642983f664b455315482ee2d085621f449670c9906e105456310196328d28ba22b385628dc8d8e2f995da51786063a1877a1e2a67621195de23187b656546073638965158d6328d28c2a5768562395945e574958a2a798521bb810a60b45638d29632576814a51795d2562819a2448a9e1bb810a9e68fbe9639e2e158800a70a9cee0c187a618187112d0c55210695f52b7e1d2818852e82e49673be8b5278389be258c33238645530c582ee58ca34a1548e569158ade45b900e53b9cb665445530bba34a106838a0fca34a58c838a1544917653a84e45747c73128b722aca4560dca3163ad888a7a18fe23f99d3645c88f633e90ba4198d72a9387c646087c1154c3161549952245819a105900274d8f8a95c83665e9491753a9bee52945538c5888a0089d365f9953243a8cbd0fcd0f665f438b0c58ba230a8d8e3be8b5278389be03c890e3658399032c0f241240232dc83163128c2a2aca4560dca3163ad888a3719e863f88fe63e1917623d8cfa24590ba41988661f0aa4e1f1841e9078e360328d3e0fc83ee3cb80224618dfa25942ef10682ee154838a65f45573daa29e0de8962445438b0e285533d385510e2d9b246d95f50bbc7d210688ee106838a1d58b420bb8c2a55595f60dca3167a18fee74d890e41791a260498d66a286ee13ba65604092222a58556a879a6a3568baa8ad4b43106838a1d58b420bbcf4e63282ee57a4b4357da4560dca3167a18e563f89d3624390ba43a98d6604888289784ee1b287ca4dc8ea693e90f50bbd43250a82ed0e2c38a23bdffe65f438b23194a2048824e00d8482269838a0e38b5a2cd8c5e2d0888a3d3942e57aa5e60c5a45679e8e561e187761e380923be9ade23ba71295d9cea6004b432d08b3657d8316915a3163958fe68fd886647a95567f39f571c1a855528c8c62698c5e08b870a4818e565289f567ffcf4e65b5f5791598633d395e9528cc5e26988c608b870a4818e5657da45665f52072d08b368fd91ea1b1518b56286e21b247f761886e2601423308c9f55) (ReplayFast.packedGroup 6 0x4399a2a2198aee426438b20b95e9032c1c600080223d383420e2996e2e5840622287ce552942e50d990e14398ca1b790fa43890e643a90ee41f90ba219905a3f1980213b87ba1a29a5a4639a4606685621059a2a1d68d8e032854d1a2ce021a2450f50d942e5529f527629a5a07c8a7213490fa43b8fc69029a4612d9a2a2a4a66e60044d31bb9801128c40623184a2272438b3c988ee0d087d257a954a2e58e8a60081021bb95ea2229d2a23c8b864389a2a42e8d8e6098efa6328b5a269429f21c88f266290e22ed9b59071c1c60e288ee1348c220a781c60e2802255599b20fd887260486ee23c998a7a290f20c191aa488aa1e06684b669344d30719a8a0e2c0220e29bae3af8b96134939e4e687d23a2a27d134c4d21f48c223af8b963a291d23be850e4b092be46b450f0dca6ba4f893e646b44d34b187d23af8b963a28efa49f91ad0e2dbae3af8b961f48e8a3be942e50d91ad071c29e0009a7e000802255181c6658840e0668c22935999e0fd887262f86de7a2429f0a79f7e23b429f00080227df838a14384d224c819a2a886b207c8c1263586de0a78fc643ba4026044c1307c9f5269aa4162d0c6ee60446b37df89322a884d230b8122762886e635981213ba40243890f242e91aa9048c65134df7e24c95f630798110e2df7e0e28b962af8406317850e30889324ae944a693918e4b68c3a69a83fe2a584d257d838275c8b5e604800e2d081f203992724abaa1e39e86b236384b60f1a5d12d0ca9676298d608184ee78a44d30dc84d29ae80f2073aa1d29cc33a0d1a5e524cdf7e555450f7df9a890ffcec273fa272954438f24c8af90e2df7e0e3402358c8022000838a0d0850e3c98a7261888ee118885e3c9888a7eb88da4c88bea30283fe3049fa23d399a61c6990d29cc7ce618450f3d384062e58abe3c98c5e57a83821188232143a7de75aaa7ea33821600d88ee50b9802632805e13b833a949880e7d0438b000802229c8f4e0e2882f3c988ee66990be643438b0d08f2623b9436600882e0e298c920bcf266698f0623b882e317822e1c28e8a60099a60fd837250b8b968fd8abe2d08eba73e8eba50b99a61b2981643988663ba9bb63878e766914b43600a3f63be920236386be68a855a2e1810e4344a730088f4e29c83961f44a7300080220d08e8a0e58f2623b8b4263298020e2d826908a4010d0cf260a9e7fe69c402358c834200880024cd838e0e29a8a69399b229c84621f3885e0a997cd29cd5f629c97ce9e588ed29cd5f62e58e8a23b98123658a72a8798d6363981d0a9c8ee0a9871a4c89fa20ff87410e2cb962af8c5e3258f6e1189d6aa339812635838a23b4f6f1f48c972e588ee3a287ce57d8c9669398122d08a726354dc73638e2e32f8ef9365ca9a74e4a732df83729009e3243a90f20c19d3646a9c3e0e987f22f8810e69a8a72a874c970dc98062d098ce154888290090e243a90ba74da4121f283a63a9810e3be8d8e68b4b43317822e231870a48189a50e3e7fe69d438b13b86d67d09f3a1c388690d0c0220d0821a2e58ebe3a291d23be8d82535a4650d0c0024cd9a4208680023afa59a658a4d61f381c6578999e62f83f621c97f690086d643c9e8a46a81a694086ca1c39bc1071c00269c402300089fe4fe834200893fa071838a2178b424ae97ce66c944a0e395f60e0846291b8f6e05d98d50e3d21e03c81cea87810e604438b7f68e8a75c83062bb95f66a28c22a8799b29239811071cb962af93fa31781c60e28b425f398d623b8c961189f6ea3398126e784ee0e34c9763588ee57d83122df9e326b54b434fe9a890e3c86a7d0438b1018e8a75c88ee2bb959257d9a8a308aa1e5129812463838a74e43434fea4d67df83420868b964b19fda3a283061dda32650b8c224ec936a4d19e024e643434fe89fe04f42a72368b427eb41cf363a955071cc3a08b81c6231870a61ba56e887838e0a9805e8a881cd0a9c49a12786b504fc40e69c40231039a75000c13e0a98ba688d80027d280220d08ace429954e5df98d269283ea1b781fe1ed819a79f9a62736901e2a78fc668c8296893896a03c984d106cc2a32542a7008800243d977d008c13e53290a60a98002692802257b42a7106813e30d8c760d0800255395ee63486de9419a3288d8b2e0a98ea269842a704183162558a9240c82a624381820658a4213ecdee1b2441b04f846a9be9e1e0d080027d2841a57b98d213e9975106c00210695f26939a3637199790d0c00245d83424608d963128b6604f915e2e9a2367d28c2a2ac977e55399aa6928f06482a45a6988ffa73490de10e89d6a745183000834245d8b6604f915e2e9a2367d2841a66b97825549a4e21e920a9169a663fe9cd231b843a2f8a9d145dc13e532915f0d080027cd95ed43dd0fe57b509f08ba46a11a8bea31f8b36113434304f90f62e9a2367d2a27a0d080025df954e69283ea427920a68c980e69850f70d087562b3835a0c990a604f800257b9f8643d9a4a)) (q (ReplayFast.packedGroup 6 0x15843930d09c76551a34a69083926eb976d0e4d01248299668a499550d0c3920d0a51e5da83ea65898be3ad913d0e4c342947958e70398c2659a49a5fe43432e88c6e2f9a5de2fa8be29478c168d29a420e4976a0faaa2e0d0941665895e2507a21a4dda5ca405954664188661c28e7ea41840e1b243432e8a3f6a8b83ea312a34a690941665895e2507a96e8868eb64dda5ca405901a734902655199062199d3643090e2a17a90610887ca23c9a525fd86ca060853227683420e9999e2c09ba22f543932e88c6e2f9a5de2fa8be29478c168d29a425db942650895e665983eaa8ba21a404a5ca40595466428866a17870aa419a5661689da0e48e7e103ce2a3898d767de43930fa996688690162198422060a34a690a906616aa2e5799cd243888f240690c274da5ca6429012551836e31394225098ba28fd97fa0d099a26e8917a2c08b1692183a50d0c70a67e885615daa0689d873a7de4313368a3564ce41c72039abd032cf4e55540570158022032831207183ea0868f4e23b95562218b423d7431307183ea086a8fe23b954a1348f5d071d7763d3821a5e140cb008805600087ce03281c63d388963c9954a23ba21a4589801071cbd2032c0ca0718312308834265f955620590120c19fda69343433a28b961968ebe35886b28fda65a97789862f9886e70f83061ea88164a443136a28e8a2e5865a3af91d235886b28fda65a49d92b64e493de0db984a88641c75519a72103901265840cb5da97863a28b961968ebe35886b28fd9332996405707183120158f4e0fa980265b9b8a632405707183120fa8022032805623b88866049b9a63541c70c4802203283921c281c60d0872a3ba8f4e22583ea600943665b942e3d786e218586c91cac022032839207183120d08ea61c280562e58ee63ba872a23b8c222218376886881640697ce0c190c22be87c28ca9b391cac3eaa3f997250f943a3d787f6185ccbe38b43430d08f4e22583ea600990e50d996e50b91ca3d783768868eb666986e240686ca430aa4e1f0852614d87161ca8eeea929fba1859f251cac5761ac8b963bea3f6363a2723948cd67de86890d0c0566a28c221c283ea23ba21a53090160c18866108818238a870a2e58eee2bea9fa9f482e5071c3120d0870a00880ca0e481c60f183d63d388960fa8b96600990e65b83768868eb63d7901a1b890c21b2aa4e1f084ea14c85361ca8eee47eaa4a1859d151cacafa8ca9cb90d0c31200880ca0e481c60158b961ca877a3b08eba3b983c63ba8afa8ca834221787467b997cd0d0e32a1c28342346a9b6a51886a2c2477b00880ca0e481c61c286b21de87b73bb8e290d0c70a0fa83424ae88ee3d7981251286e257386c90d0c86e22193a20d0477b0f18b962af9c3e2bea9fa2f68be2516a85e3be8d763638946009897d0d0c70a4b181ce335a27221a858a0d0472b0159a891accb963a08d823be468b36faa322f8a42e70f431300880ca01597763d380225e141cf15d9fb1071c05607181ce3d381ce57d8b7e5f38312a5ea019073da8a57a88969bc901a74d990e0c4a5caa66839a4cd8b8603c81ce68a41c701581c65dd45532a0a5590e4c7ce03280220158b960e485523d388ee60495f622183768868b7e4069cd24249d3646683060e99fda03c810e693aa1e1fc8d8e4129a69154c05607143930088476032865a0158b962af97760faa8fe0e488e623ba8ce7d185523ad98ca90c98010e4c02203280565dd88ee8869cd2438901a4309d363a283761c2a8fe2e588f26a295ea50d942e600aa4e1b885321b283a62e18dc668a405708692c63af8c5a2e58abe3a28efa474a3f61f38d8211da65a010803201581460e492ae9afaa2a2358985181c34624e434320fa70e21241c73d39785032c0020329a72086a7fd032c02200080ca69c8c22103999e9ff95d62619cd21f3919a57888d6943870a6f040cb0329b4e5d9995e62ea21a73490e290097f1032d3420a9402303294ca00840f71b78fa5008c02294780c9008c00200880ca0d0954666783f603d98be1b788768d281c503dd99e57880f6641996242fa4d669f40f766783f650694122e887568d2a4d6690854e69f9ba230b819a9169a5221f8ffa40189da2a290ca2c38a5a39c913a2858a1a2008dfa37f8b022c48ab62ae8cf2327a9263dc81f61ca80f6475454f093a68229d43438968341143ddea3ca9dd50e2ea7a88743430e299620d095e2551a34a690819a222837214399060c484163fe90022198b0e74d90e6957986a0e688f22c19a2203c827aa498d8e5ba9a51143c3422228eb6578a34a69095462e8850e688a37236386061e28e861dea6768f19a5223187b662f450f0dc95462a781068d88fe23fb90ba3f187c29e687161ba86de1b298be231a7110e2c4668a343439479f7e69f41c749e9a41032c1c63d380ca000802207183427ff838a55299a6643a47243390e613490f90e2c7ce7ff888a552838a3a295ea66983f660081021bb9d2a23c8b86) (ReplayFast.packedGroup 4 0x7f747f700884ea15d87f619691da1c28c2252d91fe65d94428869cd2438919a60298161b2880268c9cce35e8e2673d8dde959480352d8b763198dda2a69a491fdd40e52d47ab00080226d5458316089f11dec9ee12d89260ce894d15dc5761cac0221f5465b008977d154c9da1544577008872a15d84ea008877a0d287aa308977e52da91e6349976886901e7348fc6466865a5539446488a93268c819a12d9a49196c02215d84ea1de977e52d9976886901a430a91e634888e0fa834a2e68abe19687561fa839600087f61c3a8ce60286d613ba4327ce9eaa1ee8eb20f582ea1cb90aa72f47f700885765df94b665da21a73490e2a4798d222386ca60598091eac02215d9a865dc996a8869cd243897fd1dec022000908915dc02215d872b3c994b515dc022a9b9a8d157c38211882163a745030fd8c8289743433ad8f0642e90ca1f2834220144eb00887e1103e14e824878a1e0876e1e184ee85ca03e84f9ed64d88502aa8433f0d3833e979429f1c68876157829d0d0c4ea15686bd015ce8a08640230008022015a51e0d043930c88f350d0c3920d0840e71d95460faa34a6909376658440f0e497165b7888a0d09c76551a34a69086ee88ea3725d58fca))) (q (q (ReplayFast.packedGroup 3 0x13a80220858cae23480360a79442348429f0f984ea085834a0c8a481085c02215d98760a782161ca88ca1b783f6308802223c9e8a43c819a46a86591cac022553429f0088c2213a83060d288ca644829e65d465b6929222a8543e715d802266a84ea0f9834a008857608591daa86977e65d954e0dd90125119a4a1da84b63b343e70088576085847aa86885e0c8aa1a2008f365b99fa1085c7aa00887f613a865a11892c60e08c5e2e68abe1ca834a0f9a8ce0e0846208588ca65d9442602a3b613b8f829494803644871a65d465b196802215d8b661fd88ca65da20e73490e2) (ReplayFast.packedGroup 1 0x85c78a89a400300882160009a79085e51e085429f38986a2a7241a338081a1085c0226a080220009b5615d821600899a9085c022a8683e6)) (ReplayFast.packedGroup 0 0x33f2348d220cf9889085c78608543e71c1a945))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,31490589),(2,23523794952),(3,102055),(5,55399466),(6,8142874722520726),(7,5316783586016496644),(8,33451704861),(13,105667),(17,9998206727889413),(19,7260098809117840),(21,34290920149),(22,3970782161138707109),(24,10492577332614666),(33,4230174511228949),(34,31859231276),(43,14595962014357),(50,17474099905040),(52,20304695940),(55,4439367419224727175),(59,4439367835574685334),(61,23370949137),(63,17488091841064),(71,9579574518357004),(72,7894381188948110),(79,15421639006237),(82,26883465353),(83,34290097823),(84,22859012653),(89,8811378329066123),(91,19670830431770),(93,889523586546417433867823),(94,27291900075),(95,11360360534662),(98,104173450032609322845667334662),(104,11760318273576465),(110,4830535842255608324),(112,8177644761322117),(113,13150834484885),(115,8105487425953453),(119,14045654620809),(121,27425579149),(123,4261783715721736),(133,30254922421),(134,66974388),(135,3735817411837107844),(136,2078525025237789647503),(138,27836097159),(140,14250072158865),(148,7297069752066186),(151,14179607584911),(152,5174290599591316502),(153,16039071025805),(166,13080230441617),(167,16245633416879),(169,34150131796),(180,6204429132964492),(187,6625675888056869),(188,3717098084220822031),(192,12252775786643),(196,605527382910294641493230724),(199,14588946967061),(200,66975412),(202,4973807084423358980),(203,17070924277789),(204,16315023723145),(207,4601179247090680991),(208,999405480155292477593236502),(212,3811435706829984263705),(213,10068167992557082),(214,28501422229),(215,25679437446),(217,19246962976785),(218,1750639056302920217),(225,4439367835569164935),(226,7261060746520208),(227,8599858837792901),(228,66972852),(230,37587527688),(231,2784586084132881),(232,19253279076884),(234,16309915047562),(235,30252809881),(239,7119221595119242),(249,8316385888651404),(252,4582848597644061213),(255,308845357888066572226860500122),(256,1750392832935080982),(258,25146241683),(259,898922238462915147227183),(260,34274623647),(261,38125447180),(262,2995972832769044),(265,9997659120350228),(266,14592727393421),(268,17143954774724),(269,19662099985430),(270,19662099985422),(271,2784039555587615),(272,3091958432413905595406),(273,11967799501327),(275,11016497343630),(276,13078217176214),(277,15487425658510),(278,8952315788472974),(279,13078081645710),(290,1025689331325168799241),(296,2309344394049402512516),(300,10277415978813956),(301,28642218644),(302,20075359784997),(303,24336730668),(304,717063977258822983473187844),(307,22181617672),(308,15406064755217),(309,24204364420),(310,30648916133),(311,30646815364),(312,30648912516),(313,32530856627),(318,62233132),(319,59091616),(320,2200047870881323549),(321,10351220965264902),(322,10312394461958160),(323,13081970277900),(325,45698694),(326,60382375),(327,30915776134),(328,60378758),(339,15490927648415),(340,22962928652814),(341,35880720423296479511119624025877120553988),(343,1995748864086720455825),(344,4902630614204955153),(345,33747742880),(346,10492233332577802),(347,16040144767620),(348,10492234943714826),(351,605380804738976608546262148),(352,8812342414243501),(353,53828241),(355,27836104337),(356,17273598859435),(357,16103756617354),(358,16105367230090),(359,16105367754378),(361,1737170469835320349221),(363,8316454742086796),(367,4402140014942677037),(368,17553711513241),(373,16317849118379),(376,4494255456309579973),(379,219929),(380,31859234348),(385,14872049169029),(386,31859237420),(388,8177296181584425),(389,4494291737770023586),(393,4259608950401489578),(394,31854512684),(403,60378761),(407,61165193),(410,17144227412181),(412,49637421),(418,1182846383176476635009194),(428,33484819157),(434,88108),(444,1884165210340131618333),(447,923491852253352173572),(456,11842739051140),(457,2236207379967984883362),(459,10774259677816338),(460,120881),(464,25011775122),(465,32529541299),(466,32527967890),(467,8070027237218475),(468,34152500960),(474,1750498386051349014),(478,1968278351810740695684),(485,15491049798800),(486,31317642895),(488,1118157802722487996950),(492,2290613473953724945),(493,65399472),(494,21311373730854),(495,8598067157198895),(497,15489449941644),(503,1317342342434532369),(505,30255966360),(507,3912966606691853),(508,24202298039885),(510,26626317983),(511,34290103983),(517,3241436388276756),(522,553542475641750233030148),(525,4006951489216804523),(526,24202294082065),(527,13081982624938),(528,923799119578130554884),(531,8811305308611754),(534,17556943494311),(537,213789),(560,31320001165),(562,33344805934),(568,7499696068109),(570,3418729147281942),(571,34150056502),(574,739295614446381840913),(575,739295614652540271121),(581,1659615915597117964),(582,26885824649),(583,11406619797654020),(584,22276404709925),(587,1178012975165693229614230),(589,8072368135432852),(591,15696548434117),(592,14595962014340),(593,15695473642116),(594,15696547383940),(599,17999170370864136937159026613852957728838660),(600,15971426339465),(601,2995972839062028),(603,4439684908055106198),(604,12885122300280366),(607,15833181032070),(609,66974398),(615,5911824375046506504),(616,3027448872040132006408),(617,7894173419909270),(619,8989158574228642),(622,31329689737),(625,31191304328),(626,917867026478157557998724),(628,2995972839059985),(636,17211606277802),(638,16108059989642),(647,3429362771925957673),(650,4185966545633038886),(656,31729223820),(659,23801450149),(663,11757088458443790),(664,11759150178276366),(665,6555171309239325),(666,5156593958729039374),(667,54367430),(668,1968079205579958332047),(669,54367374),(670,54365326),(671,27836124302),(682,14526704851081),(688,13763663172230),(693,11970670340647492),(694,8316454204688544),(695,8175715909410857),(697,22280832846357),(698,16866927020693),(699,32805067465),(700,30246252693),(701,16796599294612),(702,16796599290004),(703,12805193629215),(707,211791),(711,30253334161),(712,285751209015147019488996360),(714,14041896524423),(721,7859057902817321),(722,17073763355273),(723,31737101994),(750,31856875685),(751,2182526808952676878),(763,1839195711235432463),(768,14521326185614),(775,3418182885061137),(793,24202299093072),(795,59095256),(796,30256771232),(797,30256742041),(798,59095200),(799,59093152),(803,25168269057070),(804,3842321375841801),(806,8326479101469),(811,17551295594137),(815,8777914221419170),(816,32677140652),(817,3536461238472030737),(819,32944525492),(823,16243075667108),(829,7259960962522765),(834,8777844832696984),(847,17484865378369),(848,11704633156143),(855,54368969),(859,24755145314344),(860,213845),(862,60658352),(863,4602520039787431074),(866,19662509981198),(870,188203),(871,1967093105219360811),(875,8354875116201114),(878,62212749),(882,2003438906652758532),(883,3970782161138690185),(888,4367838968524921506),(892,1533938090377750545),(899,8316453934678061),(900,6625675871271441),(911,17281938999476),(913,12186470390404),(916,17212950832818),(922,1533514918395656729),(923,12186470390409),(924,7444245411029359130),(925,8530935485400226),(931,739042883587415481352),(934,33350330548),(936,54368966),(951,2290824721524350484),(960,6057560544391697),(962,8989151042558123),(964,6203463430086673),(968,7825802240273542),(971,13449173917031486),(972,7259960828305030),(973,66974966),(974,34291182782),(975,17557075358865),(976,66972862),(981,59064473),(982,4263157299952153),(984,24997821983),(985,17548748612767),(986,7154040715702963204),(989,7298155903778819076),(990,64313509),(991,1443723641817145870),(993,221977),(994,3140005337042775218761),(995,203529),(996,207625),(998,201485),(1000,1118156606040701152273),(1004,156431),(1009,217873),(1011,221969),(1012,1443936741721647121),(1013,203541),(1014,24753123380773),(1015,6626779710703756),(1018,1533935066317859857),(1020,5660817893913029146),(1021,22620525571080),(1023,261619953289292993272517188),(1026,12942928595084),(1027,221981),(1028,2713670806944273),(1032,14818128023269896),(1033,221983),(1035,5567113665722905),(1036,785430348292074779144),(1037,60873265),(1040,19662509981209),(1041,23802224685),(1042,15971963998856),(1043,65376944),(1045,188199),(1046,215849),(1047,10866414337041),(1048,33482183344),(1049,211839),(1051,2996110820121608),(1054,213805),(1056,217903),(1061,61165199),(1063,30244945553),(1064,3392911073898684463),(1067,17556950864097),(1068,8316454204688524),(1069,8600685085300936),(1070,211767),(1072,215863),(1074,211771),(1075,213819),(1077,24981569055),(1078,4494221511301360290),(1079,7444245549811274778),(1087,11416648217),(1088,31188672143),(1089,29980457146),(1090,15696548432516),(1091,12941554112015),(1092,31320001173),(1093,7588219999861902358),(1096,215881),(1097,7659221030466258952),(1100,213837),(1102,217933),(1106,217935),(1114,2236207379969595496098),(1116,7444104811786046486),(1119,215929),(1122,11840168157720),(1123,3844364161122124954),(1124,208745),(1125,208751),(1129,181071),(1130,220001),(1131,17556947960994),(1133,5849088801305),(1134,1173120569512309774),(1135,7081983121665035268),(1136,11980319313541),(1139,203625),(1140,34290919625),(1143,10488935200871949),(1145,849723348029407507473),(1147,28369562249),(1148,2995146326294041),(1150,8174891275718697),(1151,65126595),(1152,8671190866568359),(1154,5439181568529),(1155,4829585862192536068),(1156,5849485163033),(1157,32936921749),(1158,16312200422059),(1160,24202299085329),(1161,6597182617747481127),(1164,1588262417285523468),(1165,4474160561693),(1166,1792762621681473227908),(1167,10915477798539807),(1169,23795670665),(1171,32945579709),(1174,2678969353654309),(1175,16243075664012),(1176,7895065158525480),(1177,11839114910345),(1179,3417152090290708),(1186,1948551218563944980),(1187,4258022896404834885),(1189,1765056935134679604873),(1190,7253279305906705),(1194,472901975265379155712518),(1196,23130361487),(1198,66684513),(1201,195),(1206,33480354509),(1208,31319214733),(1213,15490522110117),(1216,7516303142908367898),(1221,30254907025),(1222,26881104521),(1225,8987709011490466),(1226,46473772),(1227,64309897),(1229,30118296093),(1231,15483263068296),(1232,34290890415),(1234,17139791923348),(1235,850138490570293909512),(1236,61710025),(1237,13491065852421),(1238,19251262140950),(1245,2290541591094637585),(1246,8813030826407605),(1247,10281065629633037),(1248,12184992418948),(1249,11969020128410137),(1250,17555203658922),(1251,19257708261908),(1253,6627055126257291),(1257,17554521816226),(1258,2002345645007969798),(1259,14179603856911),(1261,30240749209),(1268,5660818100069358106),(1269,4006810747964042377),(1270,34156347932),(1274,14595392834112),(1275,2180937797416389270180),(1276,25682068111),(1277,3535612483677987336),(1279,34156429377),(1280,3681984076846471689),(1281,58040006),(1282,64855754),(1283,17546996429457),(1302,8670639495398041),(1319,2346092744527199895056),(1325,66711776),(1326,34289870526),(1330,59063961),(1333,66974429),(1342,3826100226458157086),(1346,4042272049052555840),(1350,25144677932),(1351,17556945845913),(1367,3392558813824700964),(1373,1163827537165161588667027),(1376,7084174932779660),(1377,8989219897300127),(1379,66974433),(1385,34274623118),(1394,17548607042193),(1420,33479278225),(1422,11965929635356),(1446,28501420683),(1449,1003025860458587750410765),(1466,15973171958408),(1467,23124058253),(1472,31855302285),(1475,1425428733492999185),(1478,2291601657314299973782),(1506,6626779440683048),(1509,16797136160921),(1510,14041903602313),(1511,3392699677059863567),(1521,17488091840552),(1525,27425580685),(1527,4402140015747983405),(1539,59088585),(1542,19322528609300),(1544,14038809517709),(1545,10915890115400217),(1546,3417148868537364),(1548,2272956331818542517910),(1550,188265),(1551,14680278366460442),(1552,4494291604902610082),(1553,572219426876885858787854),(1555,523258980963656271145279112),(1557,2995144709913113),(1561,5845323887116),(1563,99982),(1564,27566103180),(1569,3665026476184084),(1570,34275409550),(1577,4581787969412429343),(1585,17553714658969),(1591,23380213668425),(1595,33484296391),(1597,8809175004834451),(1598,17075094251160),(1600,6626363335532074),(1606,12118160642695),(1607,34284584593),(1609,3418735590519825),(1618,11496591528580),(1633,4582205921134403103),(1635,970258039749507813892),(1637,17144231350473),(1665,30254925972),(1670,27425577607),(1673,2994939356789273),(1687,8316454741559341),(1700,2253715536025596480021),(1704,61956201),(1705,7859056560640041),(1706,3392908721572302373),(1707,1996037588076756799529),(1708,8318861532272685),(1709,12185801661065),(1711,25011775125),(1712,7473129860442765),(1713,29942882831),(1714,2003299476452690441),(1715,12805221734053),(1717,66699304),(1718,16035037138597),(1719,61165190),(1720,16797136956100),(1721,14250076356238),(1723,8530729332988974),(1724,30107057301),(1726,2254868888485369029685),(1728,6238580965450381),(1729,31865277069),(1730,4259573763872444461),(1731,9857678891561489),(1732,9857682921242137),(1734,3212344186721561108),(1735,3392908996047550993),(1736,45173397),(1737,12874072276633),(1739,17070931634752),(1742,8596278272615957),(1743,8740317004098064),(1744,8811238461092944),(1745,17273598334602),(1746,3392486784657281548),(1748,4006810747020841606),(1752,3418735993173004),(1753,19522378803217),(1756,65376963),(1758,8984889764174495),(1759,32808217284),(1763,6909067620293193),(1764,6203396457831564),(1765,8316453928327717),(1769,3908838338076685),(1770,7473197636989585),(1772,1659615913713087505),(1774,2290928621338243601),(1775,17140195103368),(1777,6626366312194093),(1779,30646815369),(1780,31317904009),(1781,17479753040447),(1784,10387031881980974),(1785,13975604524722),(1786,130771),(1790,8315629300946988),(1791,27418237485),(1793,2784860963086856),(1794,19251265810961),(1798,17141404625556),(1801,2356020573932263062033),(1803,3428939867694849544),(1804,6697148177473032),(1806,2182526810299048462),(1807,16797136956052),(1808,6626779440683072),(1821,33479275153),(1825,6166621318291976),(1827,4006950936505037973),(1828,2290930479854796317),(1830,7296518382492804),(1831,3537448886762244137),(1834,10280714513697284),(1835,18274600968),(1836,1804823127164985353),(1838,4401293662086260232),(1841,6626779434868783),(1842,27418237575),(1843,30788640941),(1844,211743),(1846,1443442098927313420),(1847,17143954770068),(1848,34289608370),(1850,1755617073034107052073),(1852,6677218756628),(1853,8989294401258658),(1854,8530449609611938),(1855,8777913827689634),(1858,1116363450764034433948292),(1866,2290929309608587784),(1868,4185192348241666089),(1869,215833),(1871,10106032023692310),(1872,3446953510694623368),(1874,6625942697169447),(1877,8671397024998567),(1878,13491068016645),(1880,14595412521561),(1882,12874072011409),(1883,15487026937489),(1885,19528694905356),(1887,17556948747426),(1888,20218437193225),(1890,12874072011406),(1891,6554200229294608),(1892,1718684699341426276889),(1894,4185192348235354633),(1899,23128252557),(1908,16247378249883),(1917,5378642594998538279),(1918,8354870812833434),(1921,15208520952974),(1922,8989156962305186),(1923,17142341012616),(1924,17002754574472),(1926,8987433185915024),(1927,30251761297),(1931,5814777597415953),(1935,8598481082067029),(1944,3392558813810020900),(1945,30646815371),(1946,12806028872324),(1947,37732252720),(1948,24204364425),(1949,8248834508543653),(1951,10067203499766801),(1953,5850289943062),(1954,1659615914115740684),(1977,8597929985124405),(1984,2697502222100552785940),(1986,823619611160608790232206404),(1991,1533938094405071377),(1995,7659361836674353164),(2002,59060881),(2004,14250076356249),(2005,13081845258918),(2008,7262022815260301),(2009,8777844836616836),(2012,30916562575),(2014,8530935482505890),(2015,34290890399),(2016,16248049867404),(2018,11686650724760081),(2020,6885977045511994415),(2023,11757019067589134),(2025,9998206727893516),(2034,8809037428513439),(2038,17139791915668),(2040,1996225517576),(2043,2995972833294873),(2045,21998972984849),(2046,34290891963),(2050,24270330934284),(2057,37722793996),(2067,6626778903822377),(2078,60661390),(2086,19257708261896),(2105,64309892),(2122,47270111824),(2150,26881365641),(2159,4402422455215368766),(2174,61168807),(2177,14038809516682),(2178,12393570708109),(2182,19662508932637),(2183,25543124622),(2185,15695473642125),(2188,16247378778820),(2189,59093197),(2191,66944187),(2192,15489718391438),(2193,27835850399),(2195,30253355662),(2196,5984022706571452940),(2197,181021),(2200,174877),(2201,33482459849),(2204,8847113526539938),(2205,1088250721305268557792410),(2208,54366862),(2210,30256763552),(2211,65389216),(2212,66962127),(2213,16311526184591),(2221,15971963998916),(2222,203557),(2223,51730597),(2224,203589),(2225,17140195103428),(2227,207629),(2229,16040145817797),(2230,31320004773),(2231,199467),(2234,19661164658193),(2235,28506688165),(2236,27432946341),(2237,60907629),(2239,566865534806481813436712090),(2241,2001325298223685642),(2243,2057554399915956258),(2244,3697732239499279),(2245,19252876425753),(2246,31856088719),(2248,203559),(2249,4602449325162325154),(2250,51734693),(2252,199475),(2253,199463),(2255,49629837),(2256,4474699276319),(2258,65389261),(2260,8322989976095),(2261,6838640511356036),(2262,19252869607958),(2263,2995972832768534),(2266,15973979624072),(2267,7984500744212),(2268,59095241),(2269,8989020060222626),(2270,3811381663634458186262),(2271,31319215759),(2272,32527967893),(2273,2995182453471332872),(2276,4902700979855825932),(2277,20493313791503),(2278,3681070253720017546),(2282,2995146320525849),(2283,4385324640052536982),(2284,4511425704497862283),(2285,3500503712831706249),(2286,31858448013),(2288,33335619733),(2289,15212555105970),(2291,6624293302837772),(2296,32943220404),(2297,4258024136435341862),(2301,33484295896),(2302,11083872014982),(2305,15695473642133),(2306,4902701257823887886),(2307,23380884744733),(2308,21314999447078),(2309,1750181518664540686),(2313,66974910),(2316,4155541796699674),(2320,16317309628629),(2321,8316453933619245),(2322,27418188301),(2323,5912387943879447048),(2325,7982882241049),(2326,19526673773585),(2330,30256742033),(2333,65394889),(2334,6626366317419021),(2336,34291146399),(2340,5849081983496),(2346,19527755381273),(2347,10492233734966797),(2348,49623189),(2349,32945559717),(2350,3238958593222664),(2351,15971962400392),(2354,850138279326084241416),(2355,2273154701721233337481),(2357,34290884255),(2360,8670227180917398),(2361,59091657),(2362,17075643205832),(2363,10915272581729305),(2364,12803062398519),(2367,16247378778764),(2368,24202295917081),(2369,59087561),(2370,13078217176217),(2372,4494186187607598738),(2375,115413),(2376,6147068119103343638),(2377,23932512403),(2378,10281058111080964),(2379,14536653850295825),(2380,3970782161138690180),(2384,6836922120737924),(2386,59095239),(2387,65389276),(2389,14595962014345),(2392,27836125838),(2395,13081841052814),(2396,23376050819604),(2398,61710022),(2400,20438914697),(2401,11839786261130),(2402,1570446770115902140852236),(2404,31729193605),(2405,34290105531),(2406,34290103967),(2408,8847524772546700),(2409,15147331783189),(2410,16999254146714),(2411,19670831480345),(2412,5987717959399545356),(2413,59085472),(2415,14538715573272081),(2416,38401764895),(2419,27835063953),(2421,24202298038801),(2422,28507736741),(2423,66974969),(2425,3500961729889246852),(2427,3970640873626081412),(2428,14041767813261),(2429,22967089928777),(2431,16247378228876),(2432,14595962014349),(2433,16995225774216),(2434,17213353486002),(2436,30253357728),(2437,54367433),(2438,11839114910340),(2440,9857681307480598),(2442,7425597418674359364),(2445,1163827537165161588665478),(2447,19670830431773),(2448,59087513),(2454,8988950803874978),(2455,17463487788572),(2456,6909067620555337),(2457,56991434),(2458,30646815373),(2461,4187377981426866377),(2462,159513),(2463,16103756617357),(2465,3500820990655270020),(2466,11841933744778),(2468,4474263800920601),(2470,4474264337791513),(2475,2165429058339360262),(2476,3898583210733932676),(2477,8213862748890262),(2478,3419216088935441),(2480,12674015933009960),(2482,31317904013),(2483,12805221734029),(2484,4402422316165802544),(2485,6626779440683053),(2486,12252776573075),(2487,8316453933570597),(2488,150285),(2490,1182753896725525078029450),(2493,15973170384008),(2494,59087520),(2497,21213753879),(2498,33347719880),(2501,11759150178277902),(2504,185097),(2507,25543392915),(2509,17280321821380),(2512,8987851016209570),(2514,3500961728144154244),(2516,3970782161124006538),(2517,12118026966666),(2519,7473132537416208),(2521,15212555105962),(2522,17075377134260),(2523,2649236575264828042257),(2524,15147331832453),(2527,27417975433),(2528,3898301529181986445),(2529,3735817413582200452),(2530,17554119163042),(2531,8600954977972748),(2535,32944515224),(2536,8316454739974189),(2539,4258096021049998381),(2540,6626778619859495),(2541,28494080647),(2542,8316441823827469),(2543,4258096022131628091),(2544,8326479100428),(2545,13764335571590),(2547,31856875173),(2548,31326309001),(2549,3608941878620525188),(2552,13237654550507049),(2553,17144229513944),(2554,31328406153),(2556,60661450),(2557,32930621074),(2558,11758256689549838),(2559,34146927188),(2561,10280714513697293),(2564,10280714513697289),(2566,17140310936708),(2567,15897598187146),(2568,2001325298223685647),(2569,10351839440555529),(2571,29979401279),(2572,3356245989398175262),(2573,13766347526788),(2574,20218434833935),(2579,13763236868617),(2582,17484828921884),(2583,27836112529),(2585,58540688),(2586,17075377134292),(2587,28388538203665),(2588,32930613892),(2589,31318429318),(2590,31318429321),(2591,45698697),(2593,30915776137),(2594,7859057903355945),(2595,6597182546201040399),(2597,3717098077903404559),(2598,16311526185131),(2599,45698703),(2600,6021283025603812881),(2602,32929827469),(2603,10464725373572),(2604,6019629290723229201),(2605,31856872068),(2606,10280715588487693),(2607,63530645),(2608,12942929381004),(2609,16311525660298),(2610,27295046827),(2611,15284770004135),(2612,16312200418959),(2614,59853461),(2616,72387552951062352637191292193796),(2617,6132957785691273),(2618,4583550494881906207),(2620,2347246724524376931482),(2621,15406064755247),(2623,8952236575325727),(2626,7473132548426298),(2627,16317308572358),(2628,30254860821),(2629,4902630614198654984),(2630,15489718126728),(2631,66942639),(2634,6909075010134093),(2638,16315023724741),(2643,23370956319),(2647,9998689912501265),(2649,14595961948700),(2651,39861783),(2653,66972893),(2655,6697904770718859),(2658,8316454337323660),(2660,25550747299),(2666,16315023723140),(2667,276136581482163432424215556),(2669,16248977302157),(2670,34279889609),(2671,3251227848067236790289),(2672,15765803994308),(2673,2032878055234493826202),(2674,54368910),(2675,2032878054890896442522),(2678,7254657327983633),(2679,27836898961),(2680,4902735617156455436),(2682,2032841427270474750604),(2683,8530729728574626),(2684,19662099984910),(2685,33473005704),(2687,28324242140168),(2688,55404723),(2690,16868814727348),(2691,9293627406424585),(2695,34143781448),(2697,16866929109171),(2698,66974395),(2700,17211606276778),(2702,3391923839000918540),(2704,24206200453),(2705,66972859),(2707,10915891057019926),(2713,31320001156),(2714,31320001161),(2715,66942623),(2716,16105367754383),(2720,7442766773364734481),(2722,24202295128593)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33156,get4 s33156 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33156 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c8e1e361980270e9a29115d8021169a4504fcab604f41771419056381413f04f83a20fc84560e084625728222168802221888ca05d99a5115c3f204faa6e088954a0888022232996e66988720fd85022ed9bb110ec76e949413f2ad813d0b4c2226a2413f0e8813e1b284620888022232870e65b980213b86d67e39f3a87e82d21878e1d10dc0221f5413f10d83a2088996e10e822200888ca669954a22083f61b788f243890e643a90ba2198d7245f905a9169802000822269188823ab837a1b783f650c942a1d584ee90487ba1c7845a04f8c2a0119d760618f7640e84563b68e62130445730a8eae115445b2e6834a12d8af668a8e569f844579f88ad63b88ce64aa443b0888022232990e669954a220871a1b788f243890ba1ee84ee6004437a9b83f308880224ff437b13d83790e8c2220008f5257a437b0de87c90a5cc2a30b9a4102be55602b933d088c0023d283a27d2829608894f649f928200083a20fc8d960fa8c4e2e98aba30a8b6e2aca29288d953e53b95323aba21a0dda3421bc901640691161b386ca60f89563bf95223cd8d7a3b19cf90fcc3a20a59f4a53294990e8c3a22ae90fe10e8aba0a582220e883f21c283ea31380022db8ab256b95f64af92c221ea292577a96e56a8e2638a84363ab872a8d08d5a40691161c5917e2558ee25748e5635e9ce27de918910ecaba08883a22bf92122ae83a2200a2920888afe0fa9596577820a46e95890fcd45e8ea94f50e8c2222ae8a6610e83f20e8846a234822e115443b08882962ae9d8e51743a30e883f20888aba6478a650e8c2220a58aba51794f6536a4aa21d886643988f21b594bd088c2960e88d96a4783a27d280020a582220fa94da53b8eae90c94bd088c2220a58439088c7aa0e8829608898c637142235559786512991608884590e8c0022ae83a20fa90fe57da91e56a95963aba4325624803635985657d43a30a58aba947800210e83f20e88ed6200840a5bf957a5c788820dca3163f890ba1f284ee5b848038a48036517927e52694ee0dc9e86233a59a24393262cc8b5288da9c29d743f30a58aba555978611a9e1e9be83f110ee91e5559d6e5e143a30a58aba0e8840a40b9579102c46a10443a3517a45653b422310282210a5caba0008b6e0e890fe0a5843aa47882e1bb842e8a488fa2e9a23620090125f948fb10b826a000847256aa96e577a5b63aba21a9db95d120bd0d68a483ea5c3999a8d0995910ec3a22ae90fe57d8ba688d9a4e404997d0a5c3a22ae90fe0a5843a1b795968a48ba662da23648298b110ee94e0fa826a008a2924eb843a4078fc61f88ba688d882e5fba40a5f9482fa5383ea09a93ae10e901e3f1901a430800220ba40a62c923e654482f62d923e65642970e88aba43f83ea10b826a94798d657d86de79f81fe2e9901e88d8fc6693819a9029cda0a59a6a2a780f268e896a613a24d0e8caba30a83a220b88faa47972e5c78a660fd88722e9a2365d7819a4179e8923ec5c2a478dbe23e86ee5ea91b656248fb170826a053a4822cc8be688da37223e95aaa13a49123ec3f630a91b621c9e8a06695d920bcc2a275971e5bfa2925d882061b78dda2e9a236368975e3ef819a2a288fa276913220b8952285a5b624383d62704ddb09a800255e84722efa5b65d649d703d94ca37689d661e992a39a95a9275e29230a9d9256595ae57788760fd820623c91e67a290e21b281820668b0e2754ddb6318dcb00887e136fe51e56b88d23d0a4822cc992a2f9a2360dca372a429e85275d5da94187c657489d67e74da38a4a2365d8975e081a40928ece7628e43a35e183a253295f50e8caba65f80020c58b6e0dc83a23c09e863f9890e2198416060819a61c9a4d348c30603c933d2aee51e008832e2ae9f4a5514abb94780220cb8ba6348a51e0088da20cb47ab94787aa2ae8002008832e7d295463d2a51e00887aa2ae832e2e98d2388d9a7e7099a411eac7aa3484d637818c75348c0229478d623488dda1d58e9a372846636f885e7f14ddb1d59f4a6cf4dcb3488d62371df4a5264dbf6318d977d29555358c0023d28d6234880021d5a51e0088e9a365885e36f83263999efa0f19fc536fe51e368d4ca5da4d970008d969f0819a69398c65d74d97947976a94798c669f4d639908d2300887561f643570d5820a23fc8fe4074c9f96c9a05325c6d210f4c8345a8849305ca8a3f44c1334e92252f5d2c67264bd30939ae5241c07237247fb2a2aa811dfc9061fe41c71df81c52d9cf165614b433c693792c5c2aa4994b13180a4b52c2cc2a4e1435f038835d2c0ccea4df4abb3268001181cb9a1814ab73d48001008ced2008458fa9b858e3018f3d122c53a1224a5b3b0984127bd2c675f43532e28351253c67aa23493b03c9d99059c1669d4479f12d879e2bb493300686b923fd14a154482f5d8975a5d788fe5bf48035c7929a65447f700ca7891eacf4a000472b0dd9d3e886465b3b18f3515dc8d29e244eb18d8622377859d) (ReplayFast.packedGroup 6 0x82ea11619ba1d94cce0c681b852a74753276b589863b353233a993222a98a9269653234c899ba2a599c1461dcd64619d1d4c8da323d49a294bce06214aa0b94b0d4b631697194afe06e16da1214ade1ce82d868279152af7449c2209d9c3542fd0be82e52ab8e59e2146ed1ba747529b878a11a16e9de14a4d27e871899674352833d49a3d49fc98a2639d1543dd0f649d827649ede4e14b9e2149ddd9614b9de149ce1d2818854674452677c59f4214b9fb9492dca674685b673552370b2815148bd0d2875522b879a11a19e9e4d489e10e81685b686d40ff03f97c5487c51a1458ca200984dd457d0d619fc67e4fc818943cd0f2875915e77952078729dda16ea111480cb3278448e3821a0c276988e282d51832ec87d128ad18228a513f44f852e87986827934803a8a880297751eb7949d4e1729e21479e05a86d85ca77551db145851a00ea81d42cd0b244f85ca87a868279445933cdaa4616451d788f85929094f0ba8a8f09443d10e83051cb1a693a61485183460852e14e9ca5471de2216d9e3546edcd68e59c3546ddcd6747867a70d518b62898ca3d398d5461c66e73051838199d1614aa0bd45fe1c6743853a82d418b0629f4119fd17e19fa0c6199a12145fe10e86e866e82c517b6fa8c5a3d08b32a33467f19f8676821517724482a5458e91e6d1a425457ca06872513f81b8682788510f76985ca80450b377a8682753463318c90b143ee1d681885ca77750f7769827678950f3a4a8a0a2809dd943be37e352a8867949d1a02f8a5609f93a9435d0d6831a08619e9e25435d0d6443866e79550d7848868278d50d384585b681850bf8768682792509b58a909a59250ab30da231429d5125538f4a555509b13b965d424ea1e68a508b0ba8f6941fc27e78e43dba16961d0edc3da0ed8b5d3ddc03a00a81453b8cf763b8505f1b59629416df4a1f840f741680f6522505b590961e1b69471415e6fa1e5a23540bd68a5b38f525b250135b396d23d29689401d00614985368195007804854282f40cb54480ca5524fd34ae94353f2e5421174fbf00e85953a9cea65444fa777885367694ae78b08ae5191c64678d863e7894647191979d3e0dac66ba4f770a482867774e073819d120a09c353dcc0966524d3f34f99dd3b3cece5f2417734e8175292cea22cba23506fc0a202c8a4906dc1b600181bd355cb2e2cc8d56996481711988153dbd68a3d7d6ca3d396d13c5def67578a0e7bb4f03832a0b62b49eb13b9e51e9764ee3708828e13345af18b85ad0e1c1420528bb20e14ed7152853282f4ecf3a798093ace2de77d4ea75538f525524ab73528ef62ad4e9f3d498013a1d90219286467954e8396da55539fce7e729854a8194e7f150853e7454e6b798853e1499cc1399c3d67ef46a71a9a1f9381c29209e9e49376cd3a6f8a825372c49e89c9b45371c27a1bd4dbf02f827e08441bb06ea6e2a01448b265848906ec07a06e4db7176a67d368c2ba03386963cc8d5e96481412c5cd4a1a3a88528dcc8692b4a2728d8a268ee88365c0865e2c586c5365c3ca9f14d630f58481320e7229b04c1376090563044c2ba83a72235a4bb734786026f34aff346a2252aed46655681065884ab73ba9201299d94262684ee5f049d72dc9b11272e8fe68388ba6504917234988923ec08ea2b48cf233a65e59b888a59548cf599968e228965920bcbea2f988d220b48872218876224966d221d63e21f964d20be5aa3ce48170e08d61200cdb6a9c47c3a17823629e87bb2f8a54907fc7baa2581fe08295051eed4965cf82065bd459f36ca8ca8ec859d1ead48e1cac19e5ac471f21f94911bcc00230b99dd141d4fa5ce450300094960669739054c1527ef42ef7ef82ee7c544f7023a7d510ad20a67942f70bd842913cdd961d79dc5116c00211644d316880020799dee116c1960699501115e06e77a85b2848443722f9a250fcc7621f041672af81650e8d20a67b42d30b494aa04394fd0b4c10604097b1088e27232040233ab8372008418b7f0866e7da40030008396372402322087c1000cab60008f4a008413f739a156263a151008c0220fc8436088813e552845a0b4996e0008eae221872a088a91e669871e0dda21a40690c21f2917e1c5942e50d86ce31398021b885361b2818a69c8ab22db91163b88e5673883a268a8d7a73e43a325489569739a59062c3760008eae221a21a40690c21f2822260084f245f9016219943250a83ea1d583a22b3845630b88160628421116c22213443f30fc802204fa91e0888002116996d134c13e48d996d04dc136273402304f8222008996e48da8f62324437088813e65b822209a843648d445b669a352643413f08897760008f4a04f4437134954904fcab604f83a20b48436503822255244370e8813e11682d210daa6e13d86ea065822265b9a72669887230a891513dc22232b803650b833d130c406272445b2ad813e0e886ca0fc940e32b80362348222000954a50b9a5a1c1a78a6228dea)) (q (ReplayFast.packedGroup 6 0x2a797d935bca563d38f522a98c8e47d91ce8c88d6ea0ea0bd43dd0d65f094aa43ca0ba818a11687480c633aa6ae3d1a1da369817543ccaa22a597b6a7297b943bc70a0218e1628a8ade4898a5643c90ee43d92660f5847e052891689195423d39539489e0c6879852e81b50f30218e162b78a2a1c290ee43d95068a0891a49950ef0218e1628a870a1c1808e49993820f580da2ca847e0528a3224589be2ea94b542cea6641fc0266b74fbf858a0ee78ea15629593a93a1ce867314e7f39fa03a73985468564e071978dd3381907e73940870218e25368cda24ab408738680863748f831a3a1f9375cca23298fbe1474dd3374808618c8dd68478e1a779a37e794a1ea87582763e085a21c190ed3e0c6ca8af9ada43c8a421c2845a51e4dd7375808637486321c3870a6b68e19375ce1a0218d4a8df986e375870642ca8863e050b3021a37e61b8dd21268da23ed4f83021a37e61b8dd637491b61c192ae3844dd7374863234480868df849a1b29ada8af9bd21a6a78a42c90f22908da254b95363d39501374cdd23e08dd23868086126a37e61b9e52375a1d6746827e3ed4d9b3669d11471c00251950d30b495c5366dc367359d1646e9d1e366894d374ce1a37486ca021870687e4fb73a991ae0324dd34b880863758dd24924dd78df986e352849a4daa8863638d861a69205374d2e2021a37e47190d209f92be2958dd280a815e19e8dbe3ed91963238f263ca92261a69189374c5a28df8dd20008dd6079a9ca51f4dd3168a37e3748dd70b2a6dd374c1e6a729505321cdd23218dd549dc16a179a68948dc8321d052079e294b541fd07e855515f845a7ba777510f86b828a77550bf265a1d542cdc2216e9cd5428c27e3844fd34fc9fbd3e0c2ca7ef4e13534800251a4da33689dde09b9e49368c28a09f9d4d349c9ba034a6b5191c6464284c930b09fbd2aaceea3bd80d29338385291d51204299c9021c08638942ef2fa9dd10a7ce6a6aaa039076d27676940ff2f9a5a1021c0fe021829e07685d28af8a461c28a422aa82ee3b34aab174870a3c242ef40b82ee000a0c2769a0b628399dd291c6ca1c486921a5988a261847a3a98e1240b41db0768a0b58a89ef00097c9076c29e021849e03f81da1c2870e4b186ca44382ee46b8f810bbc8ca13b902e0009945076c0860a782ee27b902e0008ea603f8a424b1849e3868d0e9e2869223281da36889b642fa9ca4c841db32492f229984ee0768aa6a6e993127bd2c612791ae39b42ef0a7808603f82ee3a9902e00099de0668a0a43c9da69f492750bbc49e27b429f02180fe0bb85d28af829d0bbdad602180fe0bb870a1c3829e05e918a3498a4630e8aa93e0ca2a3c5c2ce4994aab1c386ca4438e1a42ca7ea0af93610bbc0fe0219ad63db80025448d2639182ee1c1918a29094b63f4849e3868d8236390923c58da29faa5920528aaa3e08c3a1f383860ffa9e93c5d2f22a99a09391cbea97f4d2734f8e1a43ca7d2282d2f28f98d2614aa06a2829d95349dd1a2829c210bbc6ca1c486921a582ee120847a20dc382117408703f808618c870e8af84960a789ee20d429f29090f234f41db13ba9da2994087349829e02180fe18c867e1c184964db81d9349c29e02187062384c937699cc20a2a0b9238c67e462483729090f240b857700099dd0a7c0fe021870618c8496435936e46281db23291ae125821a1dc84ca1e48d568c9408703f86ca1c481da0219ad62349325021c71203f863212586ca076877e02186a20a78096a2ba5e60f5a72d0a7c63212586ca076877e8af863a23892060a78576134cd12386429f52d8f6e00095120659de67088c92042929a3639091021c6ca076871218ca2be48189160a79bce79c8d261d5915e52d8f6e34f8ed21f384d26c88f160528982021429f1c486ca07689163db800254481967089d4e09f9ddd076c47a91140ff0a785da12781da0ac82ca0b1986e1c28e1a36d92e203f91ae4d89ad503fc17a9b3816a3b394b603f9aa64759bea029883628b81e903fe70a03f920216440ff4d880fd076c29e05a85da9a281da0238e4648bca2a458c7121a49325391c29e176816a07981da02380a6961a68a1c48692458932652d8f6e4cc92f2363934a0008eee42482a6544a1be2a98f2a683429f0a785fe1b292360a785fe0288e46a2a81e6135915f1b287124578916054c47a054515f8af94b610c87ce6c882a61209e3d39bca2a2b6cd62499429f2b68e6e0a792c63868d76360915e08691ae1f384820628cd33348cca6bb515f3868d8e4628f6e6b5909243580024c6951204291852b6c2ca1c38ad939bc29e1fdd15e232429f1c1870a76b8e1a0a792c636391ae1b2922e5bb8f6e6b5909200095120428aa62a4924a4ef99ea0238e6e2f5429f1c186ca1c281e64b1922e52d829e4c88d864dfa61a1a887f54dfc91611e8e0d0a7c29e3a88b523d0537b1a689854dcdcd674685ba708536b0b1808ea0d52f34bc9d114d8df42720852a7c5533b) (ReplayFast.packedGroup 6 0x6d445eb36c85ea3479e7516cde3616c9e21089c22670849cb0008f5d238ccd22a68a8666e480381b92aa80a47f72cb8b529f946470009629188cebe66545a70be8741138c9ca5d143b78749d120b7c99287041c3052a8ae2ea81c1089dcd616c9ca504fc096138412f03689bd049c5aa777405304f808601485ea347812679987f5014c0860148dea049813e089986e1278db28dd8f3604b85f637b8f0e3018a760e18ece169829e191a9ee9f486227278a0668799de6918a8e4a0422708991fe20086ae261422736c849e8dda78aa91a8d1014c08604f812604b8db212787f6014816a05c82260b783863b342df0149bea31685a60a78d068dd82de3cd8f0e73da9ee35183b63dd47f70eaa91ea3142271b2808604f812604b87f6a47aa2a5c082251fdd86e1b2808604f812604b849e8ee82260e1d1ae38a42273b38ea61b9864678e8276855412f049808604f8176347812d05de31a61b8db2127a3769e2aa46486412f04b808604f849e36c8126177a31a61b8e161c283aaa268f0a16491d600e88323b38b322d4a37628a8d16a4387d636587a504bc08604f85de1c48e1604b9161049c12638a813e021817617a8d1e36c82261c29e75089c08604fa31a05d8bb636e822505dc12638a8086049813e8c681761c29ad64628a2a44f82ce7d0422736880c905dc08605d8dee0499ad604b871105dc12605d8e29076c02e1d04177021813e36c85de37d8d1a8c6812652da26605d870a34f9ad636d918a2b781da28192b505dc08604f85de049817686683aa04b9ad505dc13e02185de049922d04bc13e021a31a43b8d65049c13e04980864b194b617a8d0636c849e35d9cfe9f384de33590da00a8b42a31412752d8176021813e36c849e35d8e161759ad6a2286220e1812617d8dee9f48d3e7278a0619141270218e16a228db21278d064b19cfe35d85d63638df6289822604b81262ec87f601281722f582de25f83b51fdc49e8ed83aaa779575089e04e0ad84763dd83aa089a8c50e1cd8e4248d064b19cfe0e1808e1fd8dee34f8a9e2a695491fdd2c638586ca3db9b1e3ed464776f9da61499d95089c8c61b1417705d829e6b54177385808504fc17604f8096089808634784961918ebe4b191ae3559f65191c17604f8096238822619180ce38a8d8ea9a87ce051464719186be462413f04f88e238a413f2388226021817634784963638d764b19e0a6b59092a368eee3bd87f637b8d3e8bc813e2be82a645d8f0214c9d0d1fdcd1ea369ad636e86ca8af8bba04f8afa1f386e20a995c60f7810e1fd48e3089817602188e234784963af8e164b18d562c48ef9238c1760218bb618084a6385a2be27190926b5917e49f9cae264a1d11fdc5aa73543df7579dda2b49ded0eecee2357422752d87f605d88e235b82262328ada0ee82b635043bb1fd808605d94b608988ca2b68d1e36e8ece47f84969e288e235b83de3778dee4618ed675083b9089c08605d94b634787f647f84962388d6e0f78dde8dd8f360c884c673d8dee6fa8c5a089a74a39a8e2a35e81460df83e29ad4e6b35b822e38a83bb021849647f8d1e8dd8f363c38dbaa7b82e68bc83ba11d43df05d87f652d808635b8d1e137a2be02587e238a83bb47f8dba6fa8c5a34784960b983de0ee92c29ada7422704d6f125808634791fe3b38dba3a98e6a37b8dde8dd8f363018f0e40b8002677819a76f8fa6a7b9dde35b932139acdba34786ca13786e60258d5f7399dbe0a2a1551fdcd5e1c287f535bca6e50289769964d5f05d8d5e0218e161808d1e4b184961c491024814d5f021817636e8bb63688ea5334d9c22a099e9238c6461af88c919fe06677885b284641e3816a10e16c9dd5062e47a75e417705d81e2238978a19f979219182ae062467f5e49ad63b3867e4ce48e30788176021829e1698d064b18cd223886462b682aa1b59c41334c08605d85a64b18d0607888e22b68c8f1b586da5444adb823a0ee19ba161238d18a2328d7633491ad078c17607892c638a9ad63b3934646b467f9778f0e38a92c6363926226b41e305d86ba1af829e07892960aa8fdd188e156752a0b9169d006823a7b285641e305d81e2188829e1af808637ba77d0a7c29e39aa08d078c1761af86ba1b2a6d61698162033931a02381e23578e2a0958d8e23494b5169c29e169a01105dc67e000962a0218e1605d8a2a0ae8ad919fc0863858c8e19f933a2b7978d19fc17632380863858d6e1c38dea37b867e5f094aa2a897b519fc0864b18e16238926619f93f24d9a78935bc7120ae8a2a19f978d323c1761a893261c280863858e6d05dd0d605d8c8e5e44d6749e9e25323c0863858a2a3c58e6d05dd0d60218e161c281767899e567889e4a7938d3a33a852e35b800252f96263d38f522a58c8e60e8d6535bd7c243c94a905dc70a0218e1643590ee43d94be05da0c6879a06e0318cea3a7a6ad05dd0d635ba0ba818a11687480c63698cea9ab8f4a05d4d6f2958d6e5faa9ca8a097e2))) (q (q (ReplayFast.packedGroup 6 0x2b744a3080a52e3ee819ea7843f35b4948a1288a16109968a55b94ca5858e725ad8b225a8a51e5b0a28e22587ce594965e3ad83762a783d60f186ee58a90e2439810a42e8d7271883f26374e732258a8a39f90e21bbc8f21bb96292c8e28e2e88d8e0f59049222cb863fd899d128d48a0e58a161098ba216184a22178862085888a59f968e2ac8b723128e7259c8a9e041891259688ce3ad83722c8967a8a38e8611c854e2364e87749a55687c4e73085967e2dc92e64ba8396363965a5878d0a6ee8cbe3139641222c88a5b18b7259888ce58b86ee79b9b0d222d6c21f7cb72597962a1bb810274a44a35a296d20e58426373839610987d20e5885612886ca59796a21ba837222287dd373c4728a34dbb0e581022ae47133c19669128c8562e885866dca3723638be630c87861db8d0a9498b5a2d49e0e26f83320268e2e1288711285c5865ab441b0fa8419109d0120009a16404800236e90a67d2a51e17d85861bc99de57183163738e864faa572456842660d8a1666088561f64a172ac80020fd8f069a68e723a9974d109c31695c916644e800206984262f383ea285974e2a08ea72c799f1373de1e3a9442724483162c2a2621094dbb3748dba68543c30f08dcd401c19a3fe912e105a9127e24fbf69098e232697393edc3ea4dd4dbb3748dba161968a67794ca5d383ea3e9d3766514f77041a91536ecdd236e95c53d8e51e17d4dbb37485865a299de066a51e36e85f53d7c21617d4dbb36e81025f24c4f1c18e25098cc4e0dd8eae098a5c11f9cb820809845161e642161956e00095c5161c5861f9a2353d2c32e5af4f1788d8ba23744ed717d832e4f64e075b380026844587381a51e88d8ba23aaa6fa11a8ea68a48e069be846a88d8ba29478eaa3a98f022cc8ed61614f0b5ad800267c4f035d38ee30009615161c5862184ed721587fe96586ca21b92125a296b65978c965924eab0cb96c13a9d0120008cd13a7d5f63d295ed3a3c78a42b4bab6f58ba93a1d9ca68e8f4a68c4e7f96f8f2a94b4e078d28e0539dc37221c87dd39ac9560418a9240c4e07381a29239a8e06941a6fa88d84722cc814e68495c65448e6f67c99ca62882062ef994539ace068a48e06941a6fa88d84722cca59a0538877000966a5a8956e52296b659281062a488761b782063a34e072928dd26858dd2429a51e17d8ab294195c668499f26728eaa3e883726514dd300093d9103c6d21034dbb571968a0c59fe1368d742000960d366d4960009461365d736000960922bd4fe000947522ac8ae22a96f535bdb3a7ea87667c44d6771e9f9a1519f0d2eacbaa6854d5f2b69515355d74e22e99452b6cada5254bab3d88ba9351dd661d69dc9350c75a8674cd357190fe5d34c0f672879e6774bb70dc8b452eae4f25c44b470c5a0268d64b2b3aba4ed2c4c002225888a580471f225871d2b7cc264d34adb22b94f1289c3f666048031e1933d183c89657f4603000956d17dc32e59f43870e18a7917ad50e6718a9e67644cf59e94722a296750e1ca762cb8be231c42df52ba28252c40870e1a1ad014c05202182de0edc69ea274387876867684542df02180520389ade38a417700b809e6be40eb0e18d3d032d2920ed408702180caa1f8051021c08605d80ea03282de368860e1c4449b3288ba90b7ce1652f94da1c485a21778602366922a1518ad905dc05202180ea0328dd252f94da3a185ea87e8e7d032c05212681761a6868e61b80ca03591ca52d82de6ad85f62fc8bf621291050b7c17601480ca1c186ca0218bb61a380ea3588189032c05205d986e1a680ea12680860b7860e03294b6472a78a3798b29032c0860b7817636e80ca014869a4c992724de84ce28c89c64a49091133c0860b7817618380ea07942df01481761a3869a03280ea1c18da21b28ea64de94be200a2be27190924a4a1d20b784cd200cda219f9bc608981e211585462658f2a7889526295a28255045f70358bb21488ca28fd87ce8f88a250e1d176424417738a80cb03a80520218e160328e063a940cb014865e0218e163748052126986e46b80ca03ac08605d8dba0e182c617d970238580ea2328ada48a91b61518ecd03ac386014817617d880245eaa2a9778c0e14588d603a9b01200c38602181760b185f6385970236e918a6b58ade2b645f71c2838738a838687e80510e1ce2a61b8176014849a0218d4a341838673d9ade3cd802600e8ec67de8e7607a438752d986e014849a0e18e2a18e808605d805261b826a36e9ad61978b46352852202e849a3db800217d9a1a39d8ac62ad45f716885f63ef86fa421a2de46e853e200417701480862c4870e385870a1b28cd23518d562328ece3508dd605d4d576fa8c5a9778be63018daa003851aa1f8516a338ca278380262e5a5ee37d4d472c4870e1c28cd21b2808638580524629ad64768d4319f8ada151a87e46d4cd348780512eaccb637d4b130148e2a19782d92b7d22a15191b52b6e06e788867a80a4a270358bb2) (ReplayFast.packedGroup 6 0x10902d059c5a2a9b886103dcb920e3404f30e8935010c04208581e6097841201380f67d2a292059821a0e84167000821a5d2404f079825e10482167d28ba60e58042000825a60d83228a48586314841610a822a0d584fe30ca4e60f0816610f885e8a48002a4781fe110950653f94e65348b8225585520dd8eae01344430fa8002482a45a64e9892a1b8ff910fe4e60c8a292000973e1408d9a36590062c385523cd81fe5c48ec6a4787061d197261c69c1e09e9db910ae51e10a4417079825e10482167d2839601085862b3842a08a8326903916e4038c9a140841510ac0023ef441308598c6217425f1f481e7010800209793c6079425f0858042097842a0e5841203d442b000a51e0cb90fe571425f09794ca3c0425f01080023d7804200095c603d8f02085991e01080020969836215804200099820fd99460979511096c25a19c422b8a4800208a959a7d294dd096c5a2218825a01080f6085843e11098c610484290e8c0020e8950d110c04200092a207995c110fc25a01080020e5a51e10f8f4a4ee81e510fc216096804210690fe10ac042000931e0799749106df7e381425b168825a21843571068da1096c25a0d580f5106c002106435708580420008356104e2920008f0a571920a7d295110d5cf0263195c5097c3723fa425b0e58ed203d8042000a51e17d81a60008bb665141e7085a29200d878103dc0420008586677404303d804210a40f70798042085885e096825e5219342384946251b94728a4947e03d843d097c1e65978216010885e0c8a91e097835622ca2ea73490e27fda5de5a143579779645097c216010885e09683229779611096df7e5b341e7010885e5228216161a292a4796ae07996165a2963a3c28a8a94b90e223c86de59241e70858ed2010841211987d9013c8b21104043010a28e0139f4a07940432858216161a29200d804e11ba51e09781e62e88ebe3a3872e178804200c92ee4bf92fa4b4928605189122a0810e74b41e7097825a085a292285858619583560794657947a2921c28e2a3898d5a37096ce3aa96b65a8a9667588c262768a823ff435709688565ad964a5a2965e32586c9097e3722f9821697787e1079d66a5ad964a5a8968a0fe8355013c216563825a01382168a4968a5b396b652296a21f9965d013c2168a4825a10b8a16079804e10b825e59a96b652293ae5928a8a22988d6796404f8dc8be6085a29200d88623cd87063b28ec60139cf9079c2168a4825a2858586215a91e079842e09796b652286ca4eb8a8a0679d51096c656585a5b6085a29213f8a161618412218825a1c38576a5996b65a88a827f5425b96d825a1e19689096c2168a485c22058802033a19a0964787085841296da292258882e21d4657195846a585465727786560858e8e4ba92e61cb465708589de3a3878622284660858e8e935a292363803603d872e4a192524bb92d639d92dd0a8c2062a2a09a3f88fee42e8b0e3f18b2a9c586560a849df1e1821652296165b3966a119968a55b89622f9965e21ca48259286de23c90e242e909a2ca49630858a165a293124c2a2928dc896221d833e5b0496355b968a522a2928dc8f0a21d96a2245810607c906d222d2ce4b2872d1e1c216a9b8f011e0ce8e1cbc9ae1e2876e73844274598bce7cb43ef36e8aba042956108ac002639920a5c1421708a800268583ee08a821610a842515de2d6a4e8e2d10adf4a1f4442716182d215d441b10a95450b4c2d23c043f3459916e44e900e96243ef53287d2085c4261f382150b4c3ea0008fa6544421708a84260858002161a51e0b483f257180020fb8da266f993e0dba63e2e1901a5ef9d3698843ef0c583ee10683729a4a35e365441b000971210699311c4c0023c08d5648443ef00099369a497390b4e51e000858611ca5b60fb82d255c95a25158fb656d43ef0008da25519a423ed993d085c58608a8002109963208587120fb945656d819a56c95b65158a9e56f8912052957e0429c2a9809d2d0fbc21658c85860008ba20b49a42551993e66f97be2e183723ad8c4a0009b0e6ee8fe23f99896219854e91699e62f1a3790b4c5861bc878a0c58756000858605282d21e1876e1e09c527119c6a38d8cfe92e839a0fb83f63f9872e219a332105902a116a8b91c4c4260858ba21618d8e3428b5226f8962273422b5b4822a5a2440f043982699e83a50fccba271da51e8a385863638d0a2d489be9bd83320b38e2d08ac3f27d2956e2b7822a16196ae947a7062c48712312965e59a96165b08eb697083fa2dc90164069cd2409930260f9d3643090e249089de0e9aa4e23c8c123cb422b1f4956e1098ba20fc8ade9c18c6e2f8a51e2158b121fa85865ab96c21b28b7239ca9665a8840e178888a5ad87c29fc822a239851e426a0cd103cba2597a70631b8be28a38b122d48ec222296b61f0822a29f88e6592851e0af840d222c88a043962939cd65e3638d0a58a8b521b8a6f603c9d292b7c42658c83f11bbcb6a)) (q (ReplayFast.packedGroup 6 0x2c3919e2978b06975423f276819a8bd8a19068c5560008232544812a04c8c62108909220e919a4678b0e219834904cc002318842210a9f5267c8a96762824223198ea2eca7fe0c9a12a8db919e39588668fd9b661489f561b2412b000823254492ba318842a2ec8382462994604c812a0a981a208f9091068cc6210892ba101918e34f883a46c8fce1289ad504ac00215598ea4ae842a2ec838231883260689092363935204aa2b62b2890e9389cf273f8aa224a8d3d068cc624628bb22a9a36e395a3f66b5851a13b9f4e0f19eb904cc00210a8232318994646295124ae8bb20e08c5e67c81320a98abe068843e0c88d3e1ec86da6b541a3318800242481a2469883908cc002318842210a8bb20e0846208c9d6a6b5844265199f246284ee3809f590d2c42a7d4800267c8abe76281f223184061df8bb20e08c5e30899ca9fe85522f399dea578c3a4b698360d298327d5423f363892d04cca960818e0284a919a2c390662988bca105412b2ec8d8e412813204a805e08f89f695845571f38429140daa262144b71c390610c8cc3a2498aee0c88e7a28e44a31b68561068da1667299f206898a1117dd0a18d4443317a89e300a8cd10fcec225b443b25a81c110ac40e1f444230da8051107c98e66d44173ad88b67e444131c2a7a1103c032100cc6201443ff00c8ca61328dea4fb43fb2a284a10f0c71e2b6432324283210e9c00222143a33c7858104dcbae04d438f0aa88f90dec0321e9437700c88690dac032217435728c8afd0d2cb3e0ff434332986890cfc032a3c432318187790b4c77e0cf429b2b29575085c53a66340370938036979416f2a694fd00cc04200c821503fcf0696b83fa40590ce4f4403300c80fe059da1600096d103fc0fe3d18e0503fc7ce3d3803201094b657199460dc968a2df829a03f8d565d387120fa816e60a9a0273483063a28b964669fda70f99de2f882d21fca85e3c240ff0a681666608042269968a2f48f0a2d695c66518c225f2836a03f99c9059d5c665183725a28c222df829a1fa83f621897ca23a9a0205995129ae8c1e30341671c195c64f193ce08b816665188a20dc97ca0438342a7f429b62895c62df803201094b657199460dc97ca609840e43199ca17b8d8e03f83a62d480f2783416705999c9097c04252d425b0108f6d08ad61a0009751061c2be3894167363861603f404721f88a900cc032010822a011403305987ce0598032a8a886100cc0460008166096956e215966a585904273490e20fe836e21e93124c28ebe00c8f365b08f0e06188f210089ae5a886ce2a68e2e37b96ad096c1661f381660969f7e218425b0118002215966a011825a000956e522965e0598046000a4d659286de39d96a21e291d1096c046000956e0598ebe597858e3c280325b08c1a03f962a0da96a1059c1e6011c1661f38045063c49e9a19239061cd7e1e28621059c04268295c61f88ebe651968a0dc80326808cd223aa59a28940ff3638d0900ccebe3a28b961ac91d292c876e7f68afa240894600ca325011da123b481e60638f523b481661b2885603f80463c0994666098a2096a5c1011d9460a68ed25a281661b2885666083f630880fe628825e54483226809926677a9be1b295125a283f664999de37b889a3ab8c224f093c64f293ce2de919a46791a242e8866448841e10880460c3818206197ca13b837a1f28f6a2c691e2321834a6728a462a989a10d2e9ba2908f0a24a82062a5a78a797844a7fa43235a28c222de8322488a5d630343230d2968a21599820fd919e219a45a0c899dd097c29a3b4968a05986ca21599820fd93c64f38b7a118825e680858e6ea870e3c299de1fc8a8646791a26d88d72448818256099ca4fa89567c2429b3b4968a05986ca21599820fd8c22571829a54499460dca6ba23a99ca3aa879e677a45a895aa890a6c58e3c299463b495c65a281661b2885666083f630880fe6288b7a226837223a8eaa0d583065f284ee2ca90c646a82990d5d81a4e3429b94087f22a399de12d99c9097cb9a0d2843a15740ff01080fe085c22a68240ff3d48b7a3b480fe05986ca3c088565a29982651a5c20dd889e734876a46687063898dee6778aa21fc951208599f103fc04203f80025b28f5203fc0fe063c04268240ff3b4816660d9b7a2348c422de968a6608c220fd825e0e08cae0a68f0a5448a96319919a46791a22198d721078422916830606099de0c89a02651818e2b5890e9208dee03f418f5a2830e2ac8e5a398968a06381860608b0e0fd93c24f193ca4f39836234863a3ab83562f28efe2578f3a34b895a3b18de229781f2391845d0d5d0ca43789e2155906a15a880a20187aea6b91150c8cb9a1e28af5097ced205998366de99825a283f64f193ce57199460dc88ea0cf85f5085e91e085422b00096c9059c166079c00207941670598229096d01a430923e5f2422b5a2974e0fa85a2218a91e62899463aba4325f242173cf8c06a1741ff2a98aa266d41e7) (ReplayFast.packedGroup 6 0xa908bb201282fa0068bda315825604da5321858ef918ecbaa237a1f67bf876681d44c347e9ad511fc0426b541ab03d816e18284c206a847e485836a1fa80f605b863a17c808a18780320109af21be83ca24e835a7dd9d867f58ace477807a340906a8aea2c22c0891e7f9898233346fb05b808a187860a00293567c89fd63c4853e34081e61bf447f0109af27e541ab05b808a182894606a881281041ab022816e0da87ea13080f618e85f218780421ff9d9e80b9ea205691de01d90728b7a2ce4219f2211f81aa00086f91ffc16e25187ea1ec87e618e85f218785ee0108d4620b875a84091de41aa2ba24c87fd20bc7ea1ec87e605b863a17c860a17b80427b291de41aa2ba20b89333bb896e52d4813850875a7b7447f09a828611f83d600247ff18289462c08d4220b47833cd94b51c9c5ee0108ece1c99ad5130c5ee01084c225794b61afc77e35d876a3948f1a0da44c31ec87e617b868a1ff8369090c6be860423b84b8aea84d422f2e58bb20d6412335286b903dc61e182871203d822e6e440f71c4838203d8242a4e808a18785ee01087820da8c3e0489b267d4823a0f18932130881202d49331018c5e2b2a52636b88269ba481301087120da8d626c9478323183691afc75e85042430da8abe03d8c5e17c860a17b88c6101871276283827d48b9a090893232e8f1a25fa3ae21440f72048b922af836a10188c631785f2182803217b871276283821e086be2f9885224c873e03d493324c876903dc5ee130a7f603d48130da804230f86be1c4c0321f446bf89187b21f984062318c5e17c860a00c85ee76283822eb823a27e87121ae801a2ffaa02214416f07986be0108812268950a2a8816d204c0421af84fa1f9860a675950226481fd1afc04220486be07984fa67546bf07985f2187860a01089a223882360b686be1978e29268c60a1f9899317b804238a8d8e1c894b6196cf0e1964813182836a2648a863c28236973800e204499313e804217b836a1f987b234f896f1a287fd258e0227a48762803425b72e9ca1079c1e60008259079c1e600c8219204c6be20486c5251c03225198e9257c60a38a495b276928a3708501251c00200c965124ec4767c8493716684061e1466785ba096199a0f1157cbb2157492f3448e2124ae14e77585aa8434927339899208545a31688f791b2c5a2330451714586c9131c5a2131422308886c9072c1ca1b2445f11786c912dc4b61b2434b0d286c9126c5a212643ff0ff86c913dc5a213d43e70f986c9242cc4e1b249031688dd523ec5a25e64593168859123ac5a299a478b16887890e8c3a21b241cf07386c91dfc77e1b248d37f286c90eac5a20ea47c71f186c9189c6261b248bf73386c922ac5a279c48a71689ac1228c5a25f5489f1689a191d3c5a21d3489b16892f5222c5a233d488716892b121fc5a2a3148771689b211dac76a1b2486b168a2d9219c5a26f348634e586c905ec5a205e485f1689bd1215c5a29b2483b1689acd20bdf021b2480b1688bb9201c5a29d54803168a2bd1fcc5a2470461b18686c917ec5fa1b2461f18786c9179c5e61b245ff17f86c9075c1d61b245d317486c9177c5de1b245db17686c915ec57a1b244db16884d9137c5a213744d716884d51f9cdde1b247071c186c91c0c7021b247cb1688df507ac5a207a459b1688599165c5a216547b337a86c90ddc5a20dd41d307486c908fc23e1b247af5f7a6d20f785aa7b18ad284447a78cd8eb1171e6d20f785c67bda1ca2b4a1ed145d2c614542234b1822108fd2c608f479f4b1a7850d2d2c60d2418f4b1818d1e2d2c637247874b18fc9157d2c615743134b183111e0d2c629c477f4b18cbd1ded2c673f44c34b184c11dbd2c69e2476b4b19f791d1d2c6296421f4b1821d1cbd2c68c947274b191ad1c8d2c6a7b471f4b1a9cd1c6d2c6a7147134b1a2fd1c3d2c646346db4b1a3551acd2c6436468b4b1a37519cd2c673d46574b1a27118dd2c689d462f4b18cd5017d2c601746239998c7d104c632a6286ca1048595011c0466299751185cd16a89460717fa2bd17bd3c60009309163c49e125a8c23f745872f9a735160e03681287627a5457f15f96f26238896620457f15f888e661457fa0c9731158ce5e8c3455767580025aa4517127916913ad6d600095f9132c93a74ca38672b44c79e8872269744a32d589bd0c6cb9a8caa772a1c97950c2c31a0c28f69088e2728d5805e211873e088446311888b622e96f9118e8ea5de41db0769e69072c03200a84c607284e9103cd661039c6e1529f25110cb9e9ac443f32a874910ace4aa2f4423146851632e803e1d24417a1f9aad103cd66150853e722434ba64857d0c8c5c6855423f18d862e132872508cc03e2b041a322f921104cc03263d412b04a840e1f5412b31884227df80024f18c6252d800268592ba3188556108842a2ec83823178c220008232544812a7629f5207c99f22a581322af81a2363843e0c88d3e276a4161b3823e44b9132)))) (q (q (q (ReplayFast.packedGroup 6 0x201425f02c81b205c824a0ea8e19092d32a38a424306c824209281b205c81c202c89e6094424b0aba611090c1b202c81c205ca39a0ab822f8a4a28e37441b302c81b205e8a7506cc1c202ca29208a81b2374422b000822a183964d06cc22e25a81b2947a34a15d81c202ca29209080024179649090c002a5988e685a41b308b80b217785da7e0932a25a81c28a4a51e23981b108bca7e2f8a54e06e422b223889208a41c306ea54e2f8a51e8a384668d28ba22c7800202ca2925b4948a592956e5ab8892070a24229f96a2a598b520418a9e178814a74b41c38d296ae8a3846655b8b1e522a51e11281c25a8a9660418a9e3a141c3363896a07096e906ee29237441b70429c8506cc0023c096d25ab962aa5996a252288962a7810a3a140b302c816d06ad7b22a797b502cc2361a580b206a81b636c81b23418e2906dc0429e884c66ff80a642a41b329287ca38941ab02c869609386aa1ab82368a4804254681aa8a3a34a41384729478e2615da3ba1f38baa8538baa06c8baa28741b3775a1aa81681b686b41ab1a58e261a58c521ec8e2a603a4ea36489769fc8be22fe87e25168c7902cc69605c80b2389887e18a40b31a581b208d824a05c951a16281aa02c87ca1a58e2506ccd1e24b40b31278ea230d9f822798b3a25d8d1e28f878a02c831106ac49e028a5f21b68c361c3871a8bb871d05bca7a1ee8a7504dc12a587401f030801e76040f722c926d022ce2e005c016257407f27b81a9018d1823be401700580f6018807e20388d901fc5ee01f876a01880161ec84fa1f980f617c808a187860a2b1804252d918a1c989923bd871210581368b580ea05b86d615fa16905bd94668584ee22da0cd04dc04252d81223bd909234f918a390836a272873e05b8afa0f183ca06e8c8e04d83b2114416f010909234f918a52d85ee901a7d270c810a544855e04d853e14ca01e192a00504dc66673a8a9a118994101fc0620108751018c7b21f985ee0b9401b262807e339816d005c06203d85f202280160068c5e3168bf22fd88e6214a82e6dd401709081b2018825e17c808a18785ee2b1801647b9a9e6b4876a0a18d4a6e086126e9401b06c8032097822e04d85ee01094b6738876a00687d905bca06210413708b87b200c8e3e04d816d08bc1b209780f600c822ea33401b0ec83d200642e71a2aa460da4243182808a03d825e01881b26db9b6a00ca8ce0f487d106cc242018808a0b981b27c942e709783c60da825e17c8032010835a120847609a8b660b985ee010877e52d42e717c8b660908062097808a187860a00c804252d85ee0b9876a39e86390b9cd768119da280c823a6e9a07d090c0321f58d5a00c860a022825e08e87b203d85ee11f876e1b088d6206a5dd07fce521da41bb0f283c60b940630188d5a257416f0108781018c25e03d85f2182803205b81ba01881fe4938242155a8cd07fc9460f3875e6f79bda851a8ce14f83d207f9d010f3dc128619c1614fa8ce75183ce07fc092035a81a8f0406305b81ba25181fe018875e87f816e06e861e07f8946018875e77c860a86185f284d828e6e9a201018c1fe05b81ba17c861e182a1a6773a1468418cfe01e815a72a902a8b78062868413717b877e04d41ff05b81fe09745573bc8ae23a642433178c5a2fc8bf62398852a0b9c0107fc7b203d803201081fea828e962b8885a6b541ff03d8cba14641bb03da1f905bc16e06cc7e618285ee06c86be00c87d506cc0322648ccd05bc24209784fa17c861e1828946010816e8519dc283d875e01e815a861921685d8d02281863e12e925a06e903a26080028b3855607f81b118fc60a022803208e416f090825e13e808a187860a00c894605ba0aa76a875e83a921683481b608ed1fa0f287d105bc24209787b213e85f225185261d0828e06d823a18f86f642390868aea2de05b423b841875e08e41b70a3807a3408a0612e86fe40e80028b381b51d0c52617c861e76d863e1ed42431d080f617c860a25180420908812829a08a837875e19287fe83848131498725090c9460108242825a0f285f866e1ffceee2324743182a17a17ca0da14987421edc0f65e4474318fa1311b0df7e0da46bb1ae836915fc88223b425f097860a00c87b61f5425f0da85ee1ec87e615f825e1a2aa4515fc6c215f46fb11e81c51b0cbb20da85ee1dfa3f618e457f0da857e1aedf7e185463b1ec876a1958e51185c042160cf6e272812a682457f02289460108476071451316084e71399ece1d79ee1139c75a6a44047011857d0bfc3d6071cd6e6c69e8d06ac1e6587416f28da80504dce3a9da40f713e80f5048c03220882fe1d040f718281aa0488cba00c80f66af81c607340f706a81223928e4e03d81363cd816d0bec7667a0413704d81aa0488e4a39380423ce94b505bc80e237413706a8122393a5de3908cba03d816e022860a251863a20381cd048c1aa03d85f2182803217b876a13981221ae86c21448d52353aa021f487d68e0874a) (ReplayFast.packedGroup 6 0x1f4833e15d870a1c186121878052053a28e9479bfe0f184ce116aa3a76584aa5ef461f086833e15d870a1c1861e587965a5a396065a084aa22e816e1a8a059187c33e014814e2c89bfe1169b4a06a4613318847a7c584aa5f244030cf870613685761c284020008052003814e5639bfe5ac962e0679b49100c70a100860f000821a52380fe520440315d8401182c24a0144603053805117ccbaa9eb45e3000845a4349c21177c64606ac1aa52a45b315d8051169c70a6ff8705162c8c69d9413704d97c1002c14a434800915fcaa62a590926ef99f115dc3761c144cb1329516000948d159d55e151852e73045637bca0ba792a1de818882a876455b31f82ca6ff45570b2a5b50e7d4ae5b682025f443937bb9ef22819d5d015c3920008ebe1558ba20538056178a29201096a23c296ae6e396c10e4cebe0e4855a15580568a487ce3c09a025a299f211895c60c5839d156c556015814e7df951e5719982680968a1189f1e6774557535a371015c14e3af8c3219a805642d44d75158002514405f033805d132c4ca54480023d39481132c0fe544444749a8002495443f01d8f9a06b80020c392a64a791bd10ed5be0009569049e116049a1550dec37a7b9833d0ffcef61698b5d0ebc5b275343ab34780aa13743a33d0a4262cc85650dbc6caa1a402f13584da00b843d0cfc22a63a424f05c83a9092c14e6ff422b000965105dc0a205d420b01c892507ec2ae60841f71f983a105dc75605d4193093816d003c0fe09a8f2605381928dca5b6374a51e2f88d8e0038f0a2c896ea10ea241003cf263748d8e0c480022a281f60f59e0e271962a003a5da13241f700096c21f7956d064e51e00096a205383123c98dd200096c22e880fe2a7826a000814e244820a0648f0a8a3822a953847255b8be2153810659288923a1844a29f8b52178891a74b41932da891203f819239598de45981ca44941932768a5200080fe4c393064c28b6a2448c262e88a9e010a3f658a810a267906e1bb911a44781f2111820207e81f6060819e0648b0e44c8d723c0823e97d8a12637a5722058e3237e8dfe33ba8e255b420b000965224480fe2a78002274956e4c1930e082822a5ad824a3c0881607c906e0429629092c9da2da89123098a9e225a8b239f82020fe914e446912e45690262668a12637856229a422b2e880fe000814e8a3a54e2f88a6e2d485e258a810a0f59d2d082c9522558f0a501a54d072d16644e915a2c38912309a25209b855103fc0025228042053855694780fe1f0870a00096b641380025b096ae15d9b8e11840ff7d285562e896329478002053820a55b8f025b0964a0db822a59aa5ae03f91f2406932a5949d360ff81ca58a910a4d6a2c65a8422b58c820a06c8ba231b8f2601088e69d9420b3c9963208a9f4a053857e09280025ab956e5ad8462592820a0eb424b15f8f2658c822a7d28ba231b8bea2f9a51e000824a55b96b65b0964a03f820a3808a6a1b4966a406901e74d90822758686594855a0cf424b363824915fd6323c044d334784d1104e93a976a60224f8ca610445573c98dd10ebc8fea7c423f1da870608f42632f9884d053c14e09883ae544414f0538262155a34a15f968a65183969a48f6115fcc36098a46a5d3414f09885560538c368d2857e162a46a5d4458b5a3839643f8f6115fc2620eb814e545455f66e80025a544471118f090fbc26a43480020fb447f1cd87d90ebc47e8d283ae1f84557990814e8d284f73a795c5120d9c6000969d11fc26a41544635a8800267242633c5814f88da6fa2e9826211ca2362cc814e120847e118800230da3728a496a23c2964a2a482061b78f7e0dc965d120c4620008262522447f118a2362e98601118e2362e9a34a11895c211882628d2950e118a34a5a1846230da3728d2847e671a29267b8a9294799fe13e826288d8b329be804239a8242243814e161989e3ce82061129e4911fc462098a2362e98c368dca2928d2804267199ee0418a925a1819677784f6744446311f846288d82622cc8c368dca292090814e39b447f0989511118e2362e995c5098c2625a28c3688d8ba691aa51e098a34a33485f5098e34a3818c3691aa2362e98ee20008b622cca51e8dca2928d28eaa5a88f0a2ac8956a91966a098965d114c2ce05240db27189be036a3f9105d9e22a799cd0f4c25e0f4a28e11987d10f4c25e94781b201094ca0d68e9a6cb98ea0c79ef90f3ca6e29e844a6f943bf0f596e90c0cb2e31f425f02c816e05c825d0b9d9ca67793ea54497ca29193f508be28208c8bd5070d67659c947278b961d06ec00252241b302c81b205c81c208b81ba097c3be2f8824331b879631e422f09081b205c80b230d89e61f183aa93f41bb0b9932a097980e947a2d609080b206c849e7d2822e0ad81ba9538d8235d87462f88bea3898db218aa2961da8a6e2d583020d686b22d0430302d821e1cf83010c4c0025ab42e706c80b205e8a6e2cb82e60af8c7d0b9c0b206c8172)) (q (ReplayFast.packedGroup 6 0x78c25a72e9d061d99c5106ac5ee06a862d070c1e654441ab06a834227c829a0d841ab0d08359065d65a13b964100eca8a00e40df037a635063d7c20009625062c00a411412f0668c2e37ca5722448425036ca561a098ad00ecc2e0668c161fe830644b8c9d00bd91a04e400b00e800a34781c1002c02e00240371168195002c0361a4800a26187e100dc03600bc57600b805100dc70600e880215d870a036805200da9f61f84037200885e00d40db05280da1829371036c3ee43484d622b80020438ab9015c3c25278d5d00ec5b218785b2015803a1a4800a1c281a900ec03a000805616c814e15d870a1c1812e6f1816e00396ba5238a8a5ac403b01585b205385761c28706063845a00e86327538e16115a51e6f1816e295950667999d209f8a9e062855e2e782260cc80da0e483d60c595b900ec05616c870a1a4803a06ac9160e8802e11c403b06a86921c2870616c814e063845a15d850e00e41ab1c2870616c814e063845a15d9ddd063c05616c814e15d870a1c1947259d819e06380b21339ddd063c14e6f1816e133405716c814e1c28706015845a063819751c819e59d418f1c2870616c814e015845a04b800e1ea40571a5870615d86326f18e1619f84561a8869e16c870a0788f2a063800275e9d967699db233a852e122946658b822601583d61f8418f053870a00e812f563802e1f8403b54599e21058a8a60399f500bc00a06585761c2870605385c28a48ba66ff82423d584d22f98f369098b521a4869a1a886326f183ae3858d1aa43891a0e7400b00b85b200284664ed8219002c196134800900dc096052813a2e7812d002c1961c28036002814a89987e1002c19600d8d1a38585b205387061c2802e6ff8576271800a6f1867e00e87e2953858a15985e24a482261a688ce44388ad00ec14e1c2840200081a9002c19600d8d1a38589c616c870a05385761a38a2a10085de000800900dc19600d8d821f8403716c814e1c1870a00b9bfe15d86321a586920658cb23298036052a5822e7859a24da56e02684a100dc02e16c814e1c1870a6ff857618c86960658ca61a491e600d802a166a56e2d58b366c2868e1599bfe43e89ce177403700b86921a5a21e1a385b205387061c29bfe0658cb2329857624d803600e88ce06385e22cda4bd00dc4062318036a5f8785086c38211386a2942402f00b85b1054cd56685402f06584d200b819615d870a1c1824a08686960548e1636082561f8421b090a7662ea81e1054c1961c1870a0928e1a3468d160538cda15d86961a381521f88f560f183d675689c628a85de1584153346a51e8a3a2662468a2a086402f1c2802e1f88dce16c402f15d870600b8612014402f1a4819615d802e3858d1218c402f1a8869a1a4819615d870a1c1836e1f5802e18c8d1a1fd9bc68998a7a0eb80520e783d68a3402f237880a00b826295381510dbc36e0658d1e386436f1f3869a1a4819615d870a1c1863219f8d1a3799bc652d8f560f589c615985dd095c4823d541970958692127876e070868e1a5836e12a819615d870a1c185b25328f562e98c6e12084da12987728f144a72eaa0b2790a1b686e9dd61fba1ad120d0fa47a90a609f82760f59c21095c25616c43bf2cc8b52270a4e9095c70607085760db8632136877212584aa5328ba631b8be22f9826209588de17c439f28a92920e7436f169814e16c42574e2868a3cd41c31c184aa070861216c41c316c8e1637084aa06585761c287061b3814e94787ca0db8cca36c8daa3d583d62e9a51e532814e070880224f910a6f182260ef89ce009802a0958b520eb8f3609f90a5070c9c60709bc6089929212088ae0a2a78d070c9c605384a617381c2116a78e17a9ddd173c14e374876e21b88f2439907a91285cd184c14e2e9855912ac7e2065c5b206585761c28706053958e2e884aa00087ce8a3855a11c800e0c4948e064819e8f396b9183c002563861112ac196563814e1c2870612a97a252a97b606787ce55f837294797be2d1840112ac5760658ba205384aa129870a1c187ce1838e1631f87ca1268db21569bc619f8472151852e06484ce11682261939da5183c7ce15d8ba2129870a1c1860e6e5868e18ea476052463b05385666c28d8e1789689183c14e156870512ac19615d870a1c185b212a860d187c14e169460f1f38ba2053860e187a372363a06230c855a99d863a133461f434814a729460f053880223a8866137889a02aa9f64349c567439c221e485e205396a674844ab16c819615d870a1c18002003958e0539bfe52396b20679d9620088661f3a9f60fb9c21100c61e587421b563814ea7d861e5ef97b206aa6625ed419715d87060cf84da100821a06584aa01485761c287060539bfe183863a51c96760679d9518ec45a765460f1c1870a0539bfe318821a15d80021839d960038729065c5760148196187c002184c00e58b41971c1870a0539bfe15d94aa587819677744031c184da10087d218494ca16c4613) (ReplayFast.packedGroup 6 0x5aa6a8758a060679a42005932e1e3928e87b4073005826a01c853214a853a857a06a878932a4b885a22008052779a1d687ba1ca3188a0633e9cb101cc01601c819626081aa87281be42fa1e106fc0f6067a2d506ac016263a1d501cc01601c806e01aa1ca81a9ef634aa8d9065c016030826a0458f964648196878820a3f68216872a06a338a32a1e4a1ed067c01606a4197067819506ae51e014419f0058d8e014860e5ec4197005905a014417779482b67ef416b0b39fbd058c01614c854a054e0c21e6a1e1048c00254440f7005860103ace2606282ca8a3809f0058051022c01638340330058042014401700c8015017c08e058805d01fc2c606240171f480161f54043010818a010800a0cf958e58ca51e71d8f02059800e68098a25a28436571404301f833e0538ba2010808a2b3809e03a925e1b28db2a8287ca16fa7e603d80de10aa44a13c40f701f804203a925e053809e36c87ca02286ca2b3aa0a346958e0de874e20c816686f83de003a44a58c815103ac14e1f49f4a6ff409f0228ace01f814e010900a3379b061b2aa0a03a408b01f814e17b804202286ca126809e346862e36c900a6c1a4e60d5409f053808a1b2807e010809e40280ea947aa0903ac0ea0539b7e22980421d2837903ac14e228409f053808a1b2807e0cf8ba2563804236c87ca345a7e66df9a4202785be03a842a03d81a659f800e5b140f7765876675740eb0539a420cf80427b980de551819e13c40df71d8359027c04205d816a05381e9022c07e0229c761f4408b010824a497407f21a880a1f49f4a0628e1d018c49a19c8f35005c0620dd80163bb8e19018c1be018807e0dd80160da8bb217b808a2fca60a8fd8d821458b4e18b408b03a80de0c186ba018807e0228376005836a2ec80323ba80f65468d8236383e6027a3f617b865698281a903dc04206581e62998f0265180f662840eb06f80de1ae806201f808a0da83762ec85ee25180428fd872e3608d8e3db89ca195909298280ea070847a04282560cc83ca6a58ab503ac5ee18b81f614580424248656005932a6fe81820748d3e4cd88e20db83420a940df1ae806201f808a0dd801625180de07183d607881be04880ea352851a1c08e2506fc07e2ec85ee010872e6b5412325185324ca851103ac96203a87661d6a0ad03adec21d79ead037c94601086f9018cbb263b80ea01883ca2734063022807e00c80623b08ebe037894601086fa00c80623af861503ac0320188ebe0109ad6022807e3b080de1328946424810a03a82fe07840eb00c80623af808a01f8ec203784ca0109ad6424810a25183c60f28299037c376005836a0109ad64ca80de193851a0f9a9b610340df251803208e822501fc376005836a2ec80322039ffa01f806294480de03a932a38b40eb0108232086858211e40df00c807e0188ec22eca51200f852210a836a2039ffa048808a251804203789ca03aa50a651838209640eb11e8d62130904a0028389037c37600584b501fc36a2039ffa048808a0dd8d8e037932a002807e06f83d603a41bf1328946010a50a0be825a27290922a984e103acd8e0dd80de4ca800a01f836a2039ffa0228bb201085820da9ffa1328946010847a0be825a272857e138407f00c84220da880e7fe84ca01083c60f2807e2729092651918a04284ee71c40df363836a2039ffa2078826048808a0dd80162ec80326fe80de029826615b8a222bd81d228b9c8e132a8660f29b426ca82926a640df0dd836a207808a0059bfa3638bb28fd880e7fe8032a8085ee01080ea73784326b8833a0d1a3822f68eba2ad82620ec83ca6b5909206f982208780dd06fc0421ad918a70b810a0b884c903ac3760da881e02280166fe80ea27f81d2075836a2039ffa13280320dd881e02280166fe82f6363aa0204887ea25180426b58f6e42482a6042832606f931a20d847a6bd8aa906fdc467129c4e7199c5a12b864236740eb00c83760da881e02280166fe82f63638bb28fd880e7fe80ea073842103ac9460109ad63db82a603a83267b69eb61499e9d022c376005836a2ec894600c80428cfa32a17e81be2039ffa6b58f6e8fd831a13284b62908362022aa6a4448afa0a980ea0c99eda71785327ad43632ec803242c852200fa5110c6c36a06f880e7fe80420dd85fa8cf9ad600580328ca836106fcbb20dd801606f808a00ca32a8cf80424448afa2908c3d06fc03217b8bb21cb80422728f6e8fd837617e80160da89460c682a60c9808a344aa663638656424a60a18b81f606f8d3e14099f106fc9ea06f408b0dd85fa022438368588ba5d3436f251832624483f295c41970798195096c25a7c6436300c804238b8a42363aa6a34f9e2e424412b04a96890ccdf067cf875e7d742570959b15096de7a1d99fd1089c512096896214d8225096c4e6150852609642fb7fc82fa7c8429b71f9c6e1d79c95098c3c6882425b7afa0aa1d8a0e9095db5e1d79b31089e0827a98762814421b10aa605))) (q (q (ReplayFast.packedGroup 6 0xb801a0248036174a11d00dc016006802e0079e5200d9d1a779826e01c805319e800a384403701c807d00bc0160079e520068072857803600b9d1a02f827a1528176111a1e21798626344a8da84787727bd848e057a396864806a020402f005801a00d80a2857801e794849601c80523dca0c214da1e2036802e875822e0bc4053006803601c927600583e201c801a00d80a2034a15e6fc9bf68478052878853683080d63c8405300583ca7bd83e201c801a00d80a2034a0e687b801e7949bf26fd8d122158d262aaa3962d2971a41aa1ca2608ae500dc016006805274680960079e528579de609c807200d805604fa8da1d587727bda19204882ea124807609c8446055920e3e78fd63da832a02e839604e4057005801a0079e528579de609c8052746803601c8d12878a31283080d6013c17e7ef4037005932e779a15e01c886621d88021b888aa17195460138035014c0160079e528579de609c85ae198801a02f854a14c8066878a0c23448d4a1a9a8da014907e13740530059ef60079e527798156006849601c8e12546857a18b80521dc81d9014c01686d8072111a19212482ea46f8faa083842e01594ba738401f005801a0149d1a01e801e857816216b401f005801a0149d1a01e9de601c801e023a37e830818a174a11e369815a19b856a41d9196026897286d409b0058fd1023c0160149d1a006807a779806601ca1e214ea0c21a78a4e7dc835e038a11e328a1b6864883e9ef848e369815aa36867653385724d79ef603e8083422906901ec01601c807a857807f06285fd01ec01615285328789096830405f005801a01c8096a2b8496017837e03381422eb9bf26fd8d1223089aa26da6b60cd8b5e9e082ee161a6daa8c8e4a18b406f01f85fd014c01a01c8096030a8ad007c01634e8d3201b401b005801a81a8072875801e74680ce01e808e49180520629ef6878808233a8d3294a903e4648d6a260898a050809a872408f005801a0079d1a023925d030c016399408f0058e660e3407b005a06a01ea15e3378542149815101ec01681a8052878852e0eda0c1014c01601c80ce26e805218c808e4e08169014c016033807205c86963cca8e6014980e532814901be1e28dfa0c1007c01681a80c20078016875a1e233a9ac9007c016030801e857a1d6006a06a8dfa0c214a806e046a11d01bc01614a806e1e9807a40a8396a0484b233f87569e7a1ed046c01687580721769de60a2811347194a9030c0160078092857407b19ba8264148f9236980c204681122a48dd9007c6ce388801600686ce337801e1e6a0c1007c0161b3925e81a853e875829201b801e260898e8728d0e029819e252401b389801687580160249e5200685da847a39641d919619e8da601e9d1a295894e878800a382a87a34ea0c1024c072062407b005801a794807201e9bfe0059e5201ca1d6a72827e2959506000947d01ec016176a11e19e807200290a2875401b005a06a4978632005849e7949de687582762958196746807a878801a024a1c9031c22e52c4093005809a01c9bf26fd80d208b94b214b800a83093d626ca83501ec0160659d1a01c9e52779a1d609d8446295849e01e81561218b1683080c61a082123eb8faa8b08f6a3e681aa8728a42281952a24881ae08b830e0249ef506ac19e9fa41970059e528758a567798276065a1e207081aa26081bd070c0167949de6875827601ca1ca2909402281a28254a41ab005a1d606a852a3e0a0c106ac0167948a5601c82dd065ccea34c85462658c2905ac01631f8051038c77210840db21585e501cc01603d80720369d1a05aa1ca038a1d62638732857800aa1d89c606582b27798a0666d80025a4419700580720388732857800a87a851e32d816a036a876271a1e2746a1ca875898e09a9e5281e8a5600698aa779867a36da11d038c0e23894177005854a14fa1e2215a069038c0164ca80da746816a872a1d626380720389e5202e88f603d826a014819e7d28c629ed889e7bd9de628181566908aae72c91564548c8a0c2843d05ac0160369d1a01c80f609a816a05da1e2065800a4ca86060aca06a794a1d601b854633a80be26581163e5919235a8d2e227851d065ce2e05dc0f605a80a6343819505ac016036807203d816a8788d0e05d800aa1d8026065c19e442417700585ae1e682d905ac016356807205a9e52388932a200888618c416b00580da746a1d62659de6019826a07c80be0b6932a200a06a1518cea0458c8287a40db01c80da002a87d036c0721978e2101cc01683080727468c9200580f6830807274680da872a7d205aa1e2857853634d826a49788022fb817505ac01603da0c201c9d1a036a1ca00582ce014819e3a040db005a0c201c9d1a036816a38840db005a0c201c9d1a03d826a065a06a036a15e337925e14982aa79488fa194850a12e40db005a1d601c9d1a03d800a0b382c60ae9de60149e5287a8a060e180d9065c016830807274680f60658c927794197) (ReplayFast.packedGroup 6 0xc81ae09440870128be29fc8016603816e9478d063858d9202180420378af206b80325328251021c016385814e05b81b607e81e22f8802a1e3816100ac01629b8b529fc816e34180b236c86b236caa7200a8b421454057005816e053a77e06d82b62f88a6e25e980e38581420528096532825e058404b00581b605b8c6e01282b626e404b31b8b2e01281929738241012c01631b8b2e29b8c0a301a57a2e9a54e053980e947a93a05b8d060128196024808e5c081ca11f80560058d0631b8b2e95e81ca9538ba6947847e5c0814e603a93a05b8b1e1e783d21dd80b5015c24208780b61dd8af1012cc6e2cb8a6e3018b268a48c52167804a2c7802e005980e118814e947a93a385a29201b8116015864a04e404b314801631b8b262cb8a6e301859e6038462053a51ea4e8e168a4801e01b813a021829270c4017053804a5ba8462947a93a00540c72a780c504fc0b25c0404b05381be01287b2947a67604f8149012c1be0628e2900acdb2165824e00a804a2f5413704d8dd1072c14e1f2862906fc1b60ad816d06dcc7e31e8b2e501418f0aa82c20e1413f0f58f5504ed8a200398d5004c0160044137003958e059410b11b809d039cc6202740cb96d809d008e51e8a4968a0088462039974e3c2801e05382960329a42701810a28240cb007814e03299dd039e292053968a56380221189f4a0cb8ab2039974a5cf850655c8c462558b0a45683525c440e77d2814e0fa80e66779f4a04a8316571412b2448a822da923225681a64ca40e78a4814e6749fee56e40cb06687fa244912e89440af31f8b32a5d8c79008c0ca027a2920538022563846268499de3c28b8231189569479a024fa99463ab80e6571846620585c27d280ae7d88cc654440e72ac83729488b09032d68a008c0025978002032846202780e655ba2923c2814e5ab930a00888723ab8372044931652281067028fa20a88fe22f18bc259290ca3fc82d208a4113118895631196ae2a08b825b0a9662ac87a245c8eda98a40e78a48f0a05396ae11988167d284fe07c948a5b0906e03c81ca3e2402304a811203980ca00084625b2840a522965e00098c655b81be1c59c0a3f890ba008a91e592412b0398f520324113039800259a40e70399512660840a04440e7118998203998c6044c12a68240e709a9e1a106a29256981f257199462ef8f09032c00203296cd031c31604b406f0208066263813900fc156283807900cc0f604f8d763608d8e00c800a17b806e06a816236c85d61de862e0278c522e8804202ca54e5468be63bba60a0ff8b5625f983200f80e648d86c501bc13e00c800a06d809e363a51e0638c5204d80020cf806e0c79f4a73281de02fdade006406f04480be03185262ad806d063d69a037a20504dc00236381820cf97b25ed813694789665ef413730b800206381362a68b7613a8c660faa00906dc0ca06d83da032840106dd68a04f823a06d831108ecd8e5a841b704f968a363823a07781b6007423b032826a08f80ca272413f0028e29030c0ca0cf826a947823e0c7403300c809b0028e2500cc0321ec819e04f809e00c861a002809a71d81c6007409ba2d80aa027803213ea5daa7d861a00280ca0cf81c608e823e0c7809a089841e030423f03f816508ec07205580a201e831e2818311032d58e02740470118005005c01603242330058a2908bc01645741270058125089c0160e442230059249086c01647a421700583cd084c016104420f005823d082c0161eb41f7005892907ac01623441e700590f9078c01616341db00584c5075c01608841d3005845d073c0160d240870058085071c0160ee41c300585ad06fc0163d941bb0059df906bc01621841ab005925d065c016a64417f0059b8d05dc0166ac416b005a765058c016402415f0058635056c01677641570059d0d054c016844413b005a151048c01682d411b0059de9045c01686e41130059e9903ec01681b40e3005a05d036c01618c40d70059ca5034c01633740c70059afd030c0167bb40bf0059ed102ec0167ba40a30059c55026c0167bc40930058849023c016211408b0059d21020c016855407f0059ddd01ec0167084077005a06101cc016744406f0059eb101ac01676f40670059ce5017c0167884057005a10d014c016845404f0059cd5011c0160c89ddd00dc2ca022402f0e98045007c1ba544401b005829d004c9c61184007005a1ea3898092005a1d600680720019de6004801e0a2802e746401f007807204440130058006779a1d6007801a01c9e520558a5609d801274680be4eaa11e174a15e1988dc63ec8dbd004c49602580c5001c016875801e00685fe179a15e84780067948282a084007005801a17f85e60019d1a0178e21001c01600685fe85785e6847864a875801e0a4a3061bd8006004908e4218f8e1e981168308996425a1e100bc0ce013401f005801a00b803601b9de60079e5201482768754053005807200b818a0079e5200685d2014a11d00dc016)) (q (ReplayFast.packedGroup 6 0x18002003802100ac0063c08002571a51e6199a01003c00e007800600085ee004814e7d29e1e93999de5718f02680986648481a621b88be1db400f0018002003802e0018002008400f5328035001d68a013800603980ae5b24007003801e0428005003d68a00a816600f826a003847900fc006119809d00ad65e027803e59280061198f025a285ee005814ea478f0a5ab802a59a403f00180e65b2846e119958e0078f02381a2ea40690c248f8a09001c09e014803e05396ae0058f0a5638e065a2965e001964a220956e11a801e0a88102282400755b965e5a2804a59a8872015800603c809e014958e381a09a07b9d363c090ea11a88f21ba801d015c09e014958e38180163c2800a053965e3ab956e0dc85ee196a51e389811235e8769014c1365a2404f059800e027404b0128f025a2809ea9b8135012d68a10b8476a47813500fc47211d826a5a280fe059803756387e100ac87a1fa842e7d2801e08083fa362901e4528552118a3722f98f36909865a2358eca1da8909009dd36408a5a60e64013027932a416a28e0b38007012802a00980064b88011001c026004804a062800600a804a0b2800a0148db63298cb603a80ca3644007014803600a8026012800608885b6027804e1188b9e941855900dc02a009804a03580e203e8052001800a01d8906263809e01784621558016222402b015805205d80da001804a002803e0098a4200481e600d809e0058a0a947818a7d2802a1188d8e96d8d868dc8b9e0ef82be2f789c2164821a2d5813a24180ee1a08121014c0260148049015c026012805200980120278056012800a20e818a0098a4234484de02a826a00f889a0058a0a7d2802a1188d8e78783be3c0aa4613d80626939a4203f90fe59d40630898eaa37483165a2402b043802a10e817e3c24057012803e0098006015818a09a800633c822e280809e3189cb1015c15a16e8151014ce16004403f012803e385805100fc07a00185ca035802600f8156027889a0148d121378a4202a9a420288ad21688089014c012009c04a062809e947804a00980f60148056282846e20080da002806208ca2d636387e1018c7f22409109015c80203680f60b584fe05ca5b6084405302982ca96d84fe250403704685ca03e4027012800a03d8e1600d819ea4ea9aa009809e2e7a36a147404b0128e26014819e6c140530128012215804a0278012053889e02f8a09013c1522638051012ce2603d8e2a0158162347804a07886ca027a51e7d28ee6013846236392023a483aa018820a3b5404f049806e019898e01e85aa013406705685aa054405738a8d0636c80f61f2404b007804a01580820a28069015c2920a1807d012c06601c828e01e4037282801208c809e0538ee500be506677968a5d3920a0058f0900ad56600095b5006c1da0744017005801a00a802e00780364ca818e06a403700b801e005801a00a803602c814e23e817a06a8a6e0b3830100dc0d20b180d900bc02e603846100bc98209a802a0068016053802e07780da532825d00bc98209a814900ac02a02c849e00b825e00da54e31d804a118935225a8b9e412a2828a28722a9c98fa085404b00a8036947a54e06c802e0978c7617d801e05380435a299de03195c500dcbe2985802a00ba51e06c80160538e1a8b582e500bc01600b8be229d818600b8be2188402f005802a02c801a00b817a4ca8e2500bca6e29d8b2e31c82be0ab81a900ae51e0068016036814e00aa602029896a110402ba46801a00580da034814e00a82e600d932900ae29204d401b053801a30ca5da00a846200b80420078a0a78b96ae00082e5010c016389801a2f881b60af8a7500bc01a2f8804229f897a00b4043033802f025802a0519f4a050402b0068be2985401b0068016386401b006a372344a54e81e8d91006cc7a00b802a8dc801a953825e0f482461128042301817aa3284be04c81cd010cd129fc8d9100bc02e00aa37200581c231e8c6e2e9845200784628a4814e2829e2e693800e677402f00592e2389402b0058e260af8c79006c09a005c16e00a823606d801a11282420058be206d816e006844a00a823611ca7f26038d0636487ce010402b00681b605b844a8a488e5006c0166038462053a51ea4e8e168a4804a2f8a7f229b897a0158086023802a037809202d8a0a147801a0078b1e030802e02e40df02381b60128c6a2f8854ea17847102dc016947802a3a6816e385a292024a296374813a6cb87bd024c5ee021804a01580162f88a6e25ea7f22fa814e603a51ea4e816e34181ba05a87ca04f81ca05c80b6075402b0058d060128be29fc980e36480920158a6e2d481b631a8be62f7814e947a93a05b8e168a48c523bb9d56037801e2c782ae2ea81e200a81e205881f61dc81fd037ca0a0068461024c04a2f8819600a8169006c06e00686e618681c5023c04a0058be29fc980e341808e1f38d91023c04a7d28056021933e2f880439fc8016603816e3418e163648042) (ReplayFast.packedGroup 4 0x984624fa8c3231da3925714027047a9f5008cf020278006000814e67780163c28022482801d008c0063c08002027800e0599f4a94795c6680a69265140130038166001800217b8e060399a0a005814e3c299de00880127d295c69479a020c580263c083ea9a68f5a04a99820cf846200aa37206081a62fa88be00b8d7a546820e1ce815d00bc02200180020399a0a00380163c2a51e68081667d295c60c580263c081a262840279479a0205399de4279e1e6288ede1184023007802200180020399a0a003814e677819a0058f0a38181663c083ea1fe9c0600e8ffa44b80f26809fa67e28ab22db95c624393ea2e989c26518952724402300180020399a0a003814e67780163c2801e2a2819a27686f205980222f98c32680802e118a5b611995c600d8a1a370802640091467e9a8a20fd98a2660800a07a9bfe01140270c5802600740370018002680831644d802774d802500bc00600080e6682814e67780163c28a8a06686ee0108d2204b402300180020399a0a05399de0058f0a0078a8a06686f23818c768dc95c61188b8a04180c69329a022439a060c18022913912a3e180270d98a09008cb8e0418a8a2768d5a0098fc244d8a1a40d8f75003c09e))))) (q (ReplayFast.packedGroup 2 0x2780163c2802200998a2002801a4138461006c0060008012027800e008963205980163c28026628800a00c801a680814e677801e2a2819a25686ee3488041006c14e2e88c327068e8a8dc834e42d805a9108019009c00205399de58c801e2a2819a081a8a2450914e44c8fce7e2890e) (ReplayFast.packedGroup 0 0x1200381660018002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1848:=zu 35 0 [33,39,43] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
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
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3064:=zu 59 0 [57,63,43] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  intro h16 h30 h62 h64 h78 h84 h91 h92 h96 h104 h119 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33156 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 13 2 (by decide)),(R (R (zp false [15,54,57] [] 0 0 (by decide)) u16 16) u119 119),bk1.1.1.1.1.2.1⟩,⟨bk109.1.1.1.1.2,(zp true [37,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1489 u30 30),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk109.1.2.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z158,(zb 33 1 (by decide)),(R (zp false [20,24,39] [] 0 0 (by decide)) u104 104),Z158⟩,⟨Z958,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,24,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z309,(m.conC 9 (by decide)),(R (zp false [51,54,57] [] 0 0 (by decide)) u119 119),Z309⟩,⟨Z1134,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),Z1134,Z1134⟩,⟨Z1955,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1955,Z1955⟩,⟨Z2807,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨Z455,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨Z1230,(zp true [14,22,62] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [9,29] [46] 0 1 (by decide)) u30 30),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [9,39,51] [] 0 0 (by decide)) u104 104),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 0 (by decide)),(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),bk65.1.1.1.2.2.2⟩,⟨Z750,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z750,Z750⟩,⟨Z1514,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R Z190 u84 84),(zb 38 1 (by decide)),(R (zp false [23,24,39] [] 0 0 (by decide)) u104 104),(R Z190 u84 84)⟩,⟨Z1002,(zp true [7,38,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1779,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u91 91) u96 96),Z1779,Z1779⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,51,54] [] 0 0 (by decide)) u119 119),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z343,(zb 62 5 (by decide)),Z343,Z343⟩,⟨Z1150,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1150,Z1150⟩,⟨(R Z1992 u104 104),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z499,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z499,Z499⟩,⟨(R Z1301 u91 91),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u104 104),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 22 3 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R (R Z829 u78 78) u96 96),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1577,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1577,Z1577⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z247,(zb 42 5 (by decide)),(R (zp false [23,39,57] [] 0 0 (by decide)) u104 104),Z247⟩,⟨Z1077,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1077,Z1077⟩,⟨Z1837,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1837,Z1837⟩,⟨(R u120 Z2665 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z363,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z363,Z363⟩,⟨Z1167,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1167,Z1167⟩,⟨Z2050,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2050,Z2050⟩,⟨Z2986,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [26,28] [32] 0 1 (by decide)) u91 91),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1344 92),(zp true [14,59,62] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,54] [40] 1 0 (by decide)) u119 119),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3328,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 2 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),bk1.2.1.2.1.1⟩,⟨Z908,(zp true [7,21,59] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1596,(zp true [22,41,62] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z276,(zb 48 4 (by decide)),(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u104 104),Z276⟩,⟨Z1108,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1108,Z1108⟩,⟨(R Z1885 u104 104),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2734,(zp false [5,23,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z390,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z390,Z390⟩,⟨(R Z1198 u119 119),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z602,(R (R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u96 96) u126 126),Z602,Z602⟩,⟨(R Z1383 u28 28),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3394,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30) u119 119),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 14 0 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),bk1.1.1.2.1.2.1⟩,⟨(R Z665 u78 78),(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1494,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1494,Z1494⟩,⟨(R u109 Z2328 109),(zp false [51,57] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z162,(zb 33 5 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z162⟩,⟨Z981,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z981,Z981⟩,⟨Z1742,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z323,(zb 57 4 (by decide)),Z323,Z323⟩,⟨Z1138,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1964,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1964,Z1964⟩,⟨(R Z2812 u56 56),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z471,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z471,Z471⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u91 91) u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 4 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z773,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1518,(zp true [21,41,47] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,9,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z194,(zb 39 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),Z194⟩,⟨(R Z1011 u28 28),(zp true [7,59,62] [] 0 0 (by decide)),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1784,(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z347,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z347,Z347⟩,⟨Z1154,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1154,Z1154⟩,⟨Z1996,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1996,Z1996⟩,⟨Z2942,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),(zp true [21,47] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1306 u91 91),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3283 64),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 3 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,14,28] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1581,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1581,Z1581⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [3,15,54] [] 0 0 (by decide)) u16 16) u119 119),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z260,(zb 44 5 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Z260⟩,⟨Z1090,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1090,Z1090⟩,⟨Z1853,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1853,Z1853⟩,⟨(R Z2678 u84 84),(zp false [5,17,24] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z372,(R (zp true [11,26] [16] 1 0 (by decide)) u91 91),Z372,Z372⟩,⟨Z1176,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨Z2056,(zp false [3,5] [40] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R Z2993 u126 126),(zp false [9,17,18] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z559 u91 91),(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u92 Z1348 92),(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3357,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 2 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z929,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z929,Z929⟩,⟨Z1618,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1618,Z1618⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z289,(zb 51 4 (by decide)),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u104 104),Z289⟩,⟨Z1122,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1122,Z1122⟩,⟨(R Z1889 u104 104),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R Z2758 u56 56) u62 62),(zp false [5,24,53] [] 0 0 (by decide)),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z400,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),Z400,Z400⟩,⟨Z1203,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1203,Z1203⟩,⟨Z2175,(zp false [5,17] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z3052,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u92 Z607 92),(zp true [35,37] [32] 0 1 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96)⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3412,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 14 4 (by decide)),(zp false [17,18,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),(zp true [41,62] [16] 1 0 (by decide)),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1498,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1498,Z1498⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z167,(zb 35 2 (by decide)),(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u119 119),Z167⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1756,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z1756,Z1756⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z331,(m.conC 8 (by decide)),Z331,Z331⟩,⟨Z1142,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1142,Z1142⟩,⟨Z1976,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1976,Z1976⟩,⟨(R u120 (R (R Z2889 u104 104) u119 119) 120),(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),(R u120 (R (R Z2889 u104 104) u119 119) 120),(R u120 (R (R Z2889 u104 104) u119 119) 120)⟩⟩,⟨⟨Z477,(zp true [14,35] [32] 0 1 (by decide)),Z477,Z477⟩,⟨Z1275,(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),Z1275,Z1275⟩,⟨(R u43 Z2225 43),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3153 u126 126),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z35,(zb 20 0 (by decide)),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z35⟩,⟨Z808,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(zp true [21,47,62] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨Z2435,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 41 2 (by decide)),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u119 119),bk65.2.2.1.2.1.2⟩,⟨Z1063,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨bk43.1.2.1.1.1,(R (R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨(R Z2649 u56 56),(zp false [5,9,33] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z351,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),Z351,Z351⟩,⟨Z1158,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),Z1158,Z1158⟩,⟨Z2020,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2020,Z2020⟩,⟨Z2960,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z510 u78 78),(zp true [22,28] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1317,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1317,Z1317⟩,⟨Z2242,(zp false [17,18] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3318,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 2 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),bk65.1.2.1.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1585,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1585,Z1585⟩,⟨bk113.1.1.1.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z265,(zb 47 2 (by decide)),(R (zp false [24,51,54] [] 0 0 (by decide)) u119 119),Z265⟩,⟨Z1095,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1095,Z1095⟩,⟨Z1862,(zp true [28,41,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.2.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1182,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1182,Z1182⟩,⟨Z2064,(zp false [3,17] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨(R Z2998 u126 126),(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [26,62] [16] 1 0 (by decide)) u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1353,(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u91 91) u96 96),Z1353,Z1353⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3378,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 31 0 (by decide)),(R (zp false [18,39,57] [] 0 0 (by decide)) u104 104),bk65.2.1.1.2.1.2⟩,⟨(R Z933 u84 84),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1622 u96 96),(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,20,54] [] 0 0 (by decide)) u119 119),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z296,(zb 53 2 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),Z296⟩,⟨Z1126,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2770,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),Z2770,Z2770⟩⟩,⟨⟨(R Z404 u104 104),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1212,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1212,Z1212⟩,⟨Z2197,(zp false [5,30] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨(R Z3076 u28 28),(zp false [9,23,57] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96)⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u30 30),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3432,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 2 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z746 u16 16),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨bk109.2.2.1.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z182,(zb 37 1 (by decide)),(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),Z182⟩,⟨Z995,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z995,Z995⟩,⟨Z1772,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u91 91) u96 96),Z1772,Z1772⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z335,(m.conC 7 (by decide)),Z335,Z335⟩,⟨Z1146,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨Z1988,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1988,Z1988⟩,⟨Z2893,(R (zp false [6,18,54] [] 0 0 (by decide)) u119 119),Z2893,Z2893⟩⟩,⟨⟨Z485,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨Z1280,(zp true [14,28,62] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3250,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 4 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.1.1⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1573,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),Z1573,Z1573⟩,⟨(R Z2483 u104 104),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 0 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1068,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2654 u56 56),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z356,(zp true [7,37] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1162,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1162,Z1162⟩,⟨(R Z2044 u104 104),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2971 u62 62),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [25,59] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1335 92),(zp true [14,47,59] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3324,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 25 2 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),bk65.1.2.1.1.2.1⟩,⟨Z904,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z904,Z904⟩,⟨Z1589,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z270,(zb 47 5 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),Z270⟩,⟨Z1101,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1101,Z1101⟩,⟨Z1878,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1878,Z1878⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z382,(zp true [11,41] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1191,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1374,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1374,Z1374⟩,⟨bk107.2.2.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3388,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,(zb 31 4 (by decide)),(R (zp false [20,23,39] [] 0 0 (by decide)) u104 104),Z141⟩,⟨Z944,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z944,Z944⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(zp true [25,35,41] [] 0 0 (by decide)),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(zb 54 1 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z300⟩,⟨Z1130,(zp true [11,59,62] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2779,(zp false [5,51,57] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1223 u56 56),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2203,(R (zp false [6,54] [46] 0 1 (by decide)) u119 119),Z2203,Z2203⟩,⟨(R u92 Z3094 92),(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [37,41] [16] 1 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1483,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1483,Z1483⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3437,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 13 3 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨bk109.1.1.1.1.1,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1490 u30 30),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk109.1.2.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z159,(zb 33 2 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),Z159⟩,⟨Z959,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z310,(zb 57 0 (by decide)),Z310,Z310⟩,⟨Z1135,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1135,Z1135⟩,⟨Z1956,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨(R Z2809 u56 56),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),Z459,Z459⟩,⟨(R u120 Z1231 120),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 18 1 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z756,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z756,Z756⟩,⟨Z1515,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,9,17] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R Z191 u84 84),(zb 38 2 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1005,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨Z1780,(R (R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u91 91) u96 96) u126 126),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z344,(zb 63 2 (by decide)),Z344,Z344⟩,⟨Z1151,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨(R Z1993 u104 104),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z500,(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),Z500,Z500⟩,⟨(R Z1302 u91 91),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 23 0 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1578,(zp true [22,28,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z249,(zb 44 0 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),Z249⟩,⟨Z1082,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1082,Z1082⟩,⟨Z1848,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1848,Z1848⟩,⟨(R u120 Z2666 120),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z365,Z365⟩,⟨Z1172,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1172,Z1172⟩,⟨Z2051,(zp true [47,59,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2987,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2987,Z2987⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [26,35] [32] 0 1 (by decide)) u91 91),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1345 92),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3339,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 4 (by decide)),(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u119 119),bk1.2.1.1.2.1.2⟩,⟨Z926,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨Z1612,(zp true [22,47,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z277,(zb 48 5 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),Z277⟩,⟨Z1111,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1111,Z1111⟩,⟨(R Z1886 u104 104),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z391,(zp true [11,62] [32] 0 1 (by decide)),Z391,Z391⟩,⟨(R Z1199 u119 119),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z603 92),(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1384 u28 28),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3395,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 14 1 (by decide)),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),bk1.1.1.2.1.2.2⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1495,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1495,Z1495⟩,⟨Z2329,(zp false [51,57] [46] 0 1 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z164,(zb 34 5 (by decide)),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z164⟩,⟨(R (R Z983 u84 84) u91 91),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1749,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1749,Z1749⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z328,(zb 57 5 (by decide)),Z328,Z328⟩,⟨Z1139,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1139,Z1139⟩,⟨Z1965,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1965,Z1965⟩,⟨(R u120 Z2879 120),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z472,(R (zp true [14,26] [16] 1 0 (by decide)) u91 91),Z472,Z472⟩,⟨Z1254,(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),Z1254,Z1254⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 5 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z774,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z774,Z774⟩,⟨Z1550,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1550,Z1550⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 39 2 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk1.2.2.1.2.1.2⟩,⟨(R Z1014 u28 28),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,38,41] [] 0 0 (by decide)) u91 91),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2626 u119 119),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z348,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z348,Z348⟩,⟨Z1155,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u91 91),Z1155,Z1155⟩,⟨Z2006,(zp true [38,41,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2946,(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(zp true [14,35,41] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u119 119),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 4 (by decide)),(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),bk65.1.2.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1582,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z261,(m.conC 4 (by decide)),(R (R (zp false [24,29,54] [] 0 0 (by decide)) u30 30) u119 119),Z261⟩,⟨Z1091,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1091,Z1091⟩,⟨Z1856,(zp true [28,38,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2681,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),Z2681,Z2681⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [11,26] [32] 0 1 (by decide)) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1177,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1177,Z1177⟩,⟨Z2058,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z2058,Z2058⟩,⟨(R Z2994 u126 126),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z565,(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),Z565,Z565⟩,⟨(R u92 Z1349 92),(R (zp true [19,25,37] [] 0 0 (by decide)) u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3359,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 4 (by decide)),(R (zp false [18,33,54] [] 0 0 (by decide)) u119 119),bk65.2.1.2.1.1⟩,⟨(R Z930 u84 84),(zp true [7,22,38] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1619 u91 91) u96 96),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u113 Z2521 113),(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,(zb 51 5 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u104 104),Z292⟩,⟨Z1123,(zp true [11,37,41] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1890,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1890,Z1890⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1206,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1206,Z1206⟩,⟨Z2176,(zp false [5,20] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R u64 Z3053 64),(zp false [9,23,30] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u92 Z608 92),(zp true [35,38] [32] 0 1 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96)⟩,⟨(R u45 Z2312 45),(zp false [24,30] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3415,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 14 5 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z696 u30 30),(zp true [41,62] [32] 0 1 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1499,(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),Z1499,Z1499⟩,⟨bk45.2.1.2.2.1,(zp false [3,5,33] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z172,(zb 35 3 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z172⟩,⟨Z990,(zp true [7,35,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1768,(R (zp true [26,28,59] [] 0 0 (by decide)) u91 91),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z332,(zb 59 3 (by decide)),Z332,Z332⟩,⟨Z1143,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1143,Z1143⟩,⟨Z1979,(zp true [35,41,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R (R u120 (R (R Z2890 u104 104) u119 119) 120) u128 128),(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),(R (R u120 (R (R Z2890 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2890 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z478,(zp true [14,37] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1276,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1276,Z1276⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3211,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 1 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.1.2⟩,⟨Z810,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z810,Z810⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R Z2457 u16 16),(zp false [3,9,53] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 41 3 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),bk65.2.2.1.1.2.1⟩,⟨Z1064,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨Z1807,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),Z1807,Z1807⟩,⟨(R Z2650 u56 56),(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z352,(R (zp true [7,26] [32] 0 1 (by decide)) u91 91),Z352,Z352⟩,⟨Z1159,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1159,Z1159⟩,⟨Z2021,(zp true [38,59,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2962,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(zp true [14,41,47] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3319,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 3 (by decide)),(R (zp false [18,24,39] [] 0 0 (by decide)) u104 104),bk65.1.2.2.1.1⟩,⟨Z883,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u84 84) u91 91),Z883,Z883⟩,⟨Z1586,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z267,(zb 47 3 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),Z267⟩,⟨Z1096,(R (zp true [11,26,47] [] 0 0 (by decide)) u91 91),Z1096,Z1096⟩,⟨Z1866,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1866,Z1866⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1185,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨Z2067,(zp false [3,18] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2999,(zp false [9,17,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1358,(R (R (zp true [19,26,35] [] 0 0 (by decide)) u84 84) u91 91),Z1358,Z1358⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3380,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 31 1 (by decide)),(R (zp false [18,51,54] [] 0 0 (by decide)) u119 119),bk65.2.1.1.2.2.1⟩,⟨Z934,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z934,Z934⟩,⟨(R (R Z1623 u91 91) u96 96),(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 53 4 (by decide)),(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u119 119),(R Z297 u78 78)⟩,⟨Z1127,(zp true [11,41,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk109.1.1.2.1.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2772 120),(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z405 u104 104),(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1213,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1213,Z1213⟩,⟨Z2199,(zp false [6,20] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨(R u92 Z3082 92),(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z613,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z613,Z613⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨bk109.2.1.1.1.1,(R (zp false [29,33] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3433,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 3 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z747 u16 16),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1506,Z1506⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z185,(zb 37 2 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z185⟩,⟨Z996,(zp true [7,37,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1774,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u91 91) u96 96),Z1774,Z1774⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z336,(zb 62 0 (by decide)),Z336,Z336⟩,⟨Z1147,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1147,Z1147⟩,⟨Z1989,(zp true [35,59,62] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z488,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1286,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1286,Z1286⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3258 u119 119) u128 128),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 5 (by decide)),(R (zp false [17,30,39] [] 0 0 (by decide)) u104 104),bk1.1.2.2.1.2.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1574,(R (zp true [22,26,59] [] 0 0 (by decide)) u91 91),Z1574,Z1574⟩,⟨(R Z2484 u128 128),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 42 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1070,(zp true [11,14,47] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2659 120),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z357,(zp true [7,47] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1163,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1163,Z1163⟩,⟨(R (R Z2046 u104 104) u119 119),(zp true [41,47,62] [] 0 0 (by decide)),(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,⟨(R Z2972 u62 62),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1336 92),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3325,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,(zb 25 4 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),Z87⟩,⟨Z905,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z905,Z905⟩,⟨Z1590,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,17,54] [] 0 0 (by decide)) u119 119),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z271,(zb 48 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),Z271⟩,⟨Z1102,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨Z1879,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z384,(zp true [11,47] [16] 1 0 (by decide)),Z384,Z384⟩,⟨Z1195,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1195,Z1195⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,30] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,18,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z596,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨Z1375,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1375,Z1375⟩,⟨bk45.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3390,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z146,(zb 31 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z146⟩,⟨Z953,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z953,Z953⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,23,54] [] 0 0 (by decide)) u119 119),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z304,(zb 54 2 (by decide)),(R (zp false [30,39,57] [] 0 0 (by decide)) u104 104),Z304⟩,⟨Z1131,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2785 u126 126),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1224 u56 56),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2204,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2204,Z2204⟩,⟨(R u92 Z3098 92),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [37,41] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1484,(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1484,Z1484⟩,⟨bk109.2.1.1.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3439,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 13 4 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨bk109.1.1.1.2.2.2,(zp true [41,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1491 u30 30),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk109.1.2.1.1.2,(R (zp false [30,54] [46] 0 1 (by decide)) u119 119),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z160,(zb 33 3 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z160⟩,⟨Z960,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 57 2 (by decide)),Z320,Z320⟩,⟨Z1136,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1136,Z1136⟩,⟨Z1959,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1959,Z1959⟩,⟨(R Z2810 u56 56),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z463,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z463,Z463⟩,⟨(R u120 Z1237 120),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 18 2 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z758,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z758,Z758⟩,⟨Z1516,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,9,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨(R Z192 u84 84),(zb 38 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨Z1008,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1008,Z1008⟩,⟨Z1781,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u91 91) u96 96),Z1781,Z1781⟩,⟨bk113.2.1.2.1.1,(zp false [5,6,9] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z345,(zb 63 3 (by decide)),Z345,Z345⟩,⟨Z1152,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1152,Z1152⟩,⟨Z1994,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1994,Z1994⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z501,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),Z501,Z501⟩,⟨(R Z1304 u91 91),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3271 64),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 23 1 (by decide)),(R (zp false [18,20,39] [] 0 0 (by decide)) u104 104),bk1.1.2.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1579,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1579,Z1579⟩,⟨bk49.1.1.1.1.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z256,(zb 44 1 (by decide)),(R (zp false [23,54,57] [] 0 0 (by decide)) u119 119),Z256⟩,⟨Z1083,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1083,Z1083⟩,⟨Z1849,(zp true [28,35,41] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2668,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨Z366,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z366,Z366⟩,⟨Z1173,(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96) u126 126),Z1173,Z1173⟩,⟨Z2053,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2053,Z2053⟩,⟨Z2988,(R (R (zp false [9,15,54] [] 0 0 (by decide)) u16 16) u119 119),Z2988,Z2988⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [26,37] [32] 0 1 (by decide)) u91 91),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1346 92),(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.2.2.1.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3351,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 28 0 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),bk1.2.1.1.1.2.2⟩,⟨Z927,(zp true [7,21,62] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1613,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1613,Z1613⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z285,(zb 51 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z285⟩,⟨Z1114,(zp true [11,35,41] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1887,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1887,Z1887⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [5,24,39] [] 0 0 (by decide)) u104 104),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z393,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z393,Z393⟩,⟨(R Z1200 u119 119),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,20,39] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1385 u28 28),(R (R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u96 96) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.1.2.2.1,(zp false [23,30] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3397,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 14 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z693 u16 16),(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1496,(zp true [21,25,37] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z165,(zb 35 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),Z165⟩,⟨(R (R Z984 u84 84) u91 91),(zp true [7,35,37] [] 0 0 (by decide)),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1754,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u91 91) u96 96),Z1754,Z1754⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z329,(m.conC 2 (by decide)),Z329,Z329⟩,⟨Z1140,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z1967,(zp true [35,37,41] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R (R u120 (R (R Z2887 u104 104) u119 119) 120) u128 128),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R (R u120 (R (R Z2887 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2887 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z474,(R (zp true [14,26] [32] 0 1 (by decide)) u91 91),Z474,Z474⟩,⟨Z1255,(R (zp true [14,26,59] [] 0 0 (by decide)) u91 91),Z1255,Z1255⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 19 2 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),bk65.1.2.1.1.1⟩,⟨Z775,(zp true [7,11,41] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R (R Z1567 u96 96) u126 126),(zp true [21,41,62] [] 0 0 (by decide)),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,9,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),bk1.2.2.1.1.2.2⟩,⟨Z1042,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1042,Z1042⟩,⟨bk43.1.1.2.2.2.2,(R (R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2628,(zp false [5,9,17] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z349,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z349,Z349⟩,⟨Z1156,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u91 91) u96 96),Z1156,Z1156⟩,⟨Z2017,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2017,Z2017⟩,⟨Z2949,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),Z2949,Z2949⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1315,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 (R Z3289 u56 56) 64),(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u119 119),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1583,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z1583,Z1583⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z262,(zb 47 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),Z262⟩,⟨Z1093,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1858,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1858,Z1858⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zp true [11,28] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1179,Z1179⟩,⟨Z2060,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2060,Z2060⟩,⟨(R Z2995 u126 126),(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u91 91) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1351,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1351,Z1351⟩,⟨bk107.2.1.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3373,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 30 0 (by decide)),(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),bk65.2.1.2.1.2.1⟩,⟨(R Z931 u84 84),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1620 u91 91) u96 96),(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨Z2522,(zp false [3,20,30] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z294 u78 78),(zb 53 0 (by decide)),(R (R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u104 104) u119 119),(R Z294 u78 78)⟩,⟨Z1124,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1124,Z1124⟩,⟨bk45.1.1.2.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2763 120),(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z402 u104 104),(R (R (zp true [13,26] [32] 0 1 (by decide)) u78 78) u91 91),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1207,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1207,Z1207⟩,⟨Z2177,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),Z2177,Z2177⟩,⟨(R u64 Z3063 64),(zp false [9,23,33] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z609,(zp true [35,41] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R (R u92 (R Z1462 u91 91) 92) u96 96),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R (R u92 (R Z1462 u91 91) 92) u96 96),(R (R u92 (R Z1462 u91 91) 92) u96 96)⟩,⟨bk109.1.2.2.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3417,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 0 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),bk65.1.1.1.2.1⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1500,(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1500,Z1500⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z176,(zb 35 5 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),Z176⟩,⟨Z992,(zp true [7,37,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1769,(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1769,Z1769⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,30,54] [] 0 0 (by decide)) u119 119),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z333,(m.conC 0 (by decide)),Z333,Z333⟩,⟨Z1144,(R (R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84) u126 126),Z1144,Z1144⟩,⟨Z1986,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1986,Z1986⟩,⟨(R (R u120 (R (R Z2891 u104 104) u119 119) 120) u128 128),(R (zp false [6,18,39] [] 0 0 (by decide)) u104 104),(R (R u120 (R (R Z2891 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2891 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z480,(zp true [14,41] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1278,(zp true [14,28,59] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3220 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 2 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.2.1⟩,⟨Z812,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2474,(zp false [3,9,57] [] 0 0 (by decide)),Z2474,Z2474⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 41 4 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1065,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,47,59] [] 0 0 (by decide)) u91 91),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2651 u56 56),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z353,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),Z353,Z353⟩,⟨Z1160,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨Z2022,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2022,Z2022⟩,⟨(R Z2968 u62 62),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z512,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3321,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 4 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z894,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z894,Z894⟩,⟨Z1587,(zp true [22,35,38] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z268,(zb 47 4 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u30 30),Z268⟩,⟨Z1098,(R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1098,Z1098⟩,⟨Z1873,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z380,(zp true [11,35] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1186,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨(R Z2072 u56 56),(zp false [3,20] [40] 1 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,18,23] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [28,37] [32] 0 1 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1371,(R (R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u91 91) u126 126),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3384,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 2 (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z936,(R (zp true [7,26,35] [] 0 0 (by decide)) u91 91),Z936,Z936⟩,⟨(R Z1624 u91 91),(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨bk49.1.2.1.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 53 5 (by decide)),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u119 119),(R Z298 u78 78)⟩,⟨Z1128,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨bk109.1.1.2.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2773 120),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u119 119),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1215,(zp true [14,21,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2201,(R (zp false [6,29] [46] 0 1 (by decide)) u30 30),Z2201,Z2201⟩,⟨(R u92 Z3087 92),(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [35,62] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1466,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u104 104),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3434,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 4 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),bk65.1.1.2.1.2.1⟩,⟨(R Z748 u16 16),(zp true [47,62] [16] 1 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,(zp true [21,35,37] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.2.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 37 3 (by decide)),(R (zp false [20,54,57] [] 0 0 (by decide)) u119 119),(R Z188 u84 84)⟩,⟨Z999,(zp true [7,38,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1775,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u91 91) u96 96),Z1775,Z1775⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [3,39,54] [] 0 0 (by decide)) u104 104) u119 119),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(m.conC 6 (by decide)),Z340,Z340⟩,⟨Z1148,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u91 91),Z1148,Z1148⟩,⟨(R Z1990 u104 104),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z489,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),Z489,Z489⟩,⟨Z1287,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1287,Z1287⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 21 1 (by decide)),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),bk1.1.2.1.2.2.2⟩,⟨(R (R Z827 u78 78) u96 96),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1575,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1575,Z1575⟩,⟨(R (R Z2485 u104 104) u128 128),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 42 2 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),bk65.2.2.1.1.1⟩,⟨Z1072,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1072,Z1072⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,59,62] [] 0 0 (by decide)) u91 91),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2660 120),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z359,(zp true [7,47] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1164,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1164,Z1164⟩,⟨(R (R Z2047 u104 104) u119 119),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,⟨Z2975,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2975,Z2975⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1337 92),(zp true [14,47,62] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3326,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,(zb 26 0 (by decide)),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z88⟩,⟨Z906,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z906,Z906⟩,⟨Z1591,(zp true [22,41,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z272,(zb 48 2 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u119 119),Z272⟩,⟨Z1105,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1105,Z1105⟩,⟨Z1883,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1883,Z1883⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z385,(zp true [11,47] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R Z1196 u119 119),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,18,39] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1381 u28 28),(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [20,54] [40] 1 0 (by decide)) u119 119),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3392,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z147,(m.conC 11 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z147⟩,⟨Z954,(zp true [7,28,62] [] 0 0 (by decide)),Z954,Z954⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [25,37,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z307,(m.conC 3 (by decide)),(R (zp false [30,54,57] [] 0 0 (by decide)) u119 119),Z307⟩,⟨Z1132,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1132,Z1132⟩,⟨Z1939,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨Z2801,(zp false [6,9,18] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1225 u56 56),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2205,(zp false [9,20] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R Z3099 u128 128),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [37,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1487 u30 30),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u30 30),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3451,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u119 119),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 13 5 (by decide)),(zp false [17,18,24] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨bk109.1.1.1.2.2.1,(zp true [41,59] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1493,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1493,Z1493⟩,⟨bk109.2.1.2.1.1,(zp false [30,57] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z161,(zb 33 4 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),Z161⟩,⟨Z962,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z962,Z962⟩,⟨Z1731,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z321,(zb 57 3 (by decide)),Z321,Z321⟩,⟨Z1137,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨Z1962,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z1962,Z1962⟩,⟨(R Z2811 u56 56),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z466,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),Z466,Z466⟩,⟨(R u120 Z1243 120),(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 18 3 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),bk65.1.1.2.2.1.1⟩,⟨Z772,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z772,Z772⟩,⟨Z1517,(zp true [21,38,62] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,9,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R Z193 u84 84),(zb 38 5 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),(R Z193 u84 84)⟩,⟨(R Z1010 u28 28),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1782,(R (R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z346,(zp true [7,11] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1153,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨(R Z1995 u104 104),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z505,(zp true [21,47] [16] 1 0 (by decide)),Z505,Z505⟩,⟨Z1305,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1305,Z1305⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3274 64),(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 23 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),bk65.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1580,(zp true [22,28,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z258,(zb 44 2 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),Z258⟩,⟨Z1089,(zp true [11,21,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1850,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1850,Z1850⟩,⟨(R u120 Z2671 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z369,(zp true [11,14] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1175,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1175,Z1175⟩,⟨Z2054,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2054,Z2054⟩,⟨Z2992,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2992,Z2992⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [26,41] [32] 0 1 (by decide)) u91 91),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1347 92),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3353,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 1 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z928,(zp true [7,22,28] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1614,(zp true [22,47,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,18,54] [] 0 0 (by decide)) u119 119),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z286,(zb 51 2 (by decide)),(R (R (zp false [29,33,54] [] 0 0 (by decide)) u30 30) u119 119),Z286⟩,⟨(R Z1121 u30 30),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z1888 u104 104),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R Z2757 u56 56),(zp false [5,24,51] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z396,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z396,Z396⟩,⟨Z1201,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z2155,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2155,Z2155⟩,⟨(R Z3047 u91 91),(zp false [9,23,24] [] 0 0 (by decide)),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z606,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),Z606,Z606⟩,⟨(R u92 Z1455 92),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk45.1.2.1.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3399,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 14 3 (by decide)),(R (zp false [17,18,54] [] 0 0 (by decide)) u119 119),bk1.1.2.1.1.1⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1497,(zp true [21,25,47] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk45.2.2.1.1.1,(zp false [3,5,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z166,(zb 35 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Z166⟩,⟨(R Z985 u84 84),(zp true [7,35,41] [] 0 0 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,(R (zp true [26,28,41] [] 0 0 (by decide)) u91 91),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u119 119),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z330,(zb 59 2 (by decide)),Z330,Z330⟩,⟨Z1141,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84) u96 96),Z1141,Z1141⟩,⟨Z1975,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1975,Z1975⟩,⟨(R (R u120 (R Z2888 u119 119) 120) u128 128),(zp false [6,17,18] [] 0 0 (by decide)),(R (R u120 (R Z2888 u119 119) 120) u128 128),(R (R u120 (R Z2888 u119 119) 120) u128 128)⟩⟩,⟨⟨Z475,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z475,Z475⟩,⟨Z1266,(R (R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1266,Z1266⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 19 3 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),(R u65 Z34 65)⟩,⟨Z776,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,9,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),bk1.2.2.1.2.2.2⟩,⟨Z1044,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1044,Z1044⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2648,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Z2648,Z2648⟩⟩,⟨⟨Z350,(zp true [7,14] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1157,(R (R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u91 91) u126 126),Z1157,Z1157⟩,⟨Z2018,(zp true [38,47,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2956,(R (zp false [6,39,53] [] 0 0 (by decide)) u104 104),Z2956,Z2956⟩⟩,⟨⟨Z509,(zp true [22,28] [32] 0 0 (by decide)),Z509,Z509⟩,⟨Z1316,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 24 1 (by decide)),(R (zp false [18,23,54] [] 0 0 (by decide)) u119 119),bk65.1.2.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1584,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(zp false [3,17,23] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,(zb 47 1 (by decide)),(R (zp false [24,39,51] [] 0 0 (by decide)) u104 104),Z263⟩,⟨Z1094,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1094,Z1094⟩,⟨Z1859,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1859,Z1859⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1180,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨Z2062,(zp false [3,17] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R Z2997 u126 126),(zp false [9,17,33] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u91 91) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1352,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1352,Z1352⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3375,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 5 (by decide)),(R (R (zp false [18,39,54] [] 0 0 (by decide)) u104 104) u119 119),bk65.2.1.1.2.1.1⟩,⟨(R Z932 u84 84),(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 53 1 (by decide)),(R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u104 104),(R Z295 u78 78)⟩,⟨Z1125,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨bk45.1.1.2.2.2.2,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u120 Z2764 120),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z403 u104 104),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1209,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1209,Z1209⟩,⟨Z2178,(zp false [5,30] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R u64 Z3064 64),(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u92 Z610 92),(zp true [35,47] [16] 1 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 (R (R Z1463 u84 84) u91 91) 92),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R u92 (R (R Z1463 u84 84) u91 91) 92),(R u92 (R (R Z1463 u84 84) u91 91) 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3418,(R (R (zp false [15,33,54] [] 0 0 (by decide)) u16 16) u119 119),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 1 (by decide)),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),bk65.1.1.1.2.2.1⟩,⟨Z724,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1501,(zp true [21,28,47] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk45.2.1.2.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z178,(zb 37 0 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z178⟩,⟨Z993,(zp true [7,37,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1771,(R (zp true [26,28,62] [] 0 0 (by decide)) u91 91),Z1771,Z1771⟩,⟨Z2575,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z334,(m.conC 1 (by decide)),Z334,Z334⟩,⟨Z1145,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1145,Z1145⟩,⟨Z1987,(zp true [35,47,62] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(zp false [6,18,51] [] 0 0 (by decide)),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z483,(zp true [14,47] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1279,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1279,Z1279⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3237,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u119 119),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 3 (by decide)),(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u119 119),bk1.1.2.1.1.2.2⟩,⟨Z821,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u78 78) u91 91),Z821,Z821⟩,⟨Z1572,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1572,Z1572⟩,⟨(R (R Z2482 u104 104) u128 128),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 41 5 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),bk65.2.2.1.2.1.1⟩,⟨Z1067,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1067,Z1067⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2653 u56 56),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z354,(zp true [7,35] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1161,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R (R Z2043 u104 104) u119 119),(zp true [41,47,59] [] 0 0 (by decide)),(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,⟨Z2970,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2970,Z2970⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1334 92),(zp true [14,41,62] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3322,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 5 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z898,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z898,Z898⟩,⟨Z1588,(zp true [22,37,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z269,(m.conC 10 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u104 104),Z269⟩,⟨Z1099,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1099,Z1099⟩,⟨Z1877,(zp true [28,59,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z381,(zp true [11,37] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1188,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1188,Z1188⟩,⟨(R Z2075 u56 56),(zp false [3,23] [46] 0 1 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z592,(zp true [28,41] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1372,(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1372,Z1372⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3385,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 31 3 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),bk65.2.1.1.1.2.2⟩,⟨Z941,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z941,Z941⟩,⟨(R u64 Z1634 64),(zp true [25,35,37] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 54 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),(R Z299 u78 78)⟩,⟨Z1129,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1129,Z1129⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2776 120),(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1218,(R (zp true [14,22,26] [] 0 0 (by decide)) u91 91),Z1218,Z1218⟩,⟨Z2202,(zp false [6,30] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R u92 Z3093 92),(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [37,38] [32] 0 1 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1477,(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1477,Z1477⟩,⟨bk109.2.1.1.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3436,(R (R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u104 104) u119 119),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 5 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z749 u16 16),(zp true [47,62] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(zp true [21,35,41] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z189,(zb 38 0 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z189⟩,⟨Z1001,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1001,Z1001⟩,⟨Z1778,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u91 91) u96 96),Z1778,Z1778⟩,⟨bk49.2.1.1.1.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z341,(zb 62 3 (by decide)),Z341,Z341⟩,⟨Z1149,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨(R Z1991 u104 104),(zp true [37,38,59] [] 0 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z495,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z495,Z495⟩,⟨Z1299,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1299,Z1299⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3261 u119 119) u128 128),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 22 0 (by decide)),(R (zp false [17,51,54] [] 0 0 (by decide)) u119 119),bk1.1.2.2.1.1⟩,⟨(R Z828 u96 96),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1576,(R (zp true [22,26,62] [] 0 0 (by decide)) u91 91),Z1576,Z1576⟩,⟨(R (R Z2486 u104 104) u128 128),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z244,(zb 42 3 (by decide)),(R (R (zp false [23,39,54] [] 0 0 (by decide)) u104 104) u119 119),Z244⟩,⟨Z1076,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1076,Z1076⟩,⟨Z1833,(R (R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u91 91) u126 126),Z1833,Z1833⟩,⟨Z2662,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨Z360,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z360,Z360⟩,⟨Z1166,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1166,Z1166⟩,⟨(R Z2048 u119 119),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨Z2976,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [25,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1339,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1339,Z1339⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3327,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 1 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),bk1.2.1.2.1.2.2⟩,⟨Z907,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z907,Z907⟩,⟨Z1592,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z273,(zb 48 3 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),Z273⟩,⟨Z1107,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1107,Z1107⟩,⟨(R Z1884 u104 104),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2731 u119 119),(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z387,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z387,Z387⟩,⟨(R Z1197 u119 119),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,18,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1382 u28 28),(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.1.2.2.1.1,(R (zp false [20,54] [46] 0 1 (by decide)) u119 119),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3393,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,(zb 33 0 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),Z152⟩,⟨Z957,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z957,Z957⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z308,(zb 54 5 (by decide)),(R (zp false [39,51,57] [] 0 0 (by decide)) u104 104),Z308⟩,⟨Z1133,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨Z1943,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1943,Z1943⟩,⟨Z2804,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1227 u56 56),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2206,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Z2206,Z2206⟩,⟨Z3105,(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1488 u30 30),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk109.1.2.2.1.1,(zp false [30,33] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3452,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
