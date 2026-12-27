import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s17101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7526983234382605828120) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 134154579509308) (lf 26941055131685) (lf 26941055131685)) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 7379382255801213173892) (lf 8855355976573503766558) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089971177395601554) (lf 8560027918612425900046) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8120967257) (lf 17248952513)) (node (node (lf 117108257235091) (lf 112162400469046) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873583) (lf 747687702123823140) (lf 3959873583) (lf 3959873583)) (lf 7315726437) (lf 3440993)) (node (node (lf 1026915284316102818) (lf 8855446073854818779212) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 119310502109321) (lf 1153049059365027882) (lf 119310502109321) (lf 119310502109321)) (lf 16846282987) (lf 1080977171206242382))) (node (node (node (lf 7158066364012550996100) (lf 6863008534118911098904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218149) (lf 6125057697579801018376) (lf 15906218149) (lf 15906218149)) (lf 8855446076609906966728) (lf 2023543)) (node (node (lf 1417361) (lf 116559507521576) (lf 1417361) (lf 1417361)) (node (lf 1107986125593821334) (lf 11140562982) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761931) (lf 3424537)) (node (node (lf 12282224791) (lf 116561118134336) (lf 12282224791) (lf 12282224791)) (node (lf 12953518256) (lf 8707691955289546227748) (lf 12953518256) (lf 12953518256)) (lf 15369543845) (lf 3252619)) (node (node (lf 26940786663461) (lf 116008409333780) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 8781695110963702595632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175177933) (lf 6862945479326081286160))) (node (node (node (lf 1105927) (lf 9150341752166807830558) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 7674611221371986198536) (lf 7449468943) (lf 7449468943)) (lf 134704738771093) (lf 141303956299961)) (node (node (lf 113810124972175) (lf 11543101484) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107875993) (lf 127555160834096) (lf 101717107875993) (lf 101717107875993)) (lf 1126021966727823514) (lf 3162411)) (node (node (lf 972878684850651272) (lf 131955623329876) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 117111478853765) (lf 1153051257985663012) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 13087408144)) (node (node (lf 31339370061833) (lf 15570985064) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920481182758518798) (lf 1044942872669356092) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1080995317913796814) (lf 109960827043856))) (node (node (node (lf 40133852274697) (lf 131951999451166) (lf 40133852274697) (lf 40133852274697)) (node (lf 106114751766697) (lf 1044909887320457224) (lf 106114751766697) (lf 106114751766697)) (lf 1777863) (lf 2056379)) (node (node (lf 1225023082331250696) (lf 15033172014) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 4094124059) (lf 2097212) (lf 4094124059) (lf 4094124059)) (lf 140752589668560) (lf 3391821)) (node (node (lf 122056462254230) (lf 8855392020763685584954) (lf 122056462254230) (lf 122056462254230)) (node (lf 57729796874311) (lf 8560118005998136262698) (lf 57729796874311) (lf 57729796874311)) (lf 136905372803273) (lf 12215148598)) (node (node (lf 128104984289417) (lf 1004399485067329574) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750412361) (lf 8781713142954398154832) (lf 53331750412361) (lf 53331750412361)) (lf 141303419363565) (lf 9150485859658302554128)))) (node (node (node (node (lf 1204357) (lf 7379454317788934766616) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 6272532570977943535624) (lf 59926403964965) (lf 59926403964965)) (lf 132505178595529) (lf 16846348531)) (node (node (lf 2885804043) (lf 9150666011339979096094) (lf 2885804043) (lf 2885804043)) (node (lf 3691405351) (lf 93468420816916) (lf 3691405351) (lf 3691405351)) (lf 8120901657) (lf 141303956119745)) (node (node (lf 14295408773) (lf 131953610063926) (lf 14295408773) (lf 14295408773)) (node (lf 483375) (lf 6789167521225479897124) (lf 483375) (lf 483375)) (lf 7315693637) (lf 3539297)) (node (node (lf 88859811084653856798556166) (lf 950356287525617672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 7674674293757002055728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772246187) (lf 9150269686876188377104))) (node (node (node (lf 4630683653) (lf 7527136356769936703512) (lf 4630683653) (lf 4630683653)) (node (lf 3288719375) (lf 738665109706276872) (lf 3288719375) (lf 3288719375)) (lf 696403) (lf 16712130791)) (node (node (lf 1679533) (lf 8264961092519480180776) (lf 1679533) (lf 1679533)) (node (lf 31339772715033) (lf 97867943788586) (lf 31339772715033) (lf 31339772715033)) (lf 1007691) (lf 3440927)) (node (node (lf 31337759301653) (lf 113263120072776) (lf 31337759301653) (lf 31337759301653)) (node (lf 140750441873584) (lf 1044925280483246116) (lf 140750441873584) (lf 140750441873584)) (lf 7047274535) (lf 3473785)) (node (node (lf 31339370061863) (lf 14966669354) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027432139) (lf 1153051258790969392) (lf 14027432139) (lf 14027432139)) (lf 15906480301) (lf 7600815242275805528080))) (node (node (node (lf 10134560903) (lf 864777994169073694) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622097) (lf 6789194527430081380360) (lf 35737416622097) (lf 35737416622097)) (lf 1098997070630109332) (lf 136905641107641)) (node (node (lf 7600770206283894702214) (lf 105564659515436) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 136902151184553) (lf 17181311024) (lf 136902151184553) (lf 136902151184553)) (lf 1843423) (lf 3244349)) (node (node (lf 1269899) (lf 136355548954736) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 1153018272770555942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500509225) (lf 13087473688)) (node (node (lf 89464347826477860678582280) (lf 15973736558) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405666967695) (lf 1071971067906097212) (lf 131405666967695) (lf 131405666967695)) (lf 62129856946281) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 9150404802561591132190) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751733905) (lf 8560172030501967134728) (lf 106114751733905) (lf 106114751733905)) (lf 2023635) (lf 17249034477)) (node (node (lf 114910844559503) (lf 864791188308672558) (lf 114910844559503) (lf 114910844559503)) (node (lf 137451504287914) (lf 130855843250256) (lf 137451504287914) (lf 137451504287914)) (lf 1990885) (lf 3490127)) (node (node (lf 303139) (lf 8265060184905422045248) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 936842186350624810) (lf 57729259970569) (lf 57729259970569)) (lf 9150666052579048063176) (lf 13087801408)) (node (node (lf 8560118009301034107016) (lf 1071979318270083114) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 53331750412305) (lf 141303419363505) (lf 8265069165716397735952)))) (node (node (node (node (lf 1204359) (lf 864774695634190360) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 93467615510536) (lf 59927477755949) (lf 59927477755949)) (lf 132505178595473) (lf 66528306045013)) (node (node (lf 1663115) (lf 837761893560336424) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 792714902304587796) (lf 101717107859607) (lf 101717107859607)) (lf 14564368537) (lf 3547567)) (node (node (lf 3691192343) (lf 113262180548666) (lf 3691192343) (lf 3691192343)) (node (lf 450591) (lf 1153014974101405732) (lf 450591) (lf 450591)) (lf 16443580645) (lf 3342697)) (node (node (lf 127005875314855) (lf 140751649439752) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 882802288551755824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175177963) (lf 6862900443329807499280))) (node (node (node (lf 11074084997) (lf 8855355973274968883224) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 1153011673687425032) (lf 25841409253391) (lf 25841409253391)) (lf 1728659) (lf 1117028513516142774)) (node (node (lf 43432789811215) (lf 8855274917277769089064) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524816023593) (lf 114360618450986) (lf 66524816023593) (lf 66524816023593)) (lf 2056415) (lf 3227941)) (node (node (lf 10330573028832560988168) (lf 136352864600136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630403) (lf 8560172045895129923620) (lf 1630403) (lf 1630403)) (lf 15638257863) (lf 3219847)) (node (node (lf 57728185999399) (lf 14966734898) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513101) (lf 1062950674377441336) (lf 15906513101) (lf 15906513101)) (lf 7584210991) (lf 9664053264))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672361) (lf 8707655911099364409352) (lf 62125695672361) (lf 62125695672361)) (lf 729111) (lf 9445854497302812360888)) (node (node (lf 927828394254614662) (lf 8855392013067104190508) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1116998273120780456) (lf 129754720993336) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1585320401323098192) (lf 3195205)) (node (node (lf 12550660251) (lf 8264979114614571089974) (lf 12550660251) (lf 12550660251)) (node (lf 98531217785703672605851654) (lf 1153022670817132582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132506789404873) (lf 10940039198)) (node (node (lf 97318121824393) (lf 1004403882979688484) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297806) (lf 1071986461069115452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856913457) (lf 7379535378184181071888))) (node (node (node (lf 110511187370119) (lf 8264979101420431556638) (lf 110511187370119) (lf 110511187370119)) (node (lf 1080969475564863656) (lf 8707908112678497615880) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1826967) (lf 17181917420)) (node (node (lf 936845489248256136) (lf 1116994970222805038) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35738222026797) (lf 17181769832) (lf 35738222026797) (lf 35738222026797)) (lf 1990887) (lf 3359063)) (node (node (lf 1368227) (lf 7600977402648716738632) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 140748897353770) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150666052578913616040) (lf 13826023502)) (node (node (lf 102815948431499) (lf 1044957720908464176) (lf 102815948431499) (lf 102815948431499)) (lf 44535388905489) (lf 132507057856689) (lf 9150666003643397701648)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 114358336749576) (lf 130303739125925) (lf 130303739125925)) (lf 132506252353737) (lf 16712114405)) (node (node (lf 1187979) (lf 102265856147496) (lf 1187979) (lf 1187979)) (node (lf 1107986675685277862) (lf 114360215797796) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16711885001) (lf 3375377)) (node (node (lf 12282175639) (lf 136351925076026) (lf 12282175639) (lf 12282175639)) (node (lf 4362575921) (lf 1153018272636338212) (lf 4362575921) (lf 4362575921)) (lf 15906676933) (lf 3457393)) (node (node (lf 1035927981128999074) (lf 1004396184921784334) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893214411) (lf 8560226095687728234544) (lf 13893214411) (lf 13893214411)) (lf 15906726061) (lf 8264852992934283558928))) (node (node (node (lf 1613957) (lf 6715371534432717832222) (lf 1613957) (lf 1613957)) (node (lf 61026049810447) (lf 8707610875103090622472) (lf 61026049810447) (lf 61026049810447)) (lf 102762089264516544363790356) (lf 13872496543863466033208)) (node (node (lf 87420906365067) (lf 8855337967672552390696) (lf 87420906365067) (lf 87420906365067)) (node (lf 11511308769138242404392) (lf 17181261866) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 1728667) (lf 3211559)) (node (node (lf 972861642219094152) (lf 131955086458956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 8707908128071660404772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3441023)) (node (node (lf 57727649128485) (lf 1826876) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806735) (lf 1153035866164822072) (lf 61028331806735) (lf 61028331806735)) (lf 132507192090831) (lf 927820693310390288))) (node (node (node (lf 7305658333200028598407) (lf 112160789856286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416572945) (lf 8707691939896383438856) (lf 35737416572945) (lf 35737416572945)) (lf 974871) (lf 9445854496202495295672)) (node (node (lf 44533509398543) (lf 13422362670) (lf 44533509398543) (lf 44533509398543)) (node (lf 1116998273120665752) (lf 15570108476) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 193520556769360) (lf 3293511)) (node (node (lf 1261716) (lf 9150485882748046737466) (lf 1261716) (lf 1261716)) (node (lf 15503843527) (lf 8560081977201117233194) (lf 15503843527) (lf 15503843527)) (lf 128108608430249) (lf 107214597963822)) (node (node (lf 128104984289445) (lf 1044957720103157796) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523156041) (lf 8707908145663846449220) (lf 44535523156041) (lf 44535523156041)) (lf 62129722499121) (lf 7527172381168909221904))) (node (node (node (lf 92919001391241) (lf 7822284265248361283614) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816619585683) (lf 9529950222) (lf 102816619585683) (lf 102816619585683)) (lf 9076798002143725928598) (lf 17249018097)) (node (node (lf 12013723795) (lf 1080980466318344238) (lf 12013723795) (lf 12013723795)) (node (lf 4362526767) (lf 17181818990) (lf 4362526767) (lf 4362526767)) (lf 1925315) (lf 3391835)) (node (node (lf 10773348923201055662114) (lf 8855365006862502707272) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128106595147913) (lf 1153029268155433002) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 16644333688)) (node (node (lf 1053936882281627786) (lf 1044957721445335096) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 62128917192777) (lf 141303419314385) (lf 6715326495137909162008))))) (node (node (node (node (node (lf 90119) (lf 9150296712871999160344) (lf 90119) (lf 90119)) (node (lf 33538393350187) (lf 1071979320820219984) (lf 33538393350187) (lf 33538393350187)) (lf 123709085573325) (lf 9445818463007429755056)) (node (node (lf 7379454313395251101828) (lf 9150503881753393463326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1089973376418857106) (lf 765690006005432334) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6510288921) (lf 17248821441)) (node (node (lf 14295408787) (lf 113261912113206) (lf 14295408787) (lf 14295408787)) (node (lf 3959873567) (lf 8560036937906308562980) (lf 3959873567) (lf 3959873567)) (lf 7852597349) (lf 3473761)) (node (node (lf 8412490009117514285188) (lf 8855392031758801862734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 8781713122063677227050) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819) (lf 1080980469741125716))) (node (node (node (lf 2483101701) (lf 7084369463003828371480) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 6272631650169745866760) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8855378520966094717072) (lf 991351)) (node (node (lf 1679505) (lf 131952670539816) (lf 1679505) (lf 1679505)) (node (lf 1515577) (lf 129753513033766) (lf 1515577) (lf 1515577)) (lf 680011) (lf 3490073)) (node (node (lf 12282159239) (lf 123158187999296) (lf 12282159239) (lf 12282159239)) (node (lf 140750441873584) (lf 8781478931584518651940) (lf 140750441873584) (lf 140750441873584)) (lf 1892455) (lf 3408249)) (node (node (lf 31338833174565) (lf 14161313828) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1153049059767681072) (lf 1679437) (lf 1679437)) (lf 16175177901) (lf 7084306408210998558736))) (node (node (node (lf 2617319431) (lf 94568603549726) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 8560054936911655288840) (lf 1450033) (lf 1450033)) (lf 134704470204565) (lf 141303956283625)) (node (node (lf 113810124955787) (lf 819749693805674540) (lf 113810124955787) (lf 113810124955787)) (node (lf 136901614297257) (lf 129754184122416) (lf 136901614297257) (lf 136901614297257)) (lf 6510321749) (lf 3309867)) (node (node (lf 3959676955) (lf 136353669906516) (lf 3959676955) (lf 3959676955)) (node (lf 125907571875973) (lf 6789194543922755797030) (lf 125907571875973) (lf 125907571875973)) (lf 66528037642313) (lf 878307490117713936)) (node (node (lf 57728186064937) (lf 15839420524) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967755) (lf 140750642249788) (lf 131405666967755) (lf 131405666967755)) (lf 131957436268750) (lf 112159850332176))) (node (node (node (lf 40134926016521) (lf 136350046027806) (lf 40134926016521) (lf 40134926016521)) (node (lf 132503030833321) (lf 1062924286098374664) (lf 132503030833321) (lf 132503030833321)) (lf 2023641) (lf 16846315707)) (node (node (lf 9731956873) (lf 16107044910) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487979) (lf 17181474884) (lf 33539064487979) (lf 33539064487979)) (lf 1153045214564909264) (lf 3359055)) (node (node (lf 122056462254222) (lf 9150539925943575281722) (lf 122056462254222) (lf 122056462254222)) (node (lf 57729259986953) (lf 8707691958588081111082) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803241) (lf 13087719478)) (node (node (lf 8560081976655523119240) (lf 1004417077253636134) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843434569) (lf 1153052360450097232) (lf 62127843434569) (lf 62127843434569)) (lf 132507192107217) (lf 7600977371862391160848)))) (node (node (node (node (lf 1335429) (lf 8855193843688383250456) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 639585917903945736) (lf 59927477723179) (lf 59927477723179)) (lf 114912858284177) (lf 16846315699)) (node (node (lf 1171595) (lf 94569274638376) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 9932603412) (lf 101717107957927) (lf 101717107957927)) (lf 15101272277) (lf 141303419248833)) (node (node (lf 954846693886673028) (lf 136351656640566) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 483359) (lf 7231889378995314442276) (lf 483359) (lf 483359)) (lf 7852564517) (lf 3178857)) (node (node (lf 88859811120682653817520134) (lf 1004399483054063624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 8560118009296671146032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9224444023324234301610) (lf 6198817656675055681552))) (node (node (node (lf 4630814725) (lf 9150449835259330035736) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 7231862342004387381256) (lf 7449485359) (lf 7449485359)) (lf 1745107) (lf 16712130743)) (node (node (lf 918828891648376964) (lf 7379535391378320605224) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 66524279136297) (lf 101166478721066) (lf 66524279136297) (lf 66524279136297)) (lf 614427) (lf 3473695)) (node (node (lf 31337759285257) (lf 116561655005256) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 1071946878650122276) (lf 565315) (lf 565315)) (lf 7449927719) (lf 3506553)) (node (node (lf 26940786663433) (lf 14161412144) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480331) (lf 1153052358302613552) (lf 15906480331) (lf 15906480331)) (lf 8855504637150434525356) (lf 8264898028930557345808))) (node (node (node (lf 11208302727) (lf 918821190502826014) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688721) (lf 792708305234821128) (lf 62125695688721) (lf 62125695688721)) (lf 1098995421161226388) (lf 141303956185273)) (node (node (lf 927820697673220230) (lf 131952938975276) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136902151184537) (lf 11945869362) (lf 136902151184537) (lf 136902151184537)) (lf 1827023) (lf 3350935)) (node (node (lf 1532059) (lf 7084387493895012302902) (lf 1532059) (lf 1532059)) (node (lf 8412670170696942895236) (lf 828753594928267302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807456308923179341512744) (lf 1080953530968047640)) (node (node (lf 97318121824421) (lf 2097375) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813078204559) (lf 140751447654460) (lf 113813078204559) (lf 113813078204559)) (lf 62129856946257) (lf 131951059927056))) (node (node (node (lf 92918464454791) (lf 7084387480700872769566) (lf 92918464454791) (lf 92918464454791)) (node (lf 132504104607913) (lf 8707745983091911983112) (lf 132504104607913) (lf 132504104607913)) (lf 1728663) (lf 16846332141)) (node (node (lf 11879456905) (lf 900819985864507438) (lf 11879456905) (lf 11879456905)) (node (lf 137451504287898) (lf 17181573200) (lf 137451504287898) (lf 137451504287898)) (lf 1876163) (lf 3244369)) (node (node (lf 319523) (lf 7822347334334842257472) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 1044928579018129450) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052579048063144) (lf 13423108168)) (node (node (lf 32438747504683) (lf 116010288382000) (lf 32438747504683) (lf 32438747504683)) (lf 62127843434513) (lf 132507191877809) (lf 8855364976076177129488)))) (node (node (node (node (lf 1335431) (lf 1080947480969199640) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 101164197019656) (lf 59927477723173) (lf 59927477723173)) (lf 123709085556937) (lf 1675405039932047444)) (node (node (lf 11476787339) (lf 927833887449923624) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 93469494558756) (lf 135802102669479) (lf 135802102669479)) (lf 15101272265) (lf 3293449)) (node (node (lf 10268893331) (lf 116560715481146) (lf 10268893331) (lf 10268893331)) (node (lf 385055) (lf 6789194542823244169252) (lf 385055) (lf 385055)) (lf 15638241477) (lf 3162479)) (node (node (lf 127004935774343) (lf 140752454746120) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443753096) (lf 1044931877553012784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057873101) (lf 7084261372214724771856))) (node (node (node (lf 13221568645) (lf 8855392002071987912728) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 6494001586253917896712) (lf 61026049810471) (lf 61026049810471)) (lf 1744981) (lf 2039929)) (node (node (lf 43433863553039) (lf 9150422822457658785832) (lf 43433863553039) (lf 43433863553039)) (node (lf 66524816023577) (lf 127554758180906) (lf 66524816023577) (lf 66524816023577)) (lf 1826971) (lf 3260709)) (node (node (lf 101715094462613) (lf 113263388508236) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 8707745998485074772004) (lf 1663171) (lf 1663171)) (lf 15638257831) (lf 3416479)) (node (node (lf 57727112241161) (lf 14161477688) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480325) (lf 8560226100085774745656) (lf 15906480325) (lf 15906480325)) (lf 62129856700463) (lf 819734300642885648))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605713) (lf 1153018270757289992) (lf 35737416605713) (lf 35737416605713)) (lf 679959) (lf 9445854497302812229816)) (node (node (lf 1187857) (lf 12214255662) (lf 1187857) (lf 1187857)) (node (lf 1116998273120780440) (lf 17181376568) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1585320401323098192) (lf 3227973)) (node (node (lf 12550627475) (lf 9150422830154240180278) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 882796790993616934) (lf 13893181639) (lf 13893181639)) (lf 132506789404841) (lf 13087522846)) (node (node (lf 128104984289447) (lf 116009483075620) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125265038) (lf 1099008059235991612) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856716849) (lf 7822257235954015617040))) (node (node (node (lf 110512261111943) (lf 8855274911780210950174) (lf 110512261111943) (lf 110512261111943)) (node (lf 1080961228892078224) (lf 1153049057083326472) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 2023623) (lf 16779215084)) (node (node (lf 10134659219) (lf 927847081589604398) (lf 10134659219) (lf 10134659219)) (node (lf 1423172670715281452) (lf 130857722298476) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 1892547) (lf 3408215)) (node (node (lf 1400995) (lf 8265060189303468556360) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 7674728333653995716650) (lf 114912455614661) (lf 114912455614661)) (lf 1925227) (lf 15033720928)) (node (node (lf 129205167038635) (lf 1062965522348212272) (lf 129205167038635) (lf 129205167038635)) (lf 62128917192781) (lf 141303419347153) (lf 6198817661073102192664)))) (node (node (node (node (lf 1597579) (lf 116558433779736) (lf 1597579) (lf 1597579)) (node (lf 15906218155) (lf 129751499767816) (lf 15906218155) (lf 15906218155)) (lf 123709085524113) (lf 16712114389)) (node (node (lf 1417355) (lf 105564391079976) (lf 1417355) (lf 1417355)) (node (lf 1107986675685277846) (lf 129753378816036) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 14564270233) (lf 3457297)) (node (node (lf 10671546515) (lf 109964048269376) (lf 10671546515) (lf 10671546515)) (node (lf 4362543153) (lf 828752495416639524) (lf 4362543153) (lf 4362543153)) (lf 15906676901) (lf 3482023)) (node (node (lf 1035920284480454790) (lf 1004399483456716814) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772278987) (lf 8707800048277673082928) (lf 15772278987) (lf 15772278987)) (lf 16175177957) (lf 8855148803294062952464))) (node (node (node (lf 11074183301) (lf 6862945487022662680606) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 1153012773199069192) (lf 3154436111) (lf 3154436111)) (lf 102762974726248130400632852) (lf 13872496543862660726840)) (node (node (lf 113809185431691) (lf 8265060171711282511912) (lf 113809185431691) (lf 113809185431691)) (node (lf 106115288719529) (lf 101166881374256) (lf 106115288719529) (lf 106115288719529)) (lf 2056395) (lf 3260711)) (node (node (lf 972878684850667668) (lf 136353133035596) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115941660810297348) (lf 8781695104366632828964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3473791)) (node (node (lf 31338833158153) (lf 14161576004) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920481182758551622) (lf 8707908139066776682552) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132507192058063) (lf 100065222246416))) (node (node (node (lf 1122313) (lf 113260301500446) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 1153022668803866632) (lf 62126769446953) (lf 62126769446953)) (lf 12618104419557378146326) (lf 1007675)) (node (node (lf 44533509398537) (lf 13690830894) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 15838576700) (lf 1531963) (lf 1531963)) (lf 1153045214564909264) (lf 3408201)) (node (node (lf 1302559) (lf 8265060181606887161914) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 9002803834970951778346) (lf 13893165191) (lf 13893165191)) (lf 136905372803301) (lf 123156241842222)) (node (node (lf 128105521160357) (lf 1062965521542905892) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412365) (lf 1153049061109858372) (lf 53331750412365) (lf 53331750412365)) (lf 62129454063665) (lf 7600959357463881646096))) (node (node (node (lf 110511187435657) (lf 8265006123018195828766) (lf 110511187435657) (lf 110511187435657)) (node (lf 133603213631667) (lf 134149948997646) (lf 133603213631667) (lf 133603213631667)) (lf 6510288981) (lf 17249018081)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532535) (lf 6272640672762163413028) (lf 532535) (lf 532535)) (lf 1925283) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 8855446071655795523656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013061) (lf 8560226092389193351210) (lf 119311039013061) (lf 119311039013061)) (lf 16846266603) (lf 16644595832)) (node (node (lf 8633913990596238000266) (lf 116011630624828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 53331750363153) (lf 141303419314353) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 140753059340392) (lf 59926672416811) (lf 59926672416811)) (lf 132505178595533) (lf 16577896691)) (node (node (lf 7379454317793767399558) (lf 9150512888952648220702) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1499191) (lf 882783596854083598) (lf 1499191) (lf 1499191)) (lf 8120901705) (lf 141303956250849)) (node (node (lf 10268876933) (lf 116560447045686) (lf 10268876933) (lf 10268876933)) (node (lf 483383) (lf 8707610890496253411364) (lf 483383) (lf 483383)) (lf 7047258181) (lf 3490145)) (node (node (lf 1026913085091496068) (lf 8855446074954330406990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668971721) (lf 1153051258388316202) (lf 128107668971721) (lf 128107668971721)) (lf 16040943787) (lf 1080980471888609364))) (node (node (node (lf 4630585349) (lf 8855274908481676066840) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 6493992579054663139336) (lf 26941189349415) (lf 26941189349415)) (lf 8855446076609906966672) (lf 8121147447)) (node (node (lf 1417349) (lf 136350717116456) (lf 1417349) (lf 1417349)) (node (lf 35737953558553) (lf 17181229094) (lf 35737953558553) (lf 35737953558553)) (lf 1007699) (lf 3522841)) (node (node (lf 6715326495144419672198) (lf 136352327729216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17181450424) (lf 1153022670682914852) (lf 17181450424) (lf 17181450424)) (lf 7449944167) (lf 3424633)) (node (node (lf 22542605918217) (lf 14966620196) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 8781713125362212110384) (lf 59928820162629) (lf 59928820162629)) (lf 15906676941) (lf 7379454313390888255504))) (node (node (node (lf 2617368583) (lf 10603577374) (lf 2617368583) (lf 2617368583)) (node (lf 26941189365777) (lf 8707628889501600137224) (lf 26941189365777) (lf 26941189365777)) (lf 1098997070630109380) (lf 141303956283577)) (node (node (lf 113810124955783) (lf 837764092583591980) (lf 113810124955783) (lf 113810124955783)) (node (lf 136901614297241) (lf 130853695766576) (lf 136901614297241) (lf 136901614297241)) (lf 6510321741) (lf 3277113)) (node (node (lf 1302683) (lf 131956428636256) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 792724797909237798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642281) (lf 89620398587928)) (node (node (lf 57727649128457) (lf 15839518828) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858300559) (lf 1044949469739221052) (lf 114912858300559) (lf 114912858300559)) (lf 131957436235982) (lf 113259361976336))) (node (node (node (lf 40134926082057) (lf 6863008537417445982238) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766673) (lf 1071931485487333384) (lf 106114751766673) (lf 106114751766673)) (lf 1777815) (lf 16846250171)) (node (node (lf 11879456911) (lf 16643981358) (lf 11879456911) (lf 11879456911)) (node (lf 3959840811) (lf 127557308317776) (lf 3959840811) (lf 3959840811)) (lf 1892581) (lf 3440975)) (node (node (lf 122056462221454) (lf 9150593969139103825978) (lf 122056462221454) (lf 122056462221454)) (node (lf 57729796874309) (lf 1153022671085568042) (lf 57729796874309) (lf 57729796874309)) (lf 132506789159081) (lf 12483584058)) (node (node (lf 8560118005452542083208) (lf 1071979318001647654) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523123217) (lf 8781713156148537688168) (lf 44535523123217) (lf 44535523123217)) (lf 132507192074417) (lf 8265060158517142978576)))) (node (node (node (node (lf 1597573) (lf 8855211858086892765208) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 8781289765007005958152) (lf 33538393350181) (lf 33538393350181)) (lf 132506252353743) (lf 9224480056519836713138)) (node (node (lf 1269899) (lf 11274666024) (lf 1269899) (lf 1269899)) (node (lf 101717107957911) (lf 129752305074196) (lf 101717107957911) (lf 101717107957911)) (lf 14564368585) (lf 1157561459784024256)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (node (lf 3691372575) (lf 7674611236765148987428) (lf 3691372575) (lf 3691372575)) (lf 6778560549) (lf 3211625)) (node (node (lf 88859811120685952352403462) (lf 1004403881100640264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 8707691961886615994416) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613) (lf 711647909048991760))) (node (node (node (lf 1122437) (lf 8855337958876459368472) (lf 1122437) (lf 1122437)) (node (lf 61026184060943) (lf 8560027915313891016712) (lf 61026184060943) (lf 61026184060943)) (lf 1728707) (lf 16577880247)) (node (node (lf 1171471) (lf 7527109343968265453608) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 11408998442) (lf 66524279136281) (lf 66524279136281)) (lf 12765696388744587329562) (lf 3178789)) (node (node (lf 10330573028832560988180) (lf 123158724870216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 581699) (lf 140748494700580) (lf 581699) (lf 581699)) (lf 16040927463) (lf 3539321)) (node (node (lf 57727649128487) (lf 14966718512) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 936849882932019256) (lf 130306155323589) (lf 130306155323589)) (lf 1957999) (lf 8855193839290336739344))) (node (node (node (lf 13355786375) (lf 1008893184392413214) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605737) (lf 7231916385199915925512) (lf 35737416605737) (lf 35737416605737)) (lf 729159) (lf 136904835801273)) (node (node (lf 927828394321764490) (lf 6863008545114027376684) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 136901614182553) (lf 17181327410) (lf 136901614182553) (lf 136901614182553)) (lf 1826975) (lf 3547567)) (node (node (lf 10671579283) (lf 7527109351664846848054) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 8560118003799113007142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751456828358694338600) (lf 1080971123154092056)) (node (node (lf 101716168335525) (lf 950356289404665892) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297862) (lf 1062977062656868412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946225) (lf 136349106503696))) (node (node (node (lf 110510650499207) (lf 7527109338470707314718) (lf 110510650499207) (lf 110510650499207)) (node (lf 132504104607889) (lf 1153029265873731592) (lf 132504104607889) (lf 132504104607889)) (lf 1827015) (lf 17248985325)) (node (node (lf 14026940553) (lf 1008906378532012078) (lf 14026940553) (lf 14026940553)) (node (lf 137451504222362) (lf 129757942218856) (lf 137451504222362) (lf 137451504222362)) (lf 1876131) (lf 3375445)) (node (node (lf 352291) (lf 8265096213702441074752) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 1071950177185005610) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8855486620552901755048) (lf 13423370312)) (node (node (lf 90068884478223274941366282) (lf 950367285326413872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53331750395977) (lf 141303419347177) (lf 8855391997673941401616)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (node (lf 11879686315) (lf 9127297032) (lf 11879686315) (lf 11879686315)) (lf 132506252353741) (lf 16712114419)) (node (node (lf 13624270987) (lf 1080956277062221864) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 96768029491236) (lf 135801968418983) (lf 135801968418983)) (lf 16711950553) (lf 3326217)) (node (node (lf 10671562903) (lf 123157785346106) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 792723698397610020) (lf 1581121) (lf 1581121)) (lf 15638241445) (lf 3285391)) (node (node (lf 127005875298439) (lf 14966439950) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 1098975073886765104) (lf 1663051) (lf 1663051)) (lf 132507057873069) (lf 7379409277394614468624))) (node (node (node (lf 1220741) (lf 756691601904173086) (lf 1220741) (lf 1220741)) (node (lf 3154468879) (lf 747672308961034248) (lf 3154468879) (lf 3154468879)) (lf 64327135043605) (lf 66528440295481)) (node (node (lf 43433863667727) (lf 8265006128515753967656) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279021593) (lf 129753781469226) (lf 66524279021593) (lf 66524279021593)) (lf 1728715) (lf 3326245)) (node (node (lf 101715094446217) (lf 116561923440716) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 8560226089090658467876) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 3359103)) (node (node (lf 31339370061861) (lf 14966784056) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062963875027697860) (lf 8707800052675719594040) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7449731119) (lf 837748699420803088))) (node (node (node (lf 11208417415) (lf 105563719991326) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 828737102253850632) (lf 62126769446957) (lf 62126769446957)) (lf 974919) (lf 9187586568371679461560)) (node (node (lf 26939175854089) (lf 12482723886) (lf 26939175854089) (lf 26939175854089)) (node (lf 1116994424628641944) (lf 13153894460) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 193520556802136) (lf 3293509)) (node (node (lf 12550627467) (lf 7527136375461634375738) (lf 12550627467) (lf 12550627467)) (node (lf 15503794375) (lf 1153049059096592422) (lf 15503794375) (lf 15503794375)) (lf 136904835915977) (lf 1335342)) (node (node (lf 101716705222821) (lf 950367284521107492) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092016033906830) (lf 140753326932028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695761) (lf 7600923328666862616592))) (node (node (node (lf 84122371432581) (lf 9150422816960100646942) (lf 84122371432581) (lf 84122371432581)) (node (lf 1080969475564863632) (lf 90169483231246) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1630359) (lf 17181868268)) (node (node (lf 12013707411) (lf 1080969471201902638) (lf 12013707411) (lf 12013707411)) (node (lf 173727132655660) (lf 134156257230956) (lf 173727132655660) (lf 173727132655660)) (lf 1892515) (lf 3424599)) (node (node (lf 1466531) (lf 8855355999663247949896) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 8560172049193664806954) (lf 110514274869385) (lf 110514274869385)) (lf 7449976939) (lf 16107462768)) (node (node (lf 837764100167843978) (lf 1071979318672736304) (lf 837764100167843978) (lf 837764100167843978)) (lf 53331750395921) (lf 141303419347121) (lf 711652307095502872)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 134149546344456) (lf 11879686309) (lf 11879686309)) (lf 132505178546321) (lf 16443547861)) (node (node (lf 1679499) (lf 109962437656616) (lf 1679499) (lf 1679499)) (node (lf 9076626847213796245654) (lf 17181212708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16711884953) (lf 3522833)) (node (node (lf 12282159251) (lf 112163071557696) (lf 12282159251) (lf 12282159251)) (node (lf 35738222010417) (lf 7674674287159932289060) (lf 35738222010417) (lf 35738222010417)) (lf 16443547845) (lf 3506545)) (node (node (lf 1035927981061849222) (lf 1071979316391034894) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197963) (lf 8781587024572645507120) (lf 13893197963) (lf 13893197963)) (lf 132507057823949) (lf 9150296708473952649232))) (node (node (node (lf 13221666949) (lf 7379454321087469649950) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 765686707470549000) (lf 7449468967) (lf 7449468967)) (lf 134704738771141) (lf 136905775554745)) (node (node (lf 87420906365063) (lf 8855355982071061905448) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115288719513) (lf 11811651632) (lf 106115288719513) (lf 106115288719513)) (lf 1663131) (lf 3326247)) (node (node (lf 7969822186296669536392) (lf 123159127523406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747322053) (lf 1153049058962374692) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3506559)) (node (node (lf 57728185999397) (lf 14161674320) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322785372643846045710) (lf 1153049060304551992) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1080995317913796814) (lf 102264245534736))) (node (node (node (lf 13745036271623) (lf 116558836432926) (lf 13745036271623) (lf 13745036271623)) (node (lf 62125695639569) (lf 882780298319200264) (lf 62125695639569) (lf 62125695639569)) (lf 1777875) (lf 2056435)) (node (node (lf 1225023082331250702) (lf 13825065006) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 4094124083) (lf 15972810812) (lf 4094124083) (lf 4094124083)) (lf 123709958062288) (lf 3424585)) (node (node (lf 1288046537603203086) (lf 8855355991966666555450) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 15503777927) (lf 1153018273038991402) (lf 15503777927) (lf 15503777927)) (lf 132506789388489) (lf 131954482479150)) (node (node (lf 101716705222793) (lf 140751649669156) (lf 101716705222793) (lf 101716705222793)) (node (lf 62127843434573) (lf 8707908152260916215888) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488242360368) (lf 8265042144118633463824))) (node (node (node (lf 110512261177481) (lf 8855337962174994251806) (lf 110512261177481) (lf 110512261177481)) (node (lf 837769598262853778) (lf 17181032462) (lf 837769598262853778) (lf 837769598262853778)) (lf 5973385289) (lf 17249018049)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 532527) (lf 6494001601647080685604) (lf 532527) (lf 532527)) (lf 8929278100447367282850) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 8265069198701746569292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 8707800044979138199594) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091) (lf 1008906383028650038)) (node (node (lf 1053944578863022218) (lf 122609505796156) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 62127843385361) (lf 132506789224625) (lf 7084261376612771282968))))) (node (node (node (node (node (lf 1138821) (lf 6862945483724127797272) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 140753059438696) (lf 33538124898341) (lf 33538124898341)) (lf 123709085573321) (lf 16443662515)) (node (node (lf 7379454317793767399556) (lf 9150593953745941037086) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825655847) (lf 140747018305550) (lf 3825655847) (lf 3825655847)) (lf 5973286937) (lf 141303956250817)) (node (node (lf 14295441557) (lf 123157516910646) (lf 14295441557) (lf 14295441557)) (node (lf 3959808031) (lf 1153012775078117412) (lf 3959808031) (lf 3959808031)) (lf 7047258149) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 1004392885984198664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 828759092486406192) (lf 128107132035209) (lf 128107132035209)) (lf 16846250155) (lf 83572547584016))) (node (node (node (lf 2483200005) (lf 9150422813661565763608) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060971) (lf 6789140484234552836104) (lf 61026184060971) (lf 61026184060971)) (lf 8855446076609772716176) (lf 16712130803)) (node (node (lf 1679493) (lf 6863008542915004121128) (lf 1679493) (lf 1679493)) (node (lf 66524816023607) (lf 96768432144426) (lf 66524816023607) (lf 66524816023607)) (lf 679963) (lf 3359007)) (node (node (lf 1253401) (lf 112163608428616) (lf 1253401) (lf 1253401)) (node (lf 17181450416) (lf 936838887815741476) (lf 17181450416) (lf 17181450416)) (lf 7047274567) (lf 3449251)) (node (node (lf 57727112241189) (lf 14161362986) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493458500) (lf 9003074054247129382960) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 15906676909) (lf 7527028265980833103888))) (node (node (node (lf 9597689991) (lf 837756396002197534) (lf 9597689991) (lf 9597689991)) (node (lf 26941189333009) (lf 8781415865796572561416) (lf 26941189333009) (lf 26941189333009)) (lf 972894631594852500) (lf 136905641238713)) (node (node (lf 711647915559436422) (lf 100067101294636) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106115288604825) (lf 134152230699056) (lf 106115288604825) (lf 106115288604825)) (lf 6241820749) (lf 3195197)) (node (node (lf 1269907) (lf 136354475212896) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 8560081975002093977638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129453998121) (lf 10939990040)) (node (node (lf 57728185999369) (lf 15973638254) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858267791) (lf 1062963868517138492) (lf 114912858267791) (lf 114912858267791)) (lf 1974385) (lf 116557896908816))) (node (node (node (lf 79791760605869319544422404) (lf 7084369466302363254814) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132504104607917) (lf 140746615652360) (lf 132504104607917) (lf 132504104607917)) (lf 1728711) (lf 17249034485)) (node (node (lf 114908697059465) (lf 837769590141796398) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816283967642) (lf 129756331606096) (lf 102816283967642) (lf 102816283967642)) (lf 1925349) (lf 3457359)) (node (node (lf 999886538786652302) (lf 9150666026733141884986) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120437257) (lf 882798990016872490) (lf 44535120437257) (lf 44535120437257)) (lf 136904835670185) (lf 13087752250)) (node (node (lf 8560118009301034123400) (lf 1004417077522071594) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 62128917192783) (lf 141303419363537) (lf 8855355968876922372112)))) (node (node (node (node (lf 1138823) (lf 10200924184) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 90169080578056) (lf 59926672416805) (lf 59926672416805)) (lf 123709085573265) (lf 2007157)) (node (node (lf 1400971) (lf 819747494782418984) (lf 1400971) (lf 1400971)) (node (lf 135802102669491) (lf 17181081620) (lf 135802102669491) (lf 135802102669491)) (lf 16711885013) (lf 3514795)) (node (node (lf 2080579607) (lf 109963645616186) (lf 2080579607) (lf 2080579607)) (node (lf 450607) (lf 8560054952304818077732) (lf 450607) (lf 450607)) (lf 15906709733) (lf 3309929)) (node (node (lf 100616656707719) (lf 1044957718224109576) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 1153022671488221232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722466349) (lf 86871082516496))) (node (node (node (lf 10000343173) (lf 9150485864056349065240) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 8707601867903835865096) (lf 3154468903) (lf 3154468903)) (lf 1990867) (lf 16577781943)) (node (node (lf 25840603766799) (lf 7822257249148155150376) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953443865) (lf 107763548586026) (lf 35737953443865) (lf 35737953443865)) (lf 1827019) (lf 3195173)) (node (node (lf 84628054252196339615170568) (lf 131954818023496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1614019) (lf 7674728330355460833316) (lf 1614019) (lf 1614019)) (lf 16577798375) (lf 3187075)) (node (node (lf 31338833174537) (lf 14161428530) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432133) (lf 1044936275599523896) (lf 14027432133) (lf 14027432133)) (lf 7584211023) (lf 8855211853688846254096))) (node (node (node (lf 10134610055) (lf 1116979577059917854) (lf 10134610055) (lf 10134610055)) (node (lf 26941055115281) (lf 8560081958509419560968) (lf 26941055115281) (lf 26941055115281)) (lf 974937) (lf 9445854497302812360920)) (node (node (lf 927828394321764486) (lf 8855337969871575646252) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 864792845495894168) (lf 12348522552) (lf 864792845495894168) (lf 864792845495894168)) (lf 1843297) (lf 3178821)) (node (node (lf 10671579275) (lf 7822257256844736544822) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 8707691956389057855526) (lf 5302198343) (lf 5302198343)) (lf 136905372803303) (lf 107212987285534)) (node (node (lf 101716705222823) (lf 1004399484933111844) (lf 101716705222823) (lf 101716705222823)) (node (lf 8191291231262545068174) (lf 140753058463804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856913489) (lf 6863008529720864587792))) (node (node (node (lf 92919001325703) (lf 7600896314765679738910) (lf 92919001325703) (lf 92919001325703)) (node (lf 864788446778294416) (lf 8707800026287440527368) (lf 864788446778294416) (lf 864788446778294416)) (lf 2023647) (lf 17181917428)) (node (node (lf 14027202705) (lf 864793387331960878) (lf 14027202705) (lf 14027202705)) (node (lf 1126002723126591642) (lf 130857453863016) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1925351) (lf 3391829)) (node (node (lf 1351843) (lf 9150593972437638709312) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 1098971775351881770) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150666052579047833768) (lf 13691543628)) (node (node (lf 90068884532267569981440010) (lf 1044951123838697520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 62127843418185) (lf 132507057856721) (lf 8855446040869469945872)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (node (lf 11611234469) (lf 107761266884616) (lf 11611234469) (lf 11611234469)) (lf 123709085556881) (lf 16443662549)) (node (node (lf 13624500363) (lf 100066832859176) (lf 13624500363) (lf 13624500363)) (node (lf 828762948696850582) (lf 11006345252) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101272217) (lf 3293455)) (node (node (lf 10268893319) (lf 131953878499386) (lf 10268893319) (lf 10268893319)) (node (lf 4362575929) (lf 8560081973902582349860) (lf 4362575929) (lf 4362575929)) (lf 16443613413) (lf 3342703)) (node (node (lf 819747502366670982) (lf 1004393985898496014) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 140749300006960) (lf 5302231115) (lf 5302231115)) (lf 15906726093) (lf 7526983229984559317008))) (node (node (node (lf 1351813) (lf 92369580261406) (lf 1351813) (lf 1351813)) (node (lf 7449468971) (lf 8560036922513145774088) (lf 7449468971) (lf 7449468971)) (lf 102762974726248130400632900) (lf 66528306077753)) (node (node (lf 81605370723237347941498886) (lf 8855301938875533361192) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11511056563710617518104) (lf 134151828045866) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 2056403) (lf 3162407)) (node (node (lf 828746454143238280) (lf 123158993305676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 8707800041680603316260) (lf 46734412161093) (lf 46734412161093)) (lf 16040911047) (lf 3383707)) (node (node (lf 26940786647049) (lf 1728572) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9002947957855609290808) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422) (lf 864770297587679248))) (node (node (node (lf 13356032135) (lf 109961766567966) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672337) (lf 8560117987306438590472) (lf 62125695672337) (lf 62125695672337)) (lf 581655) (lf 9445854497302006923448)) (node (node (lf 44531361898505) (lf 12885426222) (lf 44531361898505) (lf 44531361898505)) (node (lf 9150449853405433495704) (lf 13959299132) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 193520556802128) (lf 3342661)) (node (node (lf 1269909) (lf 8855337977568157040698) (lf 1269909) (lf 1269909)) (node (lf 13490512007) (lf 6789194546121779052586) (lf 13490512007) (lf 13490512007)) (lf 136904835915945) (lf 1597486)) (node (node (lf 97318121808009) (lf 1004417077119418404) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 8707800059272789360708) (lf 1712209) (lf 1712209)) (lf 62129722695729) (lf 8855301925681393827856))) (node (node (node (lf 110511187370117) (lf 7600923336363444011038) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080969475564830864) (lf 96766553096206) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 2023575) (lf 210014909153390)) (node (node (lf 10403111059) (lf 1080973869248479278) (lf 10403111059) (lf 10403111059)) (node (lf 532539) (lf 17181802604) (lf 532539) (lf 532539)) (lf 1990891) (lf 3359067)) (node (node (lf 10773096719422698307588) (lf 8265069196502723313736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035271) (lf 8707746001783609655338) (lf 128107132035271) (lf 128107132035271)) (lf 7449960491) (lf 16107724912)) (node (node (lf 1053944578930204834) (lf 1098994319367241776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 62127843418129) (lf 132507057660081) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 17180983304) (lf 15906250925) (lf 15906250925)) (lf 132506252353681) (lf 1117027414004498644)) (node (node (lf 1187973) (lf 112161460944936) (lf 1187973) (lf 1187973)) (node (lf 1107986675685179542) (lf 93469628776486) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 761939) (lf 3375385)) (node (node (lf 10671546503) (lf 113262583201856) (lf 10671546503) (lf 10671546503)) (node (lf 141300197695665) (lf 8560118002699601379364) (lf 141300197695665) (lf 141300197695665)) (lf 16443547813) (lf 3277173)) (node (node (lf 1384489) (lf 950356288330924052) (lf 1384489) (lf 1384489)) (node (lf 15772246155) (lf 8707908134668730171440) (lf 15772246155) (lf 15772246155)) (lf 132507057823917) (lf 6715371526736136437776))) (node (node (node (lf 13221798021) (lf 8855193846986918133790) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 7231889363602151653384) (lf 61026049777679) (lf 61026049777679)) (lf 119311307415701) (lf 141303956300009)) (node (node (lf 113809185431687) (lf 8855364989270316662824) (lf 113809185431687) (lf 113809185431687)) (node (lf 136902151184567) (lf 114361021104176) (lf 136902151184567) (lf 136902151184567)) (lf 2056347) (lf 3424553)) (node (node (lf 972878684850667656) (lf 136353267253326) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125908377215173) (lf 8781713118765142343716) (lf 125908377215173) (lf 125908377215173)) (lf 9076870068535266164902) (lf 10939924496)) (node (node (lf 57727112224777) (lf 14966980688) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920481182758551566) (lf 936856480001851452) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 131957436268774) (lf 105562780467216))) (node (node (node (lf 22541666230281) (lf 123155906297886) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446929) (lf 936823494652952584) (lf 62126769446929) (lf 62126769446929)) (lf 1827033) (lf 2056427)) (node (node (lf 10035389090457605750792) (lf 14227767342) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4094124075) (lf 16375513148) (lf 4094124075) (lf 4094124075)) (lf 140752589668568) (lf 3457353)) (node (node (lf 999886538786652302) (lf 9150503897146556252218) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 828755793951522858) (lf 1646665) (lf 1646665)) (lf 136904835899561) (lf 136350381572142)) (node (node (lf 128105521225897) (lf 140752454975524) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535523155985) (lf 8781695128555888640080) (lf 44535523155985) (lf 44535523155985)) (lf 132507192107241) (lf 8855337954478412857360))) (node (node (node (lf 6198790635083801870468) (lf 9150485867354883948574) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1089973376620322978) (lf 6789140487533087719438) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6510288969) (lf 17248952545)) (node (node (lf 10268876947) (lf 109963377180726) (lf 10268876947) (lf 10268876947)) (node (lf 532511) (lf 6789149506826970382372) (lf 532511) (lf 532511)) (lf 1876069) (lf 3408225)) (node (node (lf 774711505958748292) (lf 8855365009061525962828) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912455598217) (lf 8707908131370195288106) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059) (lf 954868685058244672)) (node (node (lf 1417261) (lf 129756532932668) (lf 1417261) (lf 1417261)) (lf 62128917192721) (lf 141303419117745) (lf 7379409281792660979736))))))
set_option maxRecDepth 524288 in
private def p17101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13720cdc171033506660b88198832f05c40cb444b8856112a223c42b088d0e8619983a0868f0cbc1a34349865e0d221e7c4cb079d138e26484e283fb05cc0fe41f782e607da0fdc17303f507e60b981f887a3132c1e843cd89960f321e9c4cb07a50f5626583d4850705d4141428182ea0a0213fc17504fd2fa60ba8be8980b04646024165899a05920b0c4cd02c1058e266816299b3124c66c46c982e61b22605c493181530062668c0099e7027c04c8cf180423204677c11302712fd62668bf499db0d5423c4ceb82ba12ac1de4ce986a6102c1c84ce78022042a672c11109a3120c0988c9f09a1338e2418bf70d4b1a943844ce1805a01fa66fc4f10ad53196215861d18c933760ac81090206336e04c802086f30de423c49f7886a27da66cc4c90826137236dc25d0bb902f61a78c1306da1b6c37040b9817202f40104cd7871a0e2c28885310ad5335607e8c9699a7197c32e84fc99a312fc33946dd8e4e1b72667c59b0b2213f226fc4c90cfe137a666cc6f0c75107e264841e9997189431d4439885210e2222c445192a0cfc2d54449891e1122506c17314193326087812c998f017c0984cc5838e28c2661c1370272046416847af88ea04e2366c56f15e11a76366869c8dc71cdc371425984b609643d74c3782e630da660c67f083111262158448992b10ac64a4c69885631a238cc71b0e3132fe314854f0c9d319619f84448893186c224429989120a62391c7230c71059e266812102a2059a14cc12d18ca18e214bc29708ee0a6265ec1070232124409d4c83899a320a65dc07b18311c8e60a872280eb01d40348020985f10ac6174cb9805a02aa65bc4cd022a2fd265ac08b00411bc639b86f108b5136e30786388833132420c849309b5321e643812c99671cec373c71b0dcd32c60308130883f107c2704caf8d06137a656c4851957150c31d4ca9828a3232653c42f098132965f68020994702646404bfb899a2fea20bc41709b932860968c9f8e021a8639386a0993b18a431384fc9937198433745c18792170264cc3ed09a5325e2158448992b0cf42224c9381fa04b2383c42b08891c16383870484fb03d413e408786ae11e2042c085000a021a648c5410546195a647c49d02753236266812102c131de24e8c7682bf047c0af4c8b8932158432b46898992125434447358e6e1cd2644c5a10ce1321e07e8158990b041c0ac4c8382422fea640c10501fe0082638c4c918e131fe26484de98fb0d4c1c846898d12137a63dc3710ddf1bbc36dc7330db531e6214847b0876305c5fb4c71892a31c263bc119027531d605880de98e7185430c84fc98e319ec26f4c6f8e0a1c1c3954c6d822a2fea353c4c90d4d05ee015817a98d712342234c69867a111a29ec53d0a7611e2633c5850b7d319639586a38e0e1a8a631c50f0ad5318628785aa8d9315fc047821b03f51ac636486b098bf15fc0fb4c2d82ea30b262ec04f08f1316e29685be98b318ac24c85670ca9315e0ba8607050131560ba860b05011b5637d86d498a70eac2604c5186aa0e42627c30b10a9313610a808f03e9312e1ab802098930cac21a833a988f05d40088280984305a428581788e43123423c4659807a3082328c65108c619620a9c15502a60082364c7210d910d3619783b306992fae0b78bea8d4b04c4348c6910d4906160b78515030931160b7818498870cbc1a6471f8e2a1c7a620c051033530fe28f818182de0602616c0f518591ade39786b6987b05bc01f8521030930ee2bd857d098130e6091829e986f15fc0fc4c3582960baa0c3c16f030d30ce197803f0a420d221a5c32f007e14841a54c3182de14540c046c18e5e1b0214ec62b053a119432a4c2f891a1122369c7210da530b63038282948f07540bfc16f02fd060e0b7803f0a42060a506c58503f11a9e24584dc819f1cdc35340cd819a003c06747db8fb6291c50683ef07b21faa3edcc2d141a1f7c1ee87da985b30b44ba83df12f130b61fb83eb12e1291e1fe83f107ca25fa506c7e30fce0f8c3ec4a09808614a40c4487f89fa16ec2d5487d90fa283411a8a4690fb090411b8a088bf317e441e887f0a8a21f236fc71b0dbd210626484930836137241fc85710c6150c430415f817a057a2fcc5f91082150c41f45f98a8e152444445718bf215be2b884e50add30ae2ff8276985306b40d08a2c984f13242018399079d057e0a2815e981b132c6064c258b0e07e25ddcc250bb617645dd4c25971617545c64c238b0216f21c9c6650cc613f20a7c14f00410e361c984610719308619784430a3a0d3260fc16f0a42061a2c0c5830b02130260ec39b098216041ea4c1b828e05240104c19893604fa60bc6ff182b1ccc3774c13872e0e9a608c39d07a91ba60b7817103c91a3e34786e8981f13242038c0d86a60f4a605c4c90826136a604c6610ce5301e1cc83b48b8b16140fe45c38b8a13bc2e14c05858a127409f42e983ea07e40a0c14b0b0e162426041378282119409b42e785d212fc1734c038a4a15dc2db4c01823605340b34bff89de139405180a10b552ff62cc85a709f92fee0a8816097f31224156863897ef11ec26184d497eb05140b047f1898a135c1f983f50fe12fce40f8925054a242a5f8c3ff090613625f7c4c507ea134624184d097db023404884c097d700ec0c34be981ea0a025f3c16902f5) (ReplayFast.packedGroup 6 0x24ec4a48931127e1d962b2848d1a451aae0ba817305ce1d92354c6ab0dce1aa4058834f08b6128c1de4da7891204b26d2c1df1b47122c6574da199fa2fd40a28109196b047c65a816299ab122466a8bf8895312a41dd4cd599aa04b214cc6250531241e48388e09b3f14f40ce4d9d873a0082483c2bb061e241a6cdc57d07413666246839086c30d843784d9789de15a26cac0350072111a05cccfd0171053e60d8cdc817302e467e816502c6047c0a74d81806e36026c9c08b0195364618688e49b1f152c37b86b49b1705440b14d6188ca11d41c741df83be0aec6b081df060a0c4463c88cb10a5361e42c83db10b5358663c88cb1ac1361613483269aff13dc30f484780fa211a21dc623087535ae3408c8899b700dc6c54c5f813e336a0a6c14d18bd33f608d8bf499cf0f242124c278b4619c253dc111021e214248cc11f19f9106e249841b0721241627b85aa919705140ac486981aa29ea423c565083a0e32092c0f3024920fe0028ce68d6300ec27fc51f030d077e16382bb1afe0b2418a819f123224143418caf064e1184231849304c209a413581df03aa073c01a84fe8a7f358418783050622211a27fc91303ea138448c810b0022007400f80c70156309c1d885c30ce214fc66984ff10d2361c46586b10a8620fc47f8303121d1ac65e786b11679232e471891703d6232a48cc1451ad5244e0038017021524166bf82c905762414434c869060a2462434c953061621a2482cd7f0576361415d8d7f01fa0b1c15189051226358647d830b10a1244e2408305102e04446b0812c920b241442e8303122514c61c2837708f114be298852f08f136361f787229b17360433886750cba362628f861e9b0f2e145888b71042605e26c2c85f1b07245418189068d63081c0bc42f5840e08345ae417982f21ac417a4d818a3608840c3443b898610ea6bfc2c71afb052c3308035021603d41754d7b99422fba6bcc4c7087510e619b84389aef18e4637cc6f09a535d63038be89ae70bac61282e69ae310342704d6f843630da6b6c1f309f935ae0b0811b1ad300d4085429982220a6220ac41509c1359e2498c7e9acb0d4c204839098d70d040848c6a9ac7168460347158cde19d425d865d0b421c52343c2bf0c561a1a1dac5a107691c5638a83cc9ac31a843808bf68497092c2d885dc9abf024c01048c1862623026adcd5b0ce9331e15a8cc69abb023c0fc4d5b8be219426acc2bb064709ac1914c8b8e121a7406f46878d0e322a6abc4c309a5355623083cc83930ad42a2825d00be07226a9c4c105da35462c4809703f1353e01b81869a9b188c31c4d4b8ace195a6a4c0b102b9351e02f8ce28e4b017c3924d458dae1ad22b1c5630ca1350e28c83489a7f1be436e845b0c760dbc08682a31a7d350623983909a7f016c09f4d3d86a60f3269dc06f022e04e269cc039068d34de23b813a9a6b0d3c39b471d898611ec1f683370e3902fe05f80209a6718dc5684d3198360562675c34f19d5301e2028c069a5f09ec306455f8abe13f2696c521188534ae23b813e9a531b9c3814d27822e33c2255c5af07820efc22b84ab02b934962bc85aa9a470cf43934c7b897619ca391c337098e31ec21c443b8e4610ea690c039069132ce1dd8cb30ced347e3508d029a3b03140b24d1b811602aa68cc49309b9345e1a780b11a061b741b74d1588ae04c2689c1910c5e14fa688c5670abe0d22686c14b0cc23432675c0b119d5343e37386aa810f013c0434d0d8ce219bc26085170afa16aa685c4a90ced34265f680aa9a0f122c2714d0589fa0e6c2dc83cc8ddf188c33b443786e21bbc21b4d038d521b946754081805a02ac007808099ab183c66a4ccb855a332a65fccbf19a619ba680c111055a04c267fc033068d0476091811c982f125434284e2982b305c21b471d8872305437f84d28d1f1a3c38e4cfd82360082399c4990ace1ccc1c74cfb8a3a0d2267cc399079933de24a84dc99cb141c5f34c798296056262fc11b01f530e628983489853063c61c4c1f98de136260ec70109b1282637e84d890ff19841754737872e0eea399c4730ca91cc601e83488e5f18ac32a472786a60e22392c2a919c91c6e0178033088d1c5e0268478823b047401044458856111238ac57910fd0ba60b982e88e27130c63c47118996307212cc037183d0936126825882f714340bd46fb82e6317a19cc1ab185107b60d98a08831305ac0c4418d82d606320b6c16d03d907be0b681ee86570cac19c433b86560cea0bcc16902f110ee214843a886f10a421b417d82d205f20bbc16902ed1b4639886d08d8f1cc436346af8e621aba34dc71b0d35116e393845a8d7f1c9c35f46f98e4e1c92379c7330de51b8639986e0895b1cdc25646cb8d961c5a37bc6cb0e211b5e36586d686a31bec1a846978df61a5a349c6fb0d251b1638a86c48deb1cbc38944ad8dee12b2379c6f90959116e37a845a8db31bcc22d43518db20d4267ac529031705ac0c540f98c0e03e41468280992b123464a4bf98c4a2fe220bc4c9082d107e33f841e98ef0b1463b427d82ea09f2636c4cd18d931ae2158c6a995f13246574c5985863162620c1711881057e266815e984b05cc6124c11899630422e2c1730b890d1619783448c1b10bc30640fb886203ea0cec171033907d60b981f489c3132427044dd8992)) (q (ReplayFast.packedGroup 6 0x8d44ce4093845208ac0494229933a08a44fa423d85fe0bec17b88648127090411e899b0126278253ec5390335062e021818a9443132c2668a209493034c0664a338996170a4b8c5d10a4a152a022c045047e25c2510c0e3019925e6448830b106925c62958188920f022c06448a388f6355a40bc54b0dee1af2068c5c70b85024e26584cd01260144068477b892e31fa3bcc1b9037e29222e0c5790a72178c2e0473b86fe30ca20bc497082d0f8639d897507c225fa39ec3f30e791dbe1ee83e312e51cf61f383f912e11cee1ed83ed12f11b9e247861b0e0d113e2dd83590799113623f84d887770f9c2d7844d0cee113c22a84d31a520eea226c73b0e7a1b9c38283bb089a134a3b5c1070922111c64b851d013e028c04c834900f6349c09c4765811e07f21c1c0330a260e0c1a44761976a2e242eb8bb28e932bcc56285d715dd1d1e13385be8e83041c223473f8e7e2c7c58181af14591cfe39f81a3037628da39fca57034a2d32396c5190a3a19d238ac8a30a8622721a8c351037206b40e28a2086a30d440df81a714650d461a88a248d3f1a7c5b58b2904022e4a34fc69f04060834587469f962e081c5ac4691979e2e041038b3c8c77177c63146038762109226dc69d0e1113562628334894300dc0bf443f83be0b521d3c06b05a90d8e0f58ab886c331bc31d435183662bf219ac4810a8a333426a429983ae05fa098c51b17d504be28d8180825b122c63f406b858e01ac09887f7057620543a4874703be04b41828816825b33f40a8866105d60bb45fd816318ae024c232811f192e1c1c01e8020824b120426a40b9877e1284269406b9b4a241c241813103be0aec151806b065e02e43b08851093e05143dd876509b21c043508bf5021a321a05ccda5120e04c40ef82c905760a8c05c81250f1e028c09882c90172218c6d28907090601ac15182bb03be04943c7812d0e021be466585410dfe1b8419a8859098a04bc42b869100fa33a442d8d87182504be6d28907017204c442c84c50592218c241806b02220a8c15d81df024a1e3c09687010df2332c35086ff0dc21bf460f833507da0a6407e812f06c61bc425183a6853304c463c876a825b04c46d2890703be028c42c812d098a3264348412d90b2131426983ed07e6361c42b84db10c102e608881df00d60cbc6d2890709060b24151814501721de424f87cd1a46136438086a1190d02e60ef806b053204441978da5120e120c1518cab0e02135405c84c5119603f4084812d06c20d443e1876f0ed90d4664a80a30f810a660a2843f02b102e66d289070a4e01ac24181df09b22fc45f783d707d202e449789270d02168446584430ce902e60ef806b065e0a8c64a833f12721dbc49988cb04d6159434083530886180c2d1871480d73694483813103be0b2415d82a300d602e4092c86306a2214205cc0b903be3694483806b09060aec151876509b21c043508bf508ca043464984468173077c6d2890700d60b2415180b901e311945fa40b98222120c223870701fa183c09682990d42348c60e406b8262077c15d872d088e0424081806b0f761e3c39f8741028a32d45fd83050f7901ae0ef872d0e0e183c22381091b4a241c241813108560b2416382bb04d21a7c3bd80b910a204945fc806b009e1cac078870501460f5c42c8763898a134a05cc471028a0264051832702c6030453e80b909f60e843b14a7d86661d8e33384c08d3f0aec0ef81310d3e1cb4383860f088e04246d2890709060b243bd8bf90e561c145fa876310ae028c423885910c213141f984d28ef71dec3bc88630edb057c0a7472d8262077c164872d0ef61de4431849f0f991cb615d81df0262119434f872d17ea1e3a396c1df08ca3694483813105461a445fa872d02961dae18288528ec7028c42c84c519311cb631281110906056407e80a310b213141f684d30dfe1c0437086f90d42332c097836906c60e9c251845a8d3f1d8c3b08851093e1eea348c48d10ae1dac3b6849f828a057c66e43618c4a0444241869f0d421a44380872d09aa1364665849f06c1240e06280c3004123fe06a8a7c8ecb0f5c1ff83f507f60fa4484890111fe1d9448143518a4e0d4442b452789060fec03084d9193e34021a8c111091a325465588590e022fba196c32d0a4e0d44387854a99ab05c40b781e298d300ec2254c1f90c61894428490b807600fc2234131862204c226dc56500fa3592098cc1f1216056c6d2890703be0b1c15d82a3102a29ec09888ff09b631a448044db898a0a8c24086230616135447d870119361be426d41319b4a241c16382bb102a056c53d8c1f121612046c2890102621c0426c83fb19a904c616382bb102a3694483848105461a84098806101461eea6c2cda5120e0b1c15d881502b629ec60f82a3098a0fb4268806119ab36143dd4c1f9b4a241c48582bb054636441888cd511fe188c60f4cd58576056c1638311102a29ec6d289071216077c1518c6919aa2402634c48d0ec21d8c2408c6901fa369c35087011b520f5c26c4cd5891a056c53d8481098a135438086f90d42369c07e8c970c1e3532655c6f90d42335260fc48107f2307c6554c95891a3254634860f01fa0a626c8c2bb06221a04484490b85920aec6c8890a9b5331ac246833d18d20274081802100e60d5c1c54d2387ae0fd41ff83fb07d2) (ReplayFast.packedGroup 6 0x77c40486cc83bf1a0c0ef83248db3050c1d18363195e1a0c24983450f4a077c6be80850de6371436c46f38c66171c2b78d0f17b61bcc18583370fa11e9634183248f4300fc69643638fa61e820a1c4c9074618cc3d0814306c632bc341845d09260d143ef8833105a0cdc3d28261101a34344098c4d0f5220923efc3a30d06138413385f70ce212fc0ac8035122602aa1b1c3a30c6609b44208269106620b4405856f0d060d146ab41438f4213241d18caf0d061174249834506c61f4c04281430fbe371445c8a1e8fbf1fb43ef8a6d0f59050e27084891ae217dc33a86710c1e12fc330815901fa188c0a182b51b8a35e437947d38d0603bc270436387460d1413582611a1a31343e98957119e0d8c47b47d395c62ae419b896111f207ac46847a983d62de23d2c80b0ade355a3d0c683064d1bce18587d28287043c45781430db30c2c50f80611155050e21487a50f521e841cb834f0286196c37986d8915f0c2c4574dc580be287a536c33700ca29b21a2c72d0689370e34183289b83139c277856a9afb35f463c4dbf870e15ba6dec08b018d36ee07a82829b7318bc3168bfc9b6f13b427d85aa9b6b368c3b6453d832e066402a853c8e370dfc38d83489b67055c2604db18ce6086c1764dad86ae1c82482c4e9120936a61068b4091db0c4c18888ec951b171c5464c3986fa30e26cec57f03f923fe50f88ff159135ee13383289ab3118c232829a99570c2c18887ce982b011c03f4a8d8a8a1c524c1cad1151a04ac50d4945842a02fa4a0c45f098124561ab83908ec70f6c3b1481d8a36061a05fc08f015502ee05d80be8f9707c417643238d020c8a3c2c51f1889112e617844a8f072dc45ae820d16211e063508caa8eef0c2c48a435389960d4c390476d862623823a6c26d0d020c9a3a5c6811ab110ee2ca84fc823f367465b8d9d023e25143bb843b182a232c4a08ca9103a03f4240874d0e961c143b6474d8876232c6d08940887710cc46580fd1b51047e4a2811f0c1e10ec4658c1519522074240874d12821234383832f0edb1dd401a876d0f951d3607e87050e961d344198c6b07111c160888d7a887705142198cfd19dd0e260a28dad17e9047e2408ca90c6610ec40e88cb182a189431c872b0e0a1d8c1eb83f507b61f2c0af80350132047c1c4814f09ea13ec3c080c10b7e303208fc7830f0a260c08f8daf818205926d6c1630116047a60acca9121110ee65488cb01fa207421d472786a61c9a1f6c3ed066e30542694dab87a20f541a9842691731eb403088b8889730cc2254da992821c744974da787ea1d8a6d2c3ed0fbd09ee15e8cbd0296198419082ed05d6023c10a827b131607e433984e70c3d331e2488cc69b3b238c4304d0186ae34026c8c06d0721111624684449b1b2fa462b84e909ee16ac339481d903a0ab448442bb8576361e134832091c70c4c4714d0f8a8615143d2488b8926101c63e43bd849a094c445415d872e02c40ae8d0f0779096e12d8255111535a614182a08213040c084802099df35a40ac4cd589da13d42b48cd4820312440808cee9b0b318c287898e9aff1d042488cfb198d349e2328d269adf1174235813a9a6f118c69b4d65822e01626b0c5ed1b0207a26abc3370a922f6a3d7c4610f5d34a61ab80589a470bfc17b88529a030e441c585131885332e2488cca99d3011c01680828fd30fdc1f983dd0fd11bce21484c70de51c8e1f785430e45337608b80710271332e3a08cc70c3a3482663c107192d32d62738d7e9777124c20384dc8873131c21c411f823e03cc01048098a8a150c404476197761d8221dc481087532ae2448cc6907311f46c6472388fa1c8a11bc839046d22fe18988be87c31cf41f0476f87ce1dba3bcc1bd0ef118ee2448cca853314b431d417b80620a620b4c16902f531360b98c4c888f122c2234c9f892e32ba632c48d18c92ed61e983d106b63672390c42b0e4105460a884cd17690eee32d83ba86330c5c18c8aba87130cbc19884f309d612341c44c99983e19ca649c67d06492f7e245870687130e241c5807d0ad52bbe2658bfa946f2f745cc85cd17bd1d762df83d486a316bc2da875c86730d445778339160606dc51b4c879ac23062637c05f09a1307e25f8158983b19843384bfb866610b45f5c14b176b198426043b5880a0cbc19983b48e8312443a04b81865e0cc403d849b07152bbe1a88a4f162e06945a349f983b230c24f3c98b05dd1c9e05d839d079d157e20487268aaf155c2af49c5800a003c055434d807214641a649ad935a26e410889c493af275c4f3820713f9180e26584c90c0526964dc89c5042626924fac17502e60bba4c5c08f1add07b64d689b9041a26920b5c16b03d9261e4c3898a93e312cc25882ea93d305cc0fd84f90041263623784c908be17d4336898c93b3074414f49a9935226924e8c08f03e926a64d682011351273e4d289c5041e26b24c6c6550d19225644a89d1131a06fc4fc498f89de16aa4c3c987131e06dc4ec49878372261a299c533133b17b4631498b939e262c0df89f0932b02c44ca4987838a261a4cdc5390331266602881968f6f23cc05887b6917f0bfc18888e8912b22540e381bb13b122564c781bd130d224e01780829073132c2d885af112508de26588950b6a22fa115c313061e20e2114c229133209044f44229846e))) (q (q (ReplayFast.packedGroup 6 0x5ee6868a9303fe05ec12c8aae82f73434549817b1bc6060c0cf81d503b22acc28081cb153e14a45088369004a010c5558ddd156e18dc498854d0ca21c2c387867d0d6e1a4c48d8cf5054a019a0c1cde31a1a2a4c0ff818313f22aca0c1cd0d152607fc62e817b1422343454981ff03062abc1b48a8902fe30fc55b843518d224aa6f2c5151a9d05ee0bd8de3954e08445564de1806205fa0bdcd0d152607fc0bd4ddf81de09d26eec1ff0a3e353a6edc6d70d2a019a6ecca931536082c54b4dd789921a326bfc039069230bc6214d4b9a9634361098d0c9a972ad41038ada98c317c46304d338066350a57acaf51a662bb245bcd4b08a335fc45b820308a137564d58201134535fe6a58aa7152608345564d4b9b02317e62f8d4b156a080c56d4d4b842208145564c5f954e2b0c1058abc86df0dbc658415f82be317a376cd7f068d143624c862b0586352a19dc50d067635140b444398dda10e2634c03f18d1309e3408c269ba7246423c413d820e124409e43c1869e0f941e04d1d8c1e302247cc14519091bb637686e311f12dce2b38b72991f1a0c270456d8a5e15b2070c06101c1160e2c183a080eb127404c809f19d601a403a8c810226323a675cd27027d2dce24c8390965f0f242e14a6d86120c4c41d42338a0a33aa001c52b0aee08cc0014a4196e60da452049358c460d82477c369165d22de5538abd040e2a52449c93517d2182c26047d7822e347236dc5450db51e8e00980190195094642b833710b9045608a8164849f012c449424d849a232412788b704ae1e8a127c24f04a21f5a04ac095019523a608b871691cf151c498430394da1302172c8ef10920c0c474428985ca08bc14488e6994b044c6524dd18bfe09d26e7c6850ef5279e4f38c788f9706ec0d78b008e6f00840a987ca886f0cdc21b45b98b7234f222ac6e30e6a1cdc22a8676871300d41c44dcd857a0c824f3c67d0cc2307464d861517d2279a631c62717d1306624b84dc97ab045c0388c1886332f54596820916e10c5e18c8317159d0cae1d28367065517f60ff85aa8803172c1dc84008a6317f4298856e8f730b741728aac8d87348c48646978be2318a326c0d907721ee20bec64d070a15ba0b6c50b004e05f205bc0b70d2e1b0a001c189000605b2658c487196135c63458d70942f0e8c21983371a72285a6e5ca6706d22f0a6e4c01b001a02aa685c019001602aa546c51d1a4124be00880170195136e2d783be83fb088c3398c090cbe07f21b0c48106c1037626d80dc8e2b2a3438a8549125d161e65b8145119633f468544578a0a05ac19586d10d71114654b820115590dbe228845706dd07ee2c381fa9b430b2c19249bf937a26fc26049e78296279a1dfc6e30e6a0efa65ec2bd1979156e314862709fa31cc2ad47d38e6a1b8c2da87d30ced138e24a84e29af32834007819a8ca7127432941ad96262c7c0d68afe9a7f05140b142a7862a0a9c5f944d78b0e07da1d3c4c507ea135a169c3a705a5342e6d08cee877f0f041df84551a1533ae1b4832a83a304fc190804b03a2066a674c14b013a02a46b9443f887e0b4a21cc47d087133760718ce89943126c66e4485890a34fa64ac2ad19291aa61f286a8829f027c0a749f587ca33aa21bc47d086d02f61ec80bc8aab1554327466587d2228a2c9c3990cc227d42d084050cca164c339851d1af111361fd844c89b3328426c4dc7858619526e2c6fd09ad36d600f800d021535ae35881310ce5329e3308d6a926b10c421782808fdb15841c646658cca16e43f648ed802a006c19880c7079d156e2ad86508fdb132c1cc840511da33e23e9c3db0fd91c9e3e988188abb130c49a440b88161c9a2a8c55d0aa122be01b88ae92970c1c4a545518aa213f2603c35919a52f4e1ff84d896df2f4c5b7820517292fe61cc83d08b3b2fe440c459389960e64202844f180e16742c98ca69b230c1c18188d2895702c42554d8d8a960cac368870c866b0ad419a4d798996113c653c4fd0726329a6bbc5510719329623581171949354e1ac84789a57118c6954d35829619846a94d2f8a32310a696c14b13e9343e40c82b5113534361048aac80b3063c02c46cb81ea363235ec6cb0d79317601d817e85630ac41598804989b050c49b4c4b8aca1a3218dc6171a5d0c5e18b831b15792f6e0848c2e96f3063c6944ae382ea05cc17345dd8e5a310a2d9c3e3069e02d42d985dc877b014c62e425b8fbe3642070c3fb01c1093612683bd04b61eb2536cbed0741287e02880c691f30f6469a48f782963212476c4670981205620184dc84f731ac13d81088d1f12046bb45dd8bba1a3c1e042a7854e0acc40a48d1866e246a467c8ab0a8a255a45cc62f19d922be10b80be902707fc684480d82320b0409e476b8e820cbc3b5480b80a2078a0a1c1430f5116262c483a0851b0a3423c48098916325a3f6c4550e6d1ea617f87a88fbf0cc462547d3855a23f23e8c69901b91ea618988d68de7334c37947a5813604723b6c201165918e631282a70c7115a628785688ebb18742d386728de719c4337861717f91b6601b878484f704746d641438286327c13d463389e60cc427c83330eb915ae27684f50ad509ee47681430c6609ec3bb4005800a02aa366c08b008e031a0efc29f052e18b414141439b6a1db40a186d90d0632bc24985c70c66) (ReplayFast.packedGroup 6 0xbba17ac78305ea1db45cb42f585ea080c58c40c986620ccc1e680c88eb31b240fd867089af198426b46fb8df6135c33845778cba185c33740678aee019a14fc29f0eee1d4e184884c8e9f12ec2278cd28ca713c43178d68882310441e7455b893a115c639855b0ca51d260188ad0853f1ddc43841df83be0a7c07a8d368e8700c43a3874315851d1e0188ab48e87080454d45df8af2177c62d473984560c82399c14b05d91b16030883c8b530ffc6458bf08a9b030c608422b845610fe0a583518cc20854176430785ce3154176426584ca1eb41f987a684cb0ffc1fa88bc845708ac130826486031ee436282df1551099644c888d06020c1c44b883719fa04840b2835105063102115c22b0d12153418f822b04c2099c132877b025a10fc657846108c6119424984e10cde19c42d485990b4e108c30f84f10c0e1d1c1508c4103360f5400884bd19dd153618f822b04c2099c132877b025a10fc25d84bf1ace31fc2708c8d08c2118c232854c8d9b29b44bc454d99de0564054801101ea1b3421182a114fa0f52115c2610a9a0af435d8c6d04551aee399888f060a22422a6c2610a9a1aec18988368d770984446454d84c2223418f826504ce098435d8d8b19060c3c484879f11520ffc2d8854d15d51aee13086bb057e1cce184830f114d1aee1308ca905a908ae11586bb111d1cc639881bb03822c5a398cb8b036e2c7a395c5cb0ba62b0a186c1f91aa207dc0aa84c085cb08f4172872b06020c34435472b9296219a394cbdf0e6220221b6c4870dba1a8468a836c8e4b0f24211470f8a0e06fc5f3470589ca263a306c6150c191bbe24784788dd7355426e42a9901e223415488d28d8b1ee4565428985122a9235ec0511b3d1aee18888348b6f0dfc67f41db8d8a1aea0c2c1db0309152e0198d2e8a57141c0d385290a9507be09a81ee8a2310bc21585110c8e187a235c46b08ba03ac09f43a58be6109a195c45d1281035e06b83a50655011629580450d7a16da157c2af11491b9627284e70b7d1b7e1fd83ff12e91b5e21584c08dab005400d80c68da71b4c1fb83f30fb91b4e3ec83ff12e50f2e265846707961302368c3f707de1f02366c011002e031a200c5110c3d0cae19583670da61bac20046a3881a305a34dc36914dd198e57780c88c9b17ac67342e5847a0b92116c22d0c99142633c8d5a831719e40c540b9898a02e219dc02b06750cae284832a87db13141f6463981c61b322dcc39b0b710c6e199831a84b3198c12c4177824605da319c6330191162610e89f8825f08840974097812e16221dac3b50191167631c859c8b270ed42c944ab87d612aa2dec4830e0916362fa8d6082bb0f7c0ae431b91da0322158c48319910966316831a83870ac4687417780e62de2013c507004e363c0bb41ad80720d341d98d991a8506a60e1858d035a06a40d88b168387070c12c81b5037a2d1a0e1caff15fa070c581458d8342069c2c64161899a1304235816087b70f6c3f544e98e9213a42e685d115d913a656185c915810d4609081de82b713a466f40c98d361b440ad8771003600541a884f30b7a1a8c4648bfb014203244ca87428d471a044e58bfa8b7b13cc1a8869b0da2056c3b8801b002a16f406485bd03fe1b5435187428dab003400d8ca7015516f63a687a889e70bfc368435189f213cc2de869b0ee22fec1a889c889531b9439c84a88da305443a946cf877e3712354c2bf192510b60e181bd14490546199842d02a21a6a351c99517f51a6e34d876687db11ec1f6469b86120c2c182874f19521d62171cab905c62b3234acd4b1bb1167e25b84b108f1037606e84d28a03043c280443b8b3e10ea2d6c62b0d1900a6281836900510e561ca85ad1b55001604580051b25062e0c5832f0dcd062e247818a835728a40d58b008d2735cc0fc84f7050111562d784548caf13343308bfb18f234b41c440f181e231fa254c34f07c616bc25486ee86df01842a183fd195a1ca439586df0d460dba2c6c1a31715153e26083a91a1115365978af8894f123c64b44158cfe105222dc6a908b6129c6a44515894e116a289c0b107ca0d3c0878d1f1961140624380611a2d115e314854f0cad0a96187830511890a0e278862f05060a6a119c025046509665a681b9168508e63e58a34817b0cdc05e4231886210ac25c8cee83df00bc085418b8dce186c3968cbe81bf0cdc53440b987ea1c9205bc48300be091c1f480b301be1a6434d86e30e0602e2018cd0d006216346ec40898a263482033c08904720ee405b81ee8063019c018820b03fe096456a418183fe37920bdc4910e0d019e2848031040a082c686858d03fe376455e803702f6067c0ea81d703b2072c5678a1515b22a840128369008614a40c0823114f2022c07280ab074608cc36786d50dae1adc3878695031615341568066830314a41b480250a12115c0b5858f102d05ee2c68d0d0ca23762095c1ff02fd00c668681ff152600c45558aad006e08445238aa680630a940bd8d0d152607fc151850102fe060401d80310a2a2a245088c871566071c09588048ca307fc25045019a1a2a4c6ee8d0d15262ab41088aa703b22acc0e58a9f0a520a9455781d7142200940bd838d033e0a8c284835f0b1a2adc39986370a9a19d438685ff0da225242c78232805300a462442a59a1a2a4c0c1c1ff04b1)) (q (ReplayFast.packedGroup 6 0x20c4419882d00c6152406f422d854608b440388b111660dbc455422d8c0e100411685008c0f20944b0895d12ae017c40b450184ba1402220c4a30e7a024c054830b0546181c44c844112ce1a9441344418882188c0f9473d81261cde18587bc8e3720ec38d87fa8947128c64f82bd058e0b2c04982a301521cdc39e876590be31344a3473d8e7a188c2788305112e07cc3dd473d8616218a39bc853062223ea38dc87110ca02e443646c7989a217a1aec10718d60d72200c96300ca1002303c9650c0e21c2352c10f0d491ae608886a506221e42352c48300be1a945f846078286256a278c11f127112165f881f30e0211643c04441823e2572200c959102e257a1e5c8210f9e229c4a78865021e351a1aecca118350bce56b85db15b10b6e3b286d8845b067c24241f3890215146668bd281270284049415b82b6100207cc3cf07a20d6463340938cc2052c1768215064e198c3308d2d0796052c175858701f2181c17681f3184e0b6c0ff83150d0631e405480f517d2029414282bd1afa0a3c145871b04621874220804109fa148c3f5835d019a170c2128479012608b40c686b90d8e0bcc4dc422d93c627844f2822d132d0f2e0a586611b6106662648bbb0795065e0cc819709e2311a36ac4c507ea31ba280c50115e118ce36a86328e4f01546d647158e2a229447389488e372b8c39b44858a92233a059c0b309090de631f83788d9f1a046bd46938f6a0c143d946358b922e722d4c62919d9131e02f825d0b5112161f485b50d9d0c1e349830681bb0fd406e40b78b6a02da22ac485157910de1ee84548403131c21b400184020002202c40519110cce051833287b31c6c2db42a7854e1c9a112c22507b10ff606983fc824710c439e405982460162071c0e30f2518361d987f28ab719743064405876a1012199cb810665144e33c855a812b11b404a4501863e2b0223ec8cd0612230a17bc2f7189d037626280dc855b0ab45b240bd88fa02f2244c2ff0f1d069e0d38a3a88b7144c648850087cb100c27040b1869e0f94244810f0162144c2808d030c6a116a1b7c62306dd02be0578a768fc30fac63a47278e4e2fca392c7e1124913a639284e8926324645fa488f89ce365a205c40b111d20be3d4886087730cfc1dc40bd898e02f23f0c85502862472326c64d0ff91e260188a1a80cb019402f8063105d01963f080650f1123a65ec8b3104122dd215bc1db056d0fbe47483ee8fcf0a443f347ef87b61fba213c3b1084d0f8610d816a87b30f844bd898107b2261239ec14709810fbe5e28a5f06d22efa112c73d07dd05ae0478cb880ff08940b5402f805e01fa45ec09d190234c20d0c8bd03422d120d5c1ab162a292c0df8b92925714e46bc490983fe07e2386c70d157923ce1af84268e2f012438b48bd834222f458a47cb933232a450f46d396be2ec41048b1a87fb0ff4369427184e2028413b42398f9608e45a547cb91e606943e58b1a91e728a40d18a5491db2cac1048b6c91d323a45e0836b14b923a61b2836714c123264648bcc91a328a45318209147902ae4e2808b1b7a02ac01a88ca918b23145e348c9965208245b546ef88561bba462cb6904122c9a45ec1a5149514b62968c66915307fc0fb4891899a374a41fc91902c91c363868a7880ff20fc03f48778ef6359c04240838106021424e88e88aeb15d4022482b81b62b5a360ca0113f610d44d040038d82000a386c0d514291c2e1078bcc835706ac51481c5165106ae0dc81b714c106860d581b7034228d21dbc3b70d5f0d7c211458586be0d22063c0d3018d14ae2c28189842a3572073c04701cd05b61be8c32800306e411285070a5214ac385870d0d6e1abc0c4800117cd00a60b68d4500511f9e14984788fb31f6436fc3f50dbd0f6e1ed87e69053075c61e47ff83fe2072073c0e701051f663ec83f31b491f663f383f90fb11fce28c8d208fab0a1c67a47b783fe02aa3c9c02d18291dbe6e58bce87df1dbc4bb83ef12f91b1636287ff00c61fca362c05f0d8902d63c987b7015e02d43ea47938f2621dc05988488c9b20a40a1882a83f707fc604867303f61d0a2d8c03115b509d60ff82748b1b07a43a1858d0ad100ee6f0817f007604da2a1c8d1123912a62d885af11e50e4e1c9864c890b0c7c57043b988120ee41a944118c4616bc242834f08211216311854309520d3c242488f823a0d4a3e0c2ff0f8121360c781e2907b18dc5c9481f85fa20d2326cd6d05d903260648bb489471a0425140d7804a035a074c0e90c991c3e011870e8c1b189c30645b9881216e240bc35f142d20162388ca48a030f9428043b988e618b46824045877208fc02243c18b6a0f023f5c4cb0c5e354a3eec05f14251f0617e88448f7324bc60047ad87ce24ca327c46508ee193a3d3c5610932157a2b1c2c30ac514de29b8c2280d3045c034813e84a3094442c479f8a320e323c1ca8b15aa10d456f47778752130236cc6d904450f0605983c087370e6c2c54771822e04fa3b6c5d715c91d9e6d58424894b12ec3374405880a358c396874e866b188c19a44a384ce0c9a17ac98b05e9104625284a319650f2e04b84c0812b014c23384c107960252060c0c11b5e11d420884bd02c5070e0e18bf2855f070c40f82af12490f3630286308667027c03d849b19e61dac6804331903a13fc33a42ef8cc2) (ReplayFast.packedGroup 6 0x2a605482a483eb0cac26e417f84461d0c15241518d560c243aa409b801a161a03dc09b054901e6006877511c6161c4304075801a05cc6af403b803a01d401d82bd013e0b1c0bf80790e9a02640fa80ed00f60c9c05180ef1b6e0ccc0a8407b801a1d3403a803b003a0a9404f82c702fe03b418f866d198e028c1a68db71b0a1a7c38a849b00f60e3c1ab8cf281db007434a82a480f31d3400e8c790296198405186cb10fd00ee6c3801d013e01d4076876b01320e541948079007627440fc8cb5181100ee006801d054a00ec04f807501da1dac04c8395065201e43a6856f0e2a028c69c8cb70e8623a4121846b01d603bc0728251026e34ac6938ceb01fe320422f84611a6a35941d0829b133603246c882da874330b46dd860b0ce50ca600e82a501320ca413483a1183a1bec17043a1803a30dc0a84395801a126c03d8cea82a3007440e874d054a15bc38a869080f301e404c809f01da1d34334815085b7245c487885311aa16cc4884151801a028c23580eb01de03945ff813719d6055c22f8461065630ec1d085bf07a501e6006801d054a026461b809f103a03b403a874d065219a45ff8805197615a434f871500f21632076c755196e0c4c3a840758cfa368200fc00d003e1dcc0768075003e248c65b82ff10bd03b605182db003f107c24b8c71193e1374207884107ae105c65b8ccb002a03f400f882f003616bc208893b0872250a00fc8410f52215a00dc933127e050c42d4015801a210424b84dd083e31c464f8c1f013e03b40778cc302723354402400d872a00341da874d077d0036275800d072a00740c38015003e198c00d89e9054a13e40a880a30b561a520a8c1510c65100631b8ba687fb100c60c43bf803a3722050c0a105490e56279876885c3336c170436f84262c621aec11505c90a96460835d118e0c444218657054a11f21aecca910850d46340840486370fa424183bf14110c6663587df0e410b2e35383af088d01d61658074845b090c116823e85c30c641708b4104162c42170c20704262e1216ac28f05cd015e02b87e6856b05cc6b642ab94e606945aa429f93be281c0df8992852f04d40ac426184c22e645cf85cb1741098613085d50b9e2e92130c635173508fe51b85d30bb22f92116c5d10bb62f82115c4ef0fd60e820f9c1f3041a084c56141f3952a084454d41df93a21d0a0e4c11903be0a5a0bdc15503e20bba00ec0a10039047e1ca87d90f91037e206831b0e9d01962488c3d12161e140bd401d803a324c1b7801d0392037c08f89470992370c6578c8f0d06359c130822b08ba118c2328531010a019452d8a73037a0874518411f993e32dc44340df8392115400e86cf03e6047c2648dc3195e323c64f86831b46359c130822b08ba118c23285310152021469c83fd01bd07ce0e4801d045a07cc2648dc3195e323c3418d6704c208ac22e846308ca14c40428545043a099a0f9c36f0392217c65488cb0cae07cc3ad8757071108b665b8c9f06a20a7a0f9c30f061225420e4c1f31196007436784550cae072411f8ca9045908fe3ab835c845b0c241878952839302a40e484cf09e107260e48757196e34fc1708389015a131c3a241c9995232dc170830f03920c2441041f388aa0dbc0f9884f06120d4443a41f3899e0074367823f05560d4411682e10c460b543fa82b503e50b560e483090ff508b665e80a9045a0b841ff848109a61c0c38c85450496211211fc4cf003a1b3c11f82ab8152110211fc23f01520b8420082b505561fe211fc3ff05c2188c2a2853f015223dc16a822d06c107265f887030e321c0435f83ff0db6131c11f81c888b31164349445588aa195c654869308aa195c6548459861e0c243e7445586de1e341a883090f21114e35489e6886f0c4c478436f86a20c2c1b74351803a052c1a88320823f02a408f43958dbe0e521fec2b50fb90f2e24b806f19010e561fe897b07e226021bcc0a50f490dbe18988d4823f047c4c0435d8ebe0e22197c35d19090b8600e873885b7251c65b86c685ab21441558862859301cc48a406f80de1dc215fc4990b51099e59e8bbd037629ca04ac6e507a9024e1bc856c803b028413380930cfa026c05282cb0462007433a821f064d007616581451196186c324863d0c3233bc6da801d107e22444978c070129099e035809319520b5465b809282fb181423c409380d605f461386810b4619d432f826701260b6a116c4c50ab905f6251809302fa0afc1648689015208b4170830510a10b8638d8790845b05f416480a90cfa1a2415f84a301260a8c170848f0c361b9c22485770cea0cbc396803d069203f4158822d0efa0c3c3ad422d99560c2c11642b18b322ff464e8554845b08b415886a10e022fbc456894d0d722572170cd8306160c441e5422d862220820bec06b094602a411682e11b4632bc6478683092605f443b83450bf20dbc3628a7286df1e2c3ce87970f8e355c3ca42e1845a024c170875310e10b8615180a9045a0dbc251809305c220ec184883485c30a8c24288751106222440187f10cb6131436a825d098e1bf4229845908aa02b439a843705c219dc4428395095912162008441823e2202200c3ff0a8a121440084c512690dbe3cc878b0f3a1e6c3cb862309a908b605484a301261cf42208da3195e323c341849302fa21dc185822c81bf)))) (q (q (q (ReplayFast.packedGroup 6 0x7a040c0cf11c202043d882bb06c6235a040c1510486020400e83b88103020419a88448103161c17f88d70d0602c403c82570b0e0204605877b11b2203c030810f0c6e0f9446e40818b0e034c46d877b1ace04b440788d901021a4c46f40b185fe235c2c3868b0ef6359c3448d71101e236447280b111b916e62758d8104090aee19a82ba8b0f2384067c335019d12ae4c5808f12120ac427382490b322732229c5b3029610e60ac8035017d0cd60a8809a85770bfc42240cf908a0ee40a880cf0487026c42240cf887216e4067845311c9033e18588d500f2120400e831111a60aec3d88bd30dfa033c37184ab11ba132c19a82bd11ee373446f8273048603f411f87131316347219ac01d0462161a15dc03b01460aec40788db111a131419a44398622234c21c874d0f6110e621c85b98616235221cc5b9057a08c421c45b98e96157e06984c68873007434089cb0b0d0ee617f88d686a716e4215848d06a61fac31683b90872157a2e7c60519c107462e781d089e30544278422b896a08aa176c66105d902ae055801c836306c43ea458382e2160a0fec909003907ee0fd81fc87272b8c1c946158c2a186434c45bb8b76192222fc65d08bd1a6622f84010ce11a4e030881681e319fc0784205934e0814101820b13e508164f5820513fd1a461b2836b147e081c51546778da619dc584821316c519de103820b1641198e12489cd13b608444e942498492083410989f2849327fc10789ea815f0924057465b8cc619dc32d8a248cef083c1088a288cc72944517820d14c5196e1098a4a8c930d642a9c5531a25160e045805100410c9e315832687870f0c2c146378fc21a6406786e313e918d6166832689fb133427e45d7836a293a2b4c49d0215065e14581968483090455c45058e6214140df8b128a4b000c3564505838a1cc207dc0fb004111ee32d87d311ad098623d8483103508fe3308732845b098411685d7047d0a0e23086ee83a314141b285251b19072608c82bd01fe0a0c0e4803b02a2007413981d1031e35641d08dbb090a15a227cc6270c520f4e20083df0ce501a603483d2819319ec06441ff83fe13e200ac1ff0029134e0ff84d28c6707fc3ac43cb83fe0f2a26bc1ff09ad0a960ff8dde846b07fc11a417b82f60a9221fc43f0549077e0ff81de8c471d74152437986f20a92256c4ad05490ad615a82a4803b0074152460783fe346a183c1ff060d18160ff89c482d707fc0b540ab83fe02aa1c9c393054917e60ff8c368bab1b64152433183fe0cc22e9c1ff0e090c360ff830c8b6707fc4e8424d83fe093221dc43b054916ae0ff8c5c800b07fc002454f83fe153a2d4c1ff18c1169e0ff8d248b4707fc4fc459983fe353a2cac1ff1ba107f60fe82a48b1b07fc6a8458783fe34d22b7c1ff1a1515b60ff8d6a89ff07fc27f413183fe04c22b4c1ff120915760ff8db6817f07fc05f4417882e0a922abc1ff1b0915560ff8c308aa307fc506453183fe1ac2040c1ff0101144e0ff8c2487bf0f7c15245018b320a92110c2210549061e0ff8186842f085c152421d843a0a9210fc21f0549086e10d82a4814b0294152421984320a9210ac215054909be0ff826e84e707fc13944458b2a0a92131c26305490ba62d382a4856307fc17441f183e20a92064cd070916112430d86e70aee03243378675007a197c1d68d430562111227ec12111710326396861d17bd02ee05d80c88277110409d44f98df6307464d8705120a15fc28b83da890b029c24242cb998e1d04083832f05962a32279c14b18f21984176887f131635d460444f188c21952275cdd5134d07de0fd808f02fd005660c82a5092e13240ac8c79183e12e40a484eb023204e400a802d1a120b2c1d881fb02fe32d40fb44eb91960b9226ac1f3157a2a543648207154d134e01a815718a63422250c01d09410efe1df84d304162dbc41e8b8689a72d6c5ab863716b1131e00e832506421a0413940038d6e000a1e5c08f05d107ce0f98adb152e083c55e400d801a0f2a0afc00d02bd127e006849e865f00341974379801a0de2256c00d0de50ad600682b48563003415844a3801a240a205c00d08150ee600683b8890b003445e447d801a2242235c00d107d0e4e006839288cb00342894461801a327221dc00d0875117e0068cce88bb003467540bb801a02ea22ac00d1231111e0068bda888300344024439801a154213dc00d04f5105e0068db8871300341c44109801a042208ec00d0239103e006855682a700340a9414f801a053a206c00d1a61100e0068cf08803003466943ff801a32021f4c00d18350f7e0068bfc87b7003427e4021801a00821e9c00d19450efe5cf8401171906965118afb035e2c220d1c213034a29640d18a38834b06ec0d28b4e85b7081c16d4395975e0e5459443b5876a2ce41038b7e876b084c1058b0e872b06ec530426784ce0e540de81bf14b50e566628b2486530ca4594870b17250ca6194820d04262e7a194cb3904222c5a193c49d0ca90b6e0dd8a42858f0274053823a851327b44fb899e84830a24566423b801a24c211ac235161208ec1208aff12562c8a14dcae104a32a741038ab8848704dc69b811913b1088e121822304a20f7c1f4898084a31fbc121c7e904860f9c1f587e484871fa43f183ff12f9088e4c283db07ea25fa0fcc5a30549) (ReplayFast.packedGroup 6 0x1841e840e387322fe42bc8124814f0444018801d014e09ca05bc15d02220014018831f003a34fc65b8ca90186058413980e30f9617d405b86ba82c32fd423a8d3f01e2001413580ab058e33e427a84fb0b7d03c6002816502ce0514078816082cf059400e8111000a132c341803102ce17fc3028dbd0d2a03843b38061896a12f4030416787621a520b2c01d022200c4334869482bb044411f4125879e0f441ac85e90b7d044600e80050996262c01881250795029e2fa8694800b1a0c018831f003a19f43408111000a029c21280c584460302002c15d02a20c7c33e8111047e00740028d3f098e1a043418031097212cc25f83e910261a541d88079018203140b1c1770a7d057618f867d022208fc00e80051a7e14fc0ac831f0cfa044411f801d000a1a042e18031039208c434a866909a608a40404111898e00740b9858d011e16cc0c4898b0a26114c279814b19d230240538279196a008436b846f1851001608880048253269415881259386268c10989b6822303343d182c6821b0ffc24e806e81e312f41e2816281c31b942d3404397aa0ffa018c01d01c212840eb80f10f120c7c07084a101e204440e581d703b2067c00e81250252082c3a48aa30086007418a8031021904a6078801d01c216c2092c0e101e21d1c00e402586d208cc0128dda8223076400e8747003a16c400e820b15d9043e5388a610416290a086c287056e06c2078c0370ffe0072018c0f10a62007418a803115a21e24551874715da2bd414380430a5208bc15c81db031903c6018898281c300740c484e70b31037e1eb8223181a047a06ec26500f222ec1fb87aa818b03141f183f91279031649683e7125103065588ad7040e2a6205ecb3504262f7205cca9915ce084c56b4083870e36fc31f8082816f19dc11c81a3016606940d7820b160902d646280b50416084c58640b596fa081c59b40b39446082c517402b805606f40e840b1844626fa03acb61175e081c0978b1e80d72e0c5e88207167d018e2be84a50a2e17f2030c4d302b1017e1da88c880bb15fc0fe400980ba0024173805f0c161cca02fc05d00120b9c02f806a80bb017c030853e802f00b401a813680130174047801d00c616cc02f801701a601d4004814b060d01d60c484f7003a16cc4a28ce900d72fa463c406380ba0074031806b030e139c15d406b806e018e02e801d002e0204122898b139e12ac00e406180ba195c00e8017010209142d98061094209ac62f81311195018634a84d50bea0a6a02fcca9019e017402f885f0d12017402f885f0d16359c02f885f00ba1a2c42b812d00c220dc00b806310c6152402f885f082a21641f8805d0d16034c0a8885d040202f4307885b0cde19d42cd80de80bf017403582a3057a1fdc02f808080d70174030855f002d017e030883700ba005c0a880b10d0202dc42d805f080a1b5442c406180ba01ac191405f821a216c0a8806110ba0d4c02f406180ea04a4030871281630174654868700bf017c42b4075821e130c03a80170166020203ac4c31952218c24181250e021be46a680618c1e017434084a510b6054402f88570812113c22b405f80ba005c00e844d0e121a74030808080bb017433c805e80c30914070405f8162020406080b100ea206400b80c51236018402f892307f602e448f80b50e02017404080d302a2062c202834507ca248448e8543113602141f6836d048e183c15185091499031605880b9123e01740a887a70ac2102424c8c7d0066062c20285dc817302d437e86e3016201d440c805f124601740408017078202dc48d889b0a1a030205ac0b100be248c03a88190906017400b81511b4e247433c818b080a2484332891e80eb02c465b885500ba054412188be80bf02c420a891d00ba1254342801701a603c435184e31b9e215405a8419123e0f5c40c891b021e0d3c243845b1a060574310851480bb02c402e892301e202c402e8923082a1c9202ec0b100ba23f40678855196e20640908081002e0594056807500be247a03ac0b100ba23f449280b1019e21540908165018a02b40408309121a05142408017017221fc11f891d04f201d4052824501b902e605880cf10aa020405c8309121902e60588cb71032051404080170b26059c48f80ad00bf16d418d405d81620174188885480bb02c44928625050a120400b85c7196e206415381110a4e246c02f891d07ea13141d380b90b7a0d8434784d10dfa1bfc07e85030c1e01743708c2f124210a421a86f118260cb202fc0b1002e2064293891b0222189424080810b8e3254490842909862fdc67186fd0e02017c02e86f10df2167431d80b30c220cb200bc1eb0162098400b808103d602c464180c1861e23f200bc1eb002e02c4060841f124509863d48854818307ac058890d189e07ac00b80b102a2127c0518cb70182098448e891f0ec611ec37e41eb8e9a005e067878f01621efc00e815103d6004400b80091802032c1a8860683d702c43df80cf0f1e007432b85b301621efc00e80cf0f1e020432b87bd03d6051465b868119de033c3c78cb719521eec3c3815103161f3416982ac88bf06fc4ee44578cde117c33a43e58cf2158c2dd861487732b8457b821315390aee047890884870b1424e867908ca115c27384f70d31033e1898080812f025c6cd817e81630bf4040401f899e)) (q (ReplayFast.packedGroup 6 0x16442cb806104e100562c885010b2e15f405d84e70b3213ec1998231013e15ec04c812d00c215fc1958159187626a407580f107161964337801504e102ee6c0859709f616442bc857b0afa139c280857f0266048c05d80c0823f018427384fb0af616442bc85010afa15fc0998123018202ec3538134817702ec04f811e826b133c6388c190dd61f6c04f815f00f2042c63c801b0e4a0f8c178890e8177089405d811e826713242658421044a16644eb412d88da048c3ef4129806e061c27382bb116d003e0a78103001e096a08cc4911b2a1102012c5050049011e016808b008d04161d483c281cf118c6a040df802200243e180df0da20f7460787c48017039c00540f980f604240b340e7803a039c2cc8031077200c403083b109c1039e07385a500c1039e273801d0d1200c40968c1d11520b82070c8ef143102461168078805705ac1d1808f00620244137855103ae07740f080e1131a0ecc1d880e7138e27044d989bb134600ac4de40e78d920eac5f540e1811e00c4048826f03ae04a2048c98b135a262c04883ca819b07b46d989a3135608344db4091819a26aa02ec6170c3a0f6a018c031011e001400e805d03e600dc04881fc819b270c10889b68123139c0c3406f8f4233641a54069934e1b04101828880af03d4677405385860a72021c48309b1010608184a6804b295c3bc8a26803f18ac373848f1b8e30f200cc2c5064d005e251846a802b159c6254011801201e2006c149073e1b5a005c01f1832005c008800d0032002c0d183b10f6d00360088017001a1dec60c812709920b2c00a8159020a03fc0f7804300a607dc0bf865b0cce10e42a783a3075e1214288824900820ca44e689d5038a0092029c6690762039a021c00d002a05640998105002231c424b84ff026216ac2b6818718120b0432e84e50c62167c029835c802b055c02181470292004400b800d092e31c41688d3b004200dc00a40438022005c0068c71058219440ab8014802302a40068cb700ae0b0408c815100f6125c26f8c7118321324021841701f2330c08280ff07fe004423c842f07be065410d823f0ca5010e65b805718e2133c0218c7900d1015e27982e48087015c24b84df02a2005c021800d01fe0b2c0f78cb718e2133c16080690cc2302461a815b032e0bfc19c881e80af32dc638818c8087054403d8017092e137c60c8037008602a41ff80110442306424b84df001a03fc0a882cb03de00dc0c287a1071e04cc65b801700f231c4264806f181219cc17284b700ae13a46b2406f89923624070817c808705bc24b81590152360445780430baa3342021c0a502ae34ec1f440178086005c10f40438ef630640218c2a80d3348c3924043808600341608cb7092e137c63880cd04ea066c21f823c80a7306402983c71b25010e006815103ba0b0424b84df1832010c3d7810500d201ec1ff80a9002101a63d78467022a04143bd8c190992055c0b086670a9d010e0068151039e077424b8d65002e01ec0528402802f125c26f8274801b0544021801701fe0414010800d092e137c034827500f5010e24b8151001a005c034877b183201bc615400d892e137c03c8c710ef6306426482cb002e03f408280690122199c0ab8441027e016c09a80e700f60034021815b0f0a093c0d481a4826b005c048877b0cda055c333849700d2137c60c84c9015202743bb82491bba003412689cc81cf02fc2dc854e8123005c07f81050ef61324073848507d2008403d808b0122023c2dc8115098219a40fb8181092e137c03c8c71099e1c9409a82550b1e0efc49d40e7892e2f5400b806f18320414007845d01ce045418b849709be01e46388c1907ae133c48d89250e4a10441fe891e834b229444e88a10e46227a076cc090741005e24b84c902b235bc69b8137002e03b20d1c16f02e605fa09acadb15a20c7456140f9892e132409a802d01f20562008c01106b61f7c211419b892e20540c6c4cf0e4905de6638741065e2a320b3c1591b2a0fa20b2c0370c0d02ce46880b30426081c522416198120b92035c8ed00d5057660e8632824b2cf458381b3146104460028594808f011c01040f9897203b638b83e881c312dc217842b0a3e187c3228670816f060c21580a90f4102ae215834d040901d603d802080c70f7449b4061803a01846c08075063e02ac05b826d04d203bc072855d0ba6018c0ff836301c20f44060822501e203b434b40f1871a0d340d68357029d03b62d486470af619ba05bc0b700c201d418f8ae1006a25146c082510039038e5168207148502de0308075063e007463c86c91b020a6a055c06100ea007407581dd005a18142b785cf07d20a5a03ac98b003a019e6c0845080c30c8400283248077071c2164031800a22dc00e40058cfa00141b18269007609b4018831f003a03ac07780e500c2163426b852b0b6606244c580f91b82028c6048c7902ae35f432c832b0dae335c44a8225046e280a030c23f063e00c4002826d04d203ac07780e5015603b406986cd014600742e980e10aae019c030807480cf019c04040ab800a029e0728d3e80cf21f40df81c7046a29fa030c3950e7e0b6c0cd8b0f16762cd4540804105be019a002c0f102220014018831f003a02dc053826b00c2022c6de8639143e02ac1ad81e519f2177c34a406189961a5407180e10cd2) (ReplayFast.packedGroup 6 0xecc28c80d90c1a0d34246842b02a2360417a85ed000617cc334866d035a0b242368bed088d00a61c780ce800f058c00380290062146c01ac98b08a100c6051812c8053001c0b180ab019e10746bb87ed017e211c053899d0061001e066805702c60ec409480a51722024c0b180db17262c5452581ab076201842fe8517172a001c3db803500522a42003c16313d6001c0438b9681b70ec428785ef01b301842fe40938be6024a066c05715ae285406d8abc818303040fe40bf814e211c2aa40bb911e2422052c257048a094c00481b08127015c5cb8a67006203540b28a86810f0ec43018669102501fe51a8a6514be15d4505402d8bf62b82015c25d04be0742011c89705520be40e84003813e04540978057157a2a5c015870d026a28544158023076217cc112821b155a000c56c850719ca1ab435a86b70dea1bdc03f8aa10b822b742e8822712e20edc6014003813e045455e80570056285441585f3044a086c55680a5076204d4386812f152e30e456a81690d5a00b41af838506ee0cec04382990a662b740018aa0810f26e44db86430c7e1e0c0a8808708f2020e079815a805b17cc06685708057027c08a8abd137226dc02b802d005617b40498a7901b2020c56b40938bda00b40498c14805700ac04f812b019e021405d800b07620e92015c09f02562b540978a9715b2141c08a8abd017e0d7c01580a900f60cec0b486b50dee25c456e80dd0cda1e0a06ec5e1137226dc04f80dd020a19a46d940dd95ae346406e402b822a00ac099412b95b200b40978a97022a2af402b83b30c1a152c1f0835f06fe2ab456b82f3000203645508a7902e205dc60a409f82620284099809f131607ca04fc0a1013e04aa099c13308a1057e5b380d7150504d609781a1035614cc325813502be292c0dd8b1482bf07040da8a28826b295458d81b7170d04c604c80a1040226e44db85f5056216c2096c0a1003617f2049ccdd09362884016850f012626742b58669088214ba049ccdd0936288404981510226011a08ac135043d033633d8426802b14641d980a1002a17f205fca9703722b6205dcad715aa0d9456c40ab825a0452053c38d07de033a04bc099012e027c11d409d845a004204bc17302de0284053845080df1a9c037406782fe025c033406989e6054404d853e80cf19a4260405780d208d4005814b02b202740558067015202ec60482e904361ca402b82ee8177052c0ac8d7510fd02ae0348235013a002c264806700f602a40a581590cc22eec0558c091aea0bbc11881988157086c6cd889305dd027611a81c519061222034c23500ce01a4604821b047d01a611a8067047e10fc10d8c1d046e0714322831680cf00240a48235029601a40ac806702bd01a611a814b02b200d43308c9b181201a42d085f5017e04c405d4069815608d46048c9b0296056433081fd09a610ac3e380cd013a17e40a48068819b08d4030814b02b200d433085fd017e146c0a480ba815708d46048061029605643308ae3015603342698469085e08c42078634819b08d464d86790cc2052c0ac856d029207b2055c2350cc2052c0ac856d026a02ec21c83ab019901a627580ab026201a211cc661061908de00481b2846b1cdc0e282fd08b232a43c64233820e124469d816681bf03ac0bf401d803a037a0b0c01d02c108be00e8724838700740e14229803a0aba112c01d0499088e00e82a48423007417b420f803a1b0a106c01d054d081600e84a8840700743264201803a09c20ffc01d0b5907f600e8dd683ef007416841f5803a22d20f7c01d04ed07ae00e891c83c300744b441db803a25aa0ecc01d12d9075e00e877e83a3007444d41cf803a208a0e5c01d1219072600e8954838f007416c41c5803a1efa0dec01d103106ce00e868c8363007447a41af803a20420d4c01d10f5069600e88668347007443c419b803a21aa0cbc01d1091065600e8854831b00743fe4187803a0b5a0c0c01d12dd05f605980b506d6017a0b1c12903e504563b785f307dd033e067890f06122362067c11502c6033c64182fd11d5058e17d8115803a246a067c0cf10ad030e08a87d71196030c1ff415f8a6207ca0adc0a500e9052600e8274827f0074492412d8bda17bc5e18a6706ce2f2a07dc3e901f5048e00e8922806f0074167400f891a003a018c2f502450076018801d006e0ee400e803713160a6a091c13f024604b45964123824636a209fcb9702462ea209ac00904e504ce0978c5e825b083c56d40378062007401b8330824708441b7411f978a2dec1038b3481e303c45bb8207166503c6109820b1615001600280a90012028c13a811e800b047c00280f0823f114405440f1853602a206fc2e705c903160518a8c818311b426589fd16e6089205dc9a909d6134a033c66d0a620bd2030c5010b2e006c030859104ea15fc45b8500803715fc280801501de019a00ac57d0af6005405d8d81003502ee0ab81f4803702ec00a88cb0af215f43758cf7099e165c2c880c1108201e400d83e307ba249a060c0bb002a232c2bc857d0dd633dc26785970a021814483801b00220fac06f40bb802a13742498579119615f43758cf7099e165c08f801b002216bc5e440158b2e15f428085790afe164427380bb1a7a1664062850109ce16642bf8451017613ec00a809f07d2052c0a280e502c6))) (q (q (ReplayFast.packedGroup 6 0xc461e81e70cce19b43d0865902de148401f8c33091a00bc01380b700060dcc019803b006a08340c8805d001a11e425782170b150036238800d023900ee29c85e700ba07f42c08721011a03dc02a8020806b05bc2468167136a1c9a019c1e7091a14ec02e846f08ee199c017800d079a063c14a80fa806305bc290803f005a003c0188d810ce6100429d81e7188900c63d08c331b0219cc258844b02de000c03d827b00d100be001861b09f21952016c0030439009e007803f0f4230cc013848d00ca2034225816f000632840808139026e315c01081cd02f6085c08c86670481009e08387a0801f003c01980030dda01c401380ff02a201d2013c00f00661bb403881510819003e00780330062310c28e834706ea0e0427384e50b6e17740168383004e19cc01a8913021603cc017859f09ba302401d800903fe14fa01dc67309763024001803b0b7e34f43dc403b84c618042e2817e806b003c01980311886147464c4031801e0e0c01980310a3a33ec30d843d07b200d40e38229001201e41008760806b000c0a8807301f100c600786750062112440482368063003c339865f096219d4001807b004e05440848049009a00c4042837f18ca1a9c14182368063003c001807b02a20424026804b0066040c023846b01da3024013838300e60d2401880530a7d00c633a82370ce612ec33a86a70cfe025421140278006028200dc28f0519003e699837506fe00cc2a5802d0706003c33686590c36009c00d820d15a5006e6838151091a000c0fc8417003601f4205822900c62ee200dc151085600d400d40278cda000c280815100ba148c30d835f038e067c0ee8a9d151e00ec0138af0801f00c4022848d192e0544007404582a2000c022841703f200d4390807b023901162468c9702a2000c0fc82e90a020b4c01b807d00e600d40418282806300c403080570022000c174848d0a020114106806b04be01b410f8b8880db0fdc17d890080d7000c09f81eb07ee2ecc58e8bad176e140c2a2817880c301b40a8814e8063000c174848d0a0201140a8842b082e00c403e840b0452210403084ad177213f405f876480c3000c42081f9036500c60a88003082e123421581f9006a1c5c018402d8006088401640458c3613c201ac4c9095e12c425984cb016100c600180f8805b30cc0168c3d00e619643d0848d02de059a016c8291866148439d87a1016e05bc1c180030cea19cc258840100de00b431485350c0206ca016c48d02de006e38b80f88007006c0018035005a006c001866302fe273c0a0801b000605fc4e78663047200b600d800303be006c00186c908a1006e0018128802b0eb469740038006028c0494003800603bc00a808f0a2600b43398ddd003602e2001c015011e00b40ae80310006006c3db88af0072011404b85fb0291011600a808f005a04440ae403181d605aa016c015011e17e200ac01b008a024c00480eb014600b403085a9025a005428d807e805b024c05180eb008a006c05a802d00d600c203fc003023e0e340678a41040e0382035c0d5019e30cc043800280bf0ebc621403196f62f741058bc4805b162405a401b80120524016801b0afe0264484401b80be00b400d80cf0062143c28c80eb000601ac03f83671662081c5ba407f81c6000a035c691000500c600480310059017e6c0802d8146006c067807f00be30cc2d180eb0059017e06780df000602cc1b3836b00be0224078402d800600b4087806b06ce082c5ba407f80fe02642898ddd0ce501fe051801b019e03ac072808f0a56000c2898673151a01fc00485130ce2190c05d401b8126028c1eb80c500ae002407580d70036033206bc3d7018a015c07580d501ca02644208063181a154434a40d58b12060c1c640cd8bfa16a43cf4063819a004405f8062819b02fc49e40c581a6024a060c407019d02fe00883f30f59029e07a80a70caa1cbc63140bd952a283c06a8a74815728744348ac6814f123c2b440a58936033a01dcac915d6176c5784025804a00ec39885d71459027e5738ae90b9a2afa043ca410416021a04bc38d019e02f4043821301c1021e34d8bd680ff01fc1b583651456084c535407f80d6084c5988b3b145a035c540406b94e20d9c5ec402d86d60d94535820b147d001e108820e800b06cc30d8c088007001c00180050b1201aa002c003005a14ac03f85e50b62143c002407f800600b400380a701de17ac0a4402d8006001c016806b814e01160778092805b000c022802d0291011600180e501de01ac04b819f03a6262c56d804500fe29942e58a5e808b01ac00180ef012e06242b9898b15b6074c0cf80e5000e2b740438bbf150a2d4c2e58044812f027c570408795b603940778ad701ae29e2035c06b010e000c04b8149000e029c28780870061025e03580870446000a035ca9700062b6c035820916e2025c0778110812f2b6c1048003000e02cc5b880a716d217ec0af80e50291001600285a6810f001c00185f70be2029a003c007010d024e0048148800f002401c80070006024c05280a31886147404b816110822b840d98c590261029605183468127001c0018093019e026406281830ce6144c05180ef011205f2049c42b000e000c19e8ae11082060c07781310132030454b82b11a95021e00481490005001e1d9851900120362001c163000e) (ReplayFast.packedGroup 6 0xec0238057000200d4025803f085600b401984cb00921c4414180f902b2015432c81e30c9e0854002827d012100ce0048070805b01ec016807100de098c405402d80f6054401c82c30856132c01981e3042a1bbc320863d0c4e2b8464b8041005a023201cc455012d00ce02885830d7a046c063401580f6004c00b803f009610ac0008057008e00ec0228031001a07940f4821504c601c426580330072010c27787110b0201442c1839b018e067408d80150b3d010e0098017006a011c01884f10886056201cc157089100ce00b8013007e015c022800d008e07a4131807109961ba40f2804b006a10ac01d80310066051c0ab83e90b0635fc02a805903260f3423c4033802e004c01f8057008a003402381e904c601c426586e903ca01ec025842b007600c401983c500a2160c2608109018e046c0a6859f052a1af2019c01700260114006804703d2098c37480310076009407c8059041a06cc5694025804a0544049813c804b041c40682cd00f1004e009851d00bd004e00980011812001a009c00900ae004c05480708027017c009872c802b00940f2829500290096147801581320532009c017099a000402b804700760114018800d00be13b428e80330366004c00a802508fa115432086e518f607ec1ea806d0d7a0792012c6e50a9900562768431096a128c04a401383fe04842cf86728003005c0008013002a0d340a280490996146401d80310856012c61d86690dae05441ce847d08c206ca00ac013002e000426583ad0a32007402b8047008a00c41eb800d00be087c219842b002a03f432c810702a203e43348db3078a02f438680ab0a1630840bc80810d6602bc38f885f106e1fdc309884d056629ec0214015802614641d6866d1afd004e1a6821f002e012c000801109960eb400e8057008e0114018800d043623fc1e280250026160c0a381030dae19ac64b401383c600ac5ae8ba314a62c645a48bab0a4a1c3a000c039002a10ac02b800d002e00c4022803b008e14641d680710bee17cc01c801511fe292426684450b8e086c045814511f201bc181801300a2013c1de81e30506182421d862f030e070c5a88bbd164a2d940008b8e80a70d340bf4025813e03a42f1817e803b015c00b8047008a00340cf801d00ae005c023803b008a00c40068053001a005c0228047130e00940cf8057007600c4008825d007a27bc4e681bf1311007619c80830039014e0cf806d0bfe099c14f803d140a117c4c8403d8fce14f200bc0570012005c0548072802f015c00b851d007201f200bc017007202a4029401780ca05440318016805b00b405340178916325c01e800900ea040c0a8807b002e133c3e0822e813f0f24038400d80ca003204ecbeb010d026604c81730711026604d817501210236171808c812f013c063402d80360a02010c02d005e0082049c1170226056a03bc07715622b5c16f808f847e021a03bc01100ee2afc047821b15ce171c049852d012d01de2958ae9042a262c57380b90b1201dc57240978bb21db2047c08f131622da047cc5f011e00442a88093813e1cac56285d915e50246180808d85ce021a044c29305160a442cf808d0fce12e44db89af05d60222046c9f1137226c4044c2dd010f072c17e88d4803311fc1f683370c1e0dc42a08018810b01940bb40838bfe01b203fc00300ad01f6054858480f305440838491046632146ca81f7097e04ea03bc5c9002101d606986ae80e7034c479407181a61092037c0d3019501b606981ee80af028402b406b859a0432034c003087d017e01c805e80cb000c054406383160322030c00300f50176001862280a70d7c1a3404d8722033a025c341019d012620480ce808f0df4067404586fe033a01fc33d019d00ee1b980ce806b0cfc06740338686033a018c37b019d00be03880ce805b01dc0674027891a033a00fc357019d007609282ab037e069a007c413019d00360b7803f0a4202dc3d08c33001a0614007861b0892007c00e827d0ab600b40c2861b003e05bc0018027057e01ec22a853e805b000c1e94027800612c41108672803b000c3d0800f0c360884604400f807e00343d08521030a30f40138c33091a02dc0b7800f05a6007412c802d05aa0bb4259815502a604746d6402d82de000c10c82b503e230741aa8c511a2604742f38a33117100760018221001a000c01382d30f4200fc61e8185186612340b7802d005e007416480f8805f1e84619848d0a4202dc0b78003095a0de445c401d803a06cc6198373001a000c01382d30f42148461e816f0bce154c20086730cb2017410b858b097a0562016c4b1096619cc32c8158803b003c3d08c33007e009c0068185187a07340ea801d000608844458cc109920b4c24680b702de0de403d831908f2051c1b9853701210076001821711163304169848d02de11dc23980e7051e106c1eb8057013603e469480ad099e0c04016801d086d00b60cd887310de097c26d87d0803b050c17f81c8801b00340b6803f0a4230cc3d0816f000630f468885650ab212b403781b2801b30cc29087a102de000c00684ad06aa00fc246802d016e003c61e81e7032214ec110857702de000c60e827f00f6085c23e801c801b05bc3d0803f1866123401680b7001e00c461e866d001a314402e848d072211b4164809d07d21602006c00f005a)) (q (ReplayFast.packedGroup 4 0x5a003c027000601fc0198011000e1b9a008c151013601fc0018211002208dc009821b011d00460308151001a0174004842b0006132424586a7013a0004008861700360de40208014804f00b401540238a8200e2008c70717be009c032802300210076008806500390106032822a807f0194101403d840a004201dc3bb002100e61258010806f20e4008403581a20042019c3f7002100c62a38010805b0cd417f82fd00ca212a015c06503d500960d4806503c2050c0c040238b8e01ca00ec5c700e1006e2798086802f30d404340158726021a009cc1d010d003e63c8086801b198404340098296021a003c0770003000400b800f001a01ec0098009119631e400340098cb2026400481fa8027005c018800118fe01ec060800f099200346cd8015043e004a00ac34d08562faa009cd9d00a610ac03381570cda325a004c069000d001664180868003004c00b803f02a205dc0008013002e00fc215801d00ae00ec0188009002201c4036802b0996001400a8023157500560a8837908f207fc3158229171d00160a88037038e00f400d862b06f20a82000c001002a003400b8031008a00ec0238057002600fc012842b05a6022400481e300e20854265801b0121000600a82c30002052c0a2853e8003004c0a880150586003400b8031008a) (q (ReplayFast.packedGroup 3 0x9c6028c7700b603fc00c802080130004184830b001608dc0cb807f02a2002c0618008800b002c0914003801600040ec81d70616000c0d180c303b5000e01384c5072e00ea000c027001a1aac002808500c2003c1ff80fd0002076419a801b004a01ac60281f500b600bc018803680031aac0028085001e01841ff800301fa015c0408313000232dc0d14001804e00cc451871d0e060294017801f0e32008c0004005800e06bc18781cf06260012006c007099e002c638800f013200fa002c005031900060268001005100260138033003a00f401a8be2800f001c093833500120c2c0ca4009801e00340048cef01ea) (ReplayFast.packedGroup 1 0x8105fa001c0de800102a20212000c02700fe00cc000800300c2001418588a30e021b7418281510012002c65b81a48017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17101 : (runProg 6 (evenMask 217) (s17101,get4 s17101 0) p17101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h31 h63 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s17101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4929,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R Z6594 u94 94),Z1096,Z1096⟩,Z2072,Z2889⟩,⟨⟨Z189,Z5288,Z189,Z189⟩,⟨(R Z1304 u90 90),Z7077,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2248 43),(R u126 Z3305 126)⟩,⟨⟨Z489,(R (R Z5590 u26 26) u90 90),Z489,Z489⟩,⟨(R u31 Z1583 31),(R Z7402 u94 94),(R u31 Z1583 31),(R u31 Z1583 31)⟩,(R u49 Z2523 49),Z3760⟩,⟨⟨(R Z931 u90 90),Z5828,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1878,(R Z7626 u64 64),Z1878,Z1878⟩,(R u113 Z2718 113),Z4658⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4991,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1140 70),Z6779,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2096,Z2999⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z5346 u26 26) u90 90),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1412 u95 95),(R (R (R Z7311 u16 16) u80 80) u94 94),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u45 Z2299 45),Z3434⟩,⟨⟨(R u107 Z557 107),(R (R Z5611 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),Z7449,(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,(R u113 Z2558 113),Z3854⟩,⟨⟨Z990,(R Z6198 u94 94),Z990,Z990⟩,⟨Z1939,Z7679,Z1939,Z1939⟩,(R u126 Z2774 126),Z4788⟩⟩,⟨⟨⟨Z88,Z5205,Z88,Z88⟩,⟨(R u31 Z1168 31),Z6812,(R u31 Z1168 31),(R u31 Z1168 31)⟩,Z2197,Z3085⟩,⟨⟨Z335,(R (R (R Z5418 u26 26) u87 87) u90 90),Z335,Z335⟩,⟨Z1447,(R (R Z7338 u16 16) u80 80),Z1447,Z1447⟩,(R (R u109 Z2328 109) u110 110),Z3517⟩,⟨⟨(R Z617 u80 80),(R (R Z5639 u26 26) u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1772,(R Z7485 u64 64),Z1772,Z1772⟩,Z2628,(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z1006,(R (R Z6274 u16 16) u80 80),Z1006,Z1006⟩,⟨(R Z2021 u47 47),(R Z7777 u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R Z2836 u87 87),(R (R Z4829 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z5243 u26 26) u90 90),Z159,Z159⟩,⟨Z1238,(R Z6851 u94 94),Z1238,Z1238⟩,(R u107 Z2228 107),(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R (R Z5516 u26 26) u87 87) u90 90),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u31 Z1469 31),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u31 Z1469 31),(R u31 Z1469 31)⟩,(R (R Z2485 u80 80) u110 110),Z3672⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z5739,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1843,Z7592,Z1843,Z1843⟩,Z2671,(R (R Z4422 u26 26) u90 90)⟩,⟨⟨Z1034,Z6356,Z1034,Z1034⟩,⟨Z2054,Z7837,Z2054,Z2054⟩,Z2868,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4943,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,Z6735,Z1102,Z1102⟩,Z2081,(R u113 Z2930 113)⟩,⟨⟨(R u1 Z206 1),Z5307,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u31 Z1371 31),(R (R Z7175 u16 16) u80 80),(R u31 Z1371 31),(R u31 Z1371 31)⟩,(R u43 Z2252 43),Z3309⟩,⟨⟨(R u78 Z503 78),(R (R Z5594 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u63 (R u31 Z1587 31) 63),Z7413,(R u63 (R u31 Z1587 31) 63),(R u63 (R u31 Z1587 31) 63)⟩,(R u49 Z2528 49),Z3764⟩,⟨⟨Z959,Z5982,Z959,Z959⟩,⟨Z1884,Z7646,Z1884,Z1884⟩,(R u113 Z2726 113),Z4748⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5013,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u31 Z1156 31),(R Z6784 u94 94),(R u31 Z1156 31),(R u31 Z1156 31)⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3033 107)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5358,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1421,(R (R Z7321 u16 16) u80 80),Z1421,Z1421⟩,(R u45 Z2309 45),Z3463⟩,⟨⟨Z568,(R (R Z5618 u26 26) u90 90),Z568,Z568⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7456 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u49 Z2579 49),Z3862⟩,⟨⟨Z994,(R (R Z6244 u16 16) u80 80),Z994,Z994⟩,⟨(R u70 Z1973 70),(R Z7684 u64 64),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u126 Z2780 126),Z4792⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5225 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1209,Z6819,Z1209,Z1209⟩,(R Z2204 u110 110),Z3094⟩,⟨⟨Z348,(R (R Z5433 u26 26) u90 90),Z348,Z348⟩,⟨Z1457,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1457,Z1457⟩,(R u109 (R u107 Z2409 107) 109),Z3601⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5647 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1780,(R Z7511 u64 64),Z1780,Z1780⟩,Z2648,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨Z1014,(R (R Z6284 u16 16) u80 80),Z1014,Z1014⟩,⟨Z2032,(R Z7784 u94 94),Z2032,Z2032⟩,Z2841,(R (R Z4833 u26 26) u90 90)⟩⟩,⟨⟨⟨Z172,Z5255,Z172,Z172⟩,⟨Z1244,Z6864,Z1244,Z1244⟩,(R u107 Z2233 107),(R u126 Z3186 126)⟩,⟨⟨Z389,(R Z5522 u87 87),Z389,Z389⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z7385 u16 16) u80 80),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u113 Z2508 113),Z3686⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5763,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R Z7599 u94 94),Z1853,Z1853⟩,Z2675,(R (R Z4432 u26 26) u90 90)⟩,⟨⟨Z1041,Z6440,Z1041,Z1041⟩,Z2058,Z2875,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4969 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R (R Z6766 u16 16) u80 80),Z1110,Z1110⟩,Z2085,Z2960⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5329 u87 87),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1394,(R Z7229 u94 94),Z1394,Z1394⟩,(R u107 Z2272 107),Z3339⟩,⟨⟨(R u43 Z522 43),(R (R Z5601 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u63 (R u31 Z1591 31) 63),(R Z7422 u64 64),(R u63 (R u31 Z1591 31) 63),(R u63 (R u31 Z1591 31) 63)⟩,(R u113 Z2550 113),Z3800⟩,⟨⟨Z971,(R Z6026 u64 64),Z971,Z971⟩,⟨Z1888,(R Z7653 u94 94),Z1888,Z1888⟩,(R u126 Z2762 126),Z4773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R Z6792 u64 64),Z1160,Z1160⟩,(R u109 (R u107 Z2141 107) 109),(R Z3047 u127 127)⟩,⟨⟨Z309,Z5369,Z309,Z309⟩,⟨Z1431,(R (R Z7326 u16 16) u80 80),Z1431,Z1431⟩,(R u109 Z2320 109),Z3491⟩,⟨⟨(R Z590 u16 16),(R (R Z5622 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7469,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2604 113),Z3868⟩,⟨⟨Z998,(R (R Z6252 u16 16) u80 80),Z998,Z998⟩,⟨(R u70 Z1985 70),(R Z7737 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u63 Z2796 63),(R (R (R Z4813 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5235 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1214,Z6825,Z1214,Z1214⟩,(R u43 Z2214 43),Z3100⟩,⟨⟨(R Z352 u87 87),Z5495,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1461 u90 90),(R (R Z7358 u16 16) u80 80),(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R (R Z2456 u47 47) u64 64),Z3633⟩,⟨⟨(R u109 Z660 109),Z5658,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1807,(R Z7530 u64 64),Z1807,Z1807⟩,Z2660,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨Z1021,Z6312,Z1021,Z1021⟩,⟨Z2046,(R Z7791 u94 94),Z2046,Z2046⟩,Z2847,Z4850⟩⟩,⟨⟨⟨Z176,Z5263,Z176,Z176⟩,⟨(R Z1249 u87 87),Z6874,(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u107 Z2237 107),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R Z404 u80 80),(R Z5539 u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1521,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1521,Z1521⟩,(R u113 Z2512 113),Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5789,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,(R (R Z7604 u64 64) u94 94),Z1863,Z1863⟩,Z2680,(R (R Z4444 u26 26) u90 90)⟩,⟨⟨Z1076,Z6476,Z1076,Z1076⟩,Z2062,Z2879,Z4898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4981 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R (R Z6773 u16 16) u80 80),Z1128,Z1128⟩,Z2092,(R u126 Z2983 126)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z5341 u26 26) u90 90),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1408 u95 95),(R (R Z7301 u16 16) u80 80),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u107 Z2276 107),Z3392⟩,⟨⟨(R u107 Z548 107),(R (R Z5605 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u31 Z1627 31),(R Z7433 u64 64),(R u31 Z1627 31),(R u31 Z1627 31)⟩,(R u113 Z2554 113),Z3829⟩,⟨⟨(R Z984 u87 87),Z6120,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1918 109),Z7673,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u126 Z2769 126),Z4779⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5196,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1164,Z6802,Z1164,Z1164⟩,Z2177,(R Z3075 u64 64)⟩,⟨⟨Z328,Z5386,Z328,Z328⟩,⟨(R Z1435 u26 26),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u109 Z2324 109),Z3500⟩,⟨⟨(R Z613 u80 80),(R (R Z5628 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1754,Z7479,Z1754,Z1754⟩,(R u113 Z2614 113),Z3883⟩,⟨⟨Z1002,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1002,Z1002⟩,⟨Z2006,(R Z7758 u64 64),Z2006,Z2006⟩,Z2816,(R Z4819 u87 87)⟩⟩,⟨⟨⟨Z139,(R (R Z5239 u26 26) u90 90),Z139,Z139⟩,⟨Z1218,Z6844,Z1218,Z1218⟩,(R u43 Z2224 43),Z3104⟩,⟨⟨Z363,(R (R (R Z5512 u26 26) u87 87) u90 90),Z363,Z363⟩,⟨(R Z1465 u90 90),(R (R (R Z7365 u16 16) u80 80) u94 94),(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3649⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z5722,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u107 Z1827 107),Z7573,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2664,(R Z4376 u87 87)⟩,⟨⟨Z1028,Z6332,Z1028,Z1028⟩,⟨Z2050,Z7823,Z2050,Z2050⟩,Z2856,Z4868⟩⟩,⟨⟨⟨Z184,Z5271,Z184,Z184⟩,⟨Z1292,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1292,Z1292⟩,(R u107 Z2241 107),(R u126 Z3301 126)⟩,⟨⟨(R u65 Z446 65),(R Z5573 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u31 Z1577 31),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u31 Z1577 31),(R u31 Z1577 31)⟩,(R u113 Z2516 113),Z3735⟩,⟨⟨(R Z905 u26 26),Z5798,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1873,(R Z7617 u64 64),Z1873,Z1873⟩,(R u113 Z2708 113),(R (R Z4458 u26 26) u90 90)⟩,⟨⟨(R Z1091 u87 87),Z6552,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2066,Z2883,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4934,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1097,Z6664,Z1097,Z1097⟩,Z2077,Z2892⟩,⟨⟨Z190,Z5289,Z190,Z190⟩,⟨(R Z1305 u90 90),(R Z7098 u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2249 43),(R u126 Z3306 126)⟩,⟨⟨(R u78 Z492 78),(R (R Z5591 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u31 Z1584 31),Z7406,(R u31 Z1584 31),(R u31 Z1584 31)⟩,(R u49 Z2524 49),Z3761⟩,⟨⟨Z932,Z5839,Z932,Z932⟩,⟨Z1879,Z7627,Z1879,Z1879⟩,(R u113 Z2719 113),Z4678⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u94 94),Z6780,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2098,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z5348 u26 26) u90 90),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1413,(R (R Z7316 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2306 45),Z3437⟩,⟨⟨(R u107 Z558 107),(R (R Z5612 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1673 u94 94) u95 95),Z7450,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,Z2575,Z3859⟩,⟨⟨Z991,(R (R Z6234 u16 16) u80 80),Z991,Z991⟩,⟨Z1943,(R Z7681 u64 64),Z1943,Z1943⟩,(R u126 Z2775 126),Z4789⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5209 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z6813,Z1201,Z1201⟩,Z2201,Z3089⟩,⟨⟨Z341,(R Z5419 u87 87),Z341,Z341⟩,⟨Z1448,(R (R Z7339 u16 16) u80 80),Z1448,Z1448⟩,(R u45 Z2330 45),Z3524⟩,⟨⟨(R u45 Z634 45),(R (R Z5640 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1773,Z7502,Z1773,Z1773⟩,Z2645,Z4012⟩,⟨⟨Z1007,(R (R Z6278 u16 16) u80 80),Z1007,Z1007⟩,⟨Z2025,(R (R Z7781 u64 64) u94 94),Z2025,Z2025⟩,(R (R Z2837 u87 87) u127 127),(R (R Z4830 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z5244 u26 26) u90 90),Z160,Z160⟩,⟨Z1240,(R Z6852 u94 94),Z1240,Z1240⟩,(R u107 Z2229 107),(R u109 Z3150 109)⟩,⟨⟨(R u70 Z380 70),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1471,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1471,Z1471⟩,(R Z2486 u80 80),Z3680⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z5740,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1847,Z7593,Z1847,Z1847⟩,Z2672,(R (R Z4424 u26 26) u90 90)⟩,⟨⟨Z1038,Z6380,Z1038,Z1038⟩,⟨Z2055,(R Z7841 u64 64),Z2055,Z2055⟩,Z2869,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4948,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R Z6739 u94 94),Z1104,Z1104⟩,Z2082,(R u113 Z2937 113)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5314 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1388,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1388,Z1388⟩,(R u107 Z2269 107),Z3310⟩,⟨⟨(R Z509 u90 90),(R (R Z5595 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u63 (R u31 Z1588 31) 63),Z7416,(R u63 (R u31 Z1588 31) 63),(R u63 (R u31 Z1588 31) 63)⟩,(R u49 Z2531 49),Z3793⟩,⟨⟨Z960,Z5984,Z960,Z960⟩,⟨Z1885,Z7647,Z1885,Z1885⟩,Z2731,Z4768⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5018,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u31 Z1157 31),Z6786,(R u31 Z1157 31),(R u31 Z1157 31)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3035 107)⟩,⟨⟨(R u70 Z296 70),Z5364,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1422,(R (R Z7322 u16 16) u80 80),Z1422,Z1422⟩,(R u45 Z2310 45),Z3464⟩,⟨⟨Z579,(R (R Z5619 u26 26) u90 90),Z579,Z579⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7458 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2588 49),Z3863⟩,⟨⟨Z995,(R (R Z6246 u16 16) u80 80),Z995,Z995⟩,⟨(R u70 Z1979 70),(R Z7686 u64 64),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2783,Z4794⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5227 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1211,(R Z6820 u94 94),Z1211,Z1211⟩,(R Z2206 u110 110),Z3096⟩,⟨⟨(R Z349 u87 87),(R (R Z5439 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1458,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1458,Z1458⟩,(R u109 (R u107 Z2419 107) 109),Z3613⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5653,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1781,(R Z7522 u94 94),Z1781,Z1781⟩,Z2651,Z4106⟩,⟨⟨Z1016,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1016,Z1016⟩,⟨Z2035,(R (R Z7786 u64 64) u94 94),Z2035,Z2035⟩,Z2843,(R (R Z4834 u26 26) u90 90)⟩⟩,⟨⟨⟨Z173,Z5258,Z173,Z173⟩,⟨Z1245,Z6865,Z1245,Z1245⟩,(R u107 Z2234 107),(R u126 Z3189 126)⟩,⟨⟨(R u70 Z391 70),(R Z5523 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u113 Z2509 113),Z3691⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5768,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R Z7600 u94 94),Z1856,Z1856⟩,Z2676,(R (R Z4434 u26 26) u90 90)⟩,⟨⟨Z1044,(R Z6458 u94 94),Z1044,Z1044⟩,Z2059,Z2876,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4975 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,(R (R Z6769 u16 16) u80 80),Z1113,Z1113⟩,Z2086,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u65 Z232 65),(R Z5333 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,(R (R Z7294 u16 16) u80 80),Z1395,Z1395⟩,(R u107 Z2273 107),Z3357⟩,⟨⟨(R u107 Z542 107),(R (R Z5602 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u63 (R u31 Z1592 31) 63),Z7424,(R u63 (R u31 Z1592 31) 63),(R u63 (R u31 Z1592 31) 63)⟩,(R u113 Z2551 113),Z3818⟩,⟨⟨Z972,(R Z6028 u64 64),Z972,Z972⟩,⟨Z1889,(R Z7655 u94 94),Z1889,Z1889⟩,Z2763,Z4774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5043,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,Z6794,Z1161,Z1161⟩,Z2155,Z3052⟩,⟨⟨Z310,Z5370,Z310,Z310⟩,⟨Z1432,(R (R Z7327 u16 16) u80 80),Z1432,Z1432⟩,(R u109 Z2321 109),Z3493⟩,⟨⟨Z594,(R (R Z5625 u26 26) u90 90),Z594,Z594⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7470,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2605 113),Z3875⟩,⟨⟨Z999,(R (R Z6254 u16 16) u80 80),Z999,Z999⟩,⟨(R u70 Z1988 70),Z7754,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2797,(R Z4814 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5236 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1215,(R Z6828 u64 64),Z1215,Z1215⟩,(R u43 Z2218 43),Z3101⟩,⟨⟨Z353,(R (R (R Z5509 u26 26) u87 87) u90 90),Z353,Z353⟩,⟨(R Z1462 u90 90),(R (R (R Z7361 u16 16) u64 64) u80 80),(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R (R Z2457 u16 16) u47 47),Z3635⟩,⟨⟨(R u109 Z663 109),Z5660,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),(R Z7532 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2661,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨Z1022,(R Z6314 u94 94),Z1022,Z1022⟩,⟨Z2047,(R Z7792 u94 94),Z2047,Z2047⟩,Z2850,Z4853⟩⟩,⟨⟨⟨Z177,Z5264,Z177,Z177⟩,⟨(R Z1250 u87 87),(R Z6877 u64 64),(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u107 Z2238 107),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z434 65),(R Z5544 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z7392 u16 16) u80 80),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u113 Z2513 113),Z3718⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5791,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1864,Z7612,Z1864,Z1864⟩,Z2681,(R (R Z4450 u26 26) u90 90)⟩,⟨⟨Z1077,Z6478,Z1077,Z1077⟩,Z2063,Z2880,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4985 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1131 70),(R (R Z6775 u16 16) u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2093,(R u126 Z2984 126)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z5342 u26 26) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1409 u95 95),(R (R Z7303 u16 16) u80 80),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u107 Z2277 107),Z3395⟩,⟨⟨(R u107 Z551 107),(R (R Z5608 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u31 Z1630 31),(R Z7444 u94 94),(R u31 Z1630 31),(R u31 Z1630 31)⟩,(R u113 Z2555 113),Z3830⟩,⟨⟨(R Z985 u87 87),Z6124,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1930 109),Z7674,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 Z2771 126),Z4780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5197,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u31 Z1165 31),(R Z6805 u64 64),(R u31 Z1165 31),(R u31 Z1165 31)⟩,Z2178,(R Z3077 u64 64)⟩,⟨⟨Z330,Z5392,Z330,Z330⟩,⟨Z1444,(R (R Z7333 u16 16) u80 80),Z1444,Z1444⟩,(R u109 Z2325 109),Z3503⟩,⟨⟨(R Z614 u80 80),(R (R Z5629 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1755,Z7480,Z1755,Z1755⟩,(R u113 Z2616 113),Z3884⟩,⟨⟨Z1003,(R (R Z6266 u16 16) u80 80),Z1003,Z1003⟩,⟨(R Z2017 u47 47),Z7759,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2819,(R (R Z4826 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5240 u26 26) u90 90),Z141,Z141⟩,⟨Z1219,(R Z6847 u64 64),Z1219,Z1219⟩,(R (R u43 Z2225 43) u47 47),(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z372,(R (R (R Z5513 u26 26) u87 87) u90 90),Z372,Z372⟩,⟨Z1466,(R (R (R Z7366 u16 16) u80 80) u94 94),Z1466,Z1466⟩,(R Z2482 u110 110),Z3653⟩,⟨⟨Z724,Z5727,Z724,Z724⟩,⟨(R u107 Z1828 107),Z7576,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2665,(R Z4402 u87 87)⟩,⟨⟨Z1030,Z6334,Z1030,Z1030⟩,⟨Z2051,(R Z7826 u64 64),Z2051,Z2051⟩,Z2859,Z4869⟩⟩,⟨⟨⟨Z185,Z5272,Z185,Z185⟩,⟨Z1293,(R (R Z7066 u16 16) u80 80),Z1293,Z1293⟩,(R u43 Z2243 43),(R u126 Z3302 126)⟩,⟨⟨Z455,(R (R Z5587 u26 26) u90 90),Z455,Z455⟩,⟨(R u63 (R u31 Z1579 31) 63),Z7398,(R u63 (R u31 Z1579 31) 63),(R u63 (R u31 Z1579 31) 63)⟩,(R u113 Z2517 113),Z3756⟩,⟨⟨Z906,Z5807,Z906,Z906⟩,⟨Z1874,Z7618,Z1874,Z1874⟩,(R u113 Z2712 113),(R (R Z4460 u26 26) u90 90)⟩,⟨⟨Z1093,(R Z6574 u94 94),Z1093,Z1093⟩,Z2067,Z2884,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4939 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R Z6686 u64 64),Z1099,Z1099⟩,Z2078,(R u113 Z2921 113)⟩,⟨⟨Z192,Z5295,Z192,Z192⟩,⟨Z1360,(R Z7138 u94 94),Z1360,Z1360⟩,(R u43 Z2250 43),Z3307⟩,⟨⟨(R u78 Z496 78),(R (R Z5592 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u63 (R u31 Z1585 31) 63),Z7407,(R u63 (R u31 Z1585 31) 63),(R u63 (R u31 Z1585 31) 63)⟩,(R u49 Z2525 49),Z3762⟩,⟨⟨(R Z933 u90 90),Z5843,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1880,(R Z7629 u64 64),Z1880,Z1880⟩,(R u113 Z2720 113),Z4680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5008,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1149,Z6781,Z1149,Z1149⟩,Z2099,(R u43 Z3009 43)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z5349 u26 26) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1419,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1419,Z1419⟩,(R u45 Z2307 45),Z3439⟩,⟨⟨Z559,(R (R Z5614 u26 26) u90 90),Z559,Z559⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R Z7452 u64 64),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,(R u49 Z2576 49),Z3860⟩,⟨⟨Z992,(R (R Z6236 u16 16) u80 80),Z992,Z992⟩,⟨Z1955,Z7682,Z1955,Z1955⟩,(R u126 Z2777 126),Z4790⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5222 u26 26) u87 87) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1204,Z6814,Z1204,Z1204⟩,(R Z2202 u110 110),Z3091⟩,⟨⟨Z344,(R Z5420 u87 87),Z344,Z344⟩,⟨Z1449,(R (R Z7340 u16 16) u80 80),Z1449,Z1449⟩,(R u45 Z2331 45),Z3585⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5643 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1778,(R Z7503 u94 94),Z1778,Z1778⟩,Z2646,(R Z4066 u87 87)⟩,⟨⟨Z1008,(R (R Z6280 u16 16) u80 80),Z1008,Z1008⟩,⟨Z2026,(R Z7782 u94 94),Z2026,Z2026⟩,(R (R Z2838 u87 87) u127 127),(R (R Z4831 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,Z5247,Z161,Z161⟩,⟨Z1241,(R Z6853 u94 94),Z1241,Z1241⟩,(R u107 Z2230 107),(R u109 Z3151 109)⟩,⟨⟨(R u70 Z382 70),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u31 Z1477 31),(R (R Z7383 u16 16) u80 80),(R u31 Z1477 31),(R u31 Z1477 31)⟩,(R u113 Z2506 113),Z3683⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z5744,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1849,(R Z7596 u64 64),Z1849,Z1849⟩,Z2673,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨Z1039,Z6392,Z1039,Z1039⟩,⟨Z2056,Z7843,Z2056,Z2056⟩,Z2873,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4962,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,Z6745,Z1106,Z1106⟩,Z2083,Z2942⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z5327 u26 26) u87 87) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1389,(R (R Z7184 u16 16) u80 80),Z1389,Z1389⟩,(R u107 Z2270 107),(R Z3315 u127 127)⟩,⟨⟨Z512,(R (R Z5598 u26 26) u90 90),Z512,Z512⟩,⟨(R u31 Z1589 31),Z7417,(R u31 Z1589 31),(R u31 Z1589 31)⟩,(R u49 Z2532 49),Z3794⟩,⟨⟨Z962,Z5992,Z962,Z962⟩,⟨Z1886,Z7648,Z1886,Z1886⟩,Z2734,(R Z4770 u87 87)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5025,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1158,Z6788,Z1158,Z1158⟩,(R u109 (R u107 Z2139 107) 109),(R u107 Z3041 107)⟩,⟨⟨Z300,Z5365,Z300,Z300⟩,⟨Z1423,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1423,Z1423⟩,(R (R u45 Z2312 45) u47 47),Z3488⟩,⟨⟨(R Z588 u16 16),(R (R Z5620 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7460 u64 64) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2602 113),Z3864⟩,⟨⟨Z996,(R (R Z6248 u16 16) u80 80),Z996,Z996⟩,⟨Z1981,(R Z7735 u94 94),Z1981,Z1981⟩,Z2787,Z4795⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5230 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1212,Z6822,Z1212,Z1212⟩,(R u43 Z2212 43),Z3098⟩,⟨⟨(R Z350 u87 87),Z5443,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1459,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1459,Z1459⟩,(R u109 (R u107 Z2421 107) 109),Z3620⟩,⟨⟨(R u109 Z657 109),Z5655,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1782,Z7526,Z1782,Z1782⟩,Z2652,Z4108⟩,⟨⟨Z1017,Z6302,Z1017,Z1017⟩,⟨Z2043,(R Z7787 u94 94),Z2043,Z2043⟩,Z2844,(R (R Z4835 u26 26) u90 90)⟩⟩,⟨⟨⟨Z174,Z5260,Z174,Z174⟩,⟨Z1247,(R Z6868 u64 64),Z1247,Z1247⟩,(R u107 Z2235 107),(R u126 Z3195 126)⟩,⟨⟨(R u70 Z392 70),(R Z5527 u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z7388 u16 16) u80 80),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u113 Z2510 113),Z3707⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5774,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R Z7602 u94 94),Z1859,Z1859⟩,Z2677,(R (R Z4436 u26 26) u90 90)⟩,⟨⟨Z1065,Z6466,Z1065,Z1065⟩,Z2060,Z2877,Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4979 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1124 70),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2089,(R u126 Z2973 126)⟩,⟨⟨(R u65 Z233 65),(R Z5336 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1401,(R (R Z7295 u16 16) u80 80),Z1401,Z1401⟩,(R u107 Z2274 107),Z3359⟩,⟨⟨(R u107 Z545 107),(R (R Z5603 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1625,(R Z7425 u94 94),Z1625,Z1625⟩,(R u113 Z2552 113),Z3823⟩,⟨⟨Z982,(R (R Z6108 u16 16) u80 80),Z982,Z982⟩,⟨Z1890,(R Z7658 u94 94),Z1890,Z1890⟩,Z2764,Z4775⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5194 u87 87),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u31 Z1162 31),(R Z6797 u94 94),(R u31 Z1162 31),(R u31 Z1162 31)⟩,Z2175,Z3061⟩,⟨⟨Z320,Z5377,Z320,Z320⟩,⟨Z1433,(R (R Z7328 u16 16) u80 80),Z1433,Z1433⟩,(R u109 Z2322 109),Z3496⟩,⟨⟨Z605,(R (R Z5626 u26 26) u90 90),Z605,Z605⟩,⟨Z1731,Z7474,Z1731,Z1731⟩,(R u113 Z2612 113),Z3880⟩,⟨⟨Z1000,(R (R Z6256 u16 16) u80 80),Z1000,Z1000⟩,⟨(R Z1990 u110 110),Z7755,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u63 Z2807 63),(R Z4815 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5237 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,(R Z6839 u94 94),Z1216,Z1216⟩,(R u43 Z2222 43),Z3102⟩,⟨⟨Z359,(R (R (R Z5510 u26 26) u87 87) u90 90),Z359,Z359⟩,⟨(R Z1463 u90 90),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z1463 u90 90),(R Z1463 u90 90)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3639⟩,⟨⟨(R u109 Z664 109),Z5709,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1818 107),(R Z7560 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2662,(R (R (R Z4370 u26 26) u87 87) u90 90)⟩,⟨⟨Z1026,Z6322,Z1026,Z1026⟩,⟨Z2048,(R (R Z7793 u64 64) u94 94),Z2048,Z2048⟩,Z2852,Z4861⟩⟩,⟨⟨⟨Z178,Z5265,Z178,Z178⟩,⟨(R Z1251 u87 87),(R (R Z7053 u16 16) u80 80),(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u107 Z2239 107),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z440 65),(R Z5547 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R Z7393 u16 16) u80 80),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,(R u113 Z2514 113),Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5792,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,Z7613,Z1867,Z1867⟩,(R u49 Z2682 49),(R (R Z4454 u26 26) u90 90)⟩,⟨⟨(R Z1089 u87 87),Z6484,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2064,Z2881,(R Z4923 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4987 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1133 70),(R (R Z6777 u16 16) u80 80),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2094,(R u126 Z2989 126)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5343 u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1410,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1410,Z1410⟩,(R u107 Z2278 107),Z3399⟩,⟨⟨(R u107 Z554 107),(R (R Z5609 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1636,Z7447,Z1636,Z1636⟩,(R u113 Z2556 113),Z3831⟩,⟨⟨(R Z988 u87 87),Z6160,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1931 109),Z7675,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2772,Z4781⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5199,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u31 Z1166 31),(R Z6809 u94 94),(R u31 Z1166 31),(R u31 Z1166 31)⟩,Z2195,Z3082⟩,⟨⟨Z331,Z5393,Z331,Z331⟩,⟨Z1445,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1445,Z1445⟩,(R u109 Z2326 109),Z3506⟩,⟨⟨Z615,(R (R Z5633 u26 26) u90 90),Z615,Z615⟩,⟨Z1768,(R Z7482 u64 64),Z1768,Z1768⟩,(R u113 Z2617 113),Z3885⟩,⟨⟨Z1004,(R (R Z6270 u16 16) u80 80),Z1004,Z1004⟩,⟨(R Z2018 u47 47),(R Z7762 u64 64),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R Z2834 u127 127),(R (R Z4827 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,(R (R Z5241 u26 26) u90 90),Z146,Z146⟩,⟨Z1220,(R Z6849 u94 94),Z1220,Z1220⟩,(R u107 Z2226 107),(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R (R Z5514 u26 26) u87 87) u90 90),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u31 Z1467 31),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u31 Z1467 31),(R u31 Z1467 31)⟩,(R (R Z2483 u80 80) u110 110),Z3654⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5728,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u107 Z1830 107),(R Z7577 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2666,(R Z4408 u87 87)⟩,⟨⟨Z1032,(R Z6346 u64 64),Z1032,Z1032⟩,⟨Z2052,Z7833,Z2052,Z2052⟩,(R Z2865 u64 64),Z4871⟩⟩,⟨⟨⟨Z186,Z5281,Z186,Z186⟩,⟨(R Z1301 u90 90),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u43 Z2244 43),(R u126 Z3303 126)⟩,⟨⟨Z459,(R (R Z5588 u26 26) u90 90),Z459,Z459⟩,⟨(R u63 (R u31 Z1581 31) 63),Z7399,(R u63 (R u31 Z1581 31) 63),(R u63 (R u31 Z1581 31) 63)⟩,(R u113 Z2521 113),Z3758⟩,⟨⟨(R Z907 u26 26),Z5818,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1875,Z7619,Z1875,Z1875⟩,(R u113 Z2713 113),Z4494⟩,⟨⟨(R Z1094 u87 87),(R Z6580 u94 94),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2068,Z2885,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4941,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z6688 u64 64),Z1100,Z1100⟩,Z2080,(R u113 Z2928 113)⟩,⟨⟨Z193,Z5304,Z193,Z193⟩,⟨(R u31 Z1365 31),(R (R Z7144 u64 64) u94 94),(R u31 Z1365 31),(R u31 Z1365 31)⟩,(R u43 Z2251 43),Z3308⟩,⟨⟨(R u78 Z498 78),(R (R Z5593 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u31 Z1586 31),(R Z7410 u64 64),(R u31 Z1586 31),(R u31 Z1586 31)⟩,(R u49 Z2526 49),Z3763⟩,⟨⟨(R Z934 u90 90),Z5972,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1882,(R Z7643 u94 94),Z1882,Z1882⟩,(R u113 Z2725 113),(R (R Z4738 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5009,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1152,Z6783,Z1152,Z1152⟩,Z2101,(R u107 Z3028 107)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z5352,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1420,(R (R Z7320 u16 16) u80 80),Z1420,Z1420⟩,(R u45 Z2308 45),Z3460⟩,⟨⟨Z565,(R (R Z5617 u26 26) u90 90),Z565,Z565⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R Z7455 u94 94),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,(R u49 Z2578 49),Z3861⟩,⟨⟨Z993,(R (R Z6242 u16 16) u80 80),Z993,Z993⟩,⟨(R Z1965 u6 6),Z7683,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u126 Z2778 126),Z4791⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5224 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1207,Z6815,Z1207,Z1207⟩,(R Z2203 u110 110),Z3093⟩,⟨⟨(R Z347 u87 87),(R (R Z5431 u26 26) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1456,(R (R Z7341 u16 16) u80 80),Z1456,Z1456⟩,(R u45 Z2334 45),Z3599⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5644 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1779,Z7507,Z1779,Z1779⟩,Z2647,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨Z1009,(R (R Z6282 u16 16) u80 80),Z1009,Z1009⟩,⟨Z2029,(R Z7783 u94 94),Z2029,Z2029⟩,Z2840,(R (R Z4832 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,Z5248,Z165,Z165⟩,⟨Z1242,(R (R Z6855 u64 64) u94 94),Z1242,Z1242⟩,(R u107 Z2232 107),(R u126 Z3185 126)⟩,⟨⟨Z386,(R Z5521 u87 87),Z386,Z386⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z7384 u16 16) u80 80),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u113 Z2507 113),Z3684⟩,⟨⟨(R Z776 u95 95),Z5747,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1850,(R Z7598 u94 94),Z1850,Z1850⟩,Z2674,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨Z1040,Z6428,Z1040,Z1040⟩,Z2057,Z2874,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4966 u26 26) u87 87) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z6764 u16 16) u80 80),Z1108,Z1108⟩,Z2084,Z2946⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5328 u87 87),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1390,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1390,Z1390⟩,(R u107 Z2271 107),Z3337⟩,⟨⟨(R u43 Z519 43),(R (R Z5599 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u63 (R u31 Z1590 31) 63),Z7418,(R u63 (R u31 Z1590 31) 63),(R u63 (R u31 Z1590 31) 63)⟩,(R u113 Z2549 113),Z3799⟩,⟨⟨Z970,Z6012,Z970,Z970⟩,⟨Z1887,(R Z7651 u64 64),Z1887,Z1887⟩,Z2750,(R (R Z4771 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5026,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u31 Z1159 31),Z6789,(R u31 Z1159 31),(R u31 Z1159 31)⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3045 107)⟩,⟨⟨Z308,Z5367,Z308,Z308⟩,⟨Z1430,(R (R Z7325 u16 16) u80 80),Z1430,Z1430⟩,(R u109 Z2319 109),Z3489⟩,⟨⟨Z589,(R (R Z5621 u26 26) u90 90),Z589,Z589⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7468,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2603 113),Z3866⟩,⟨⟨Z997,(R (R Z6250 u16 16) u80 80),Z997,Z997⟩,⟨(R u70 Z1982 70),(R Z7736 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u63 Z2795 63),Z4809⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5232 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1213,Z6824,Z1213,Z1213⟩,(R u43 Z2213 43),Z3099⟩,⟨⟨(R Z351 u87 87),Z5477,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1460 u90 90),(R (R (R Z7353 u16 16) u80 80) u94 94),(R Z1460 u90 90),(R Z1460 u90 90)⟩,Z2435,Z3632⟩,⟨⟨(R u109 Z659 109),Z5657,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),Z7527,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2659,(R Z4200 u87 87)⟩,⟨⟨Z1020,Z6304,Z1020,Z1020⟩,⟨Z2044,(R (R Z7790 u64 64) u94 94),Z2044,Z2044⟩,Z2846,Z4838⟩⟩,⟨⟨⟨Z175,Z5261,Z175,Z175⟩,⟨(R Z1248 u87 87),Z6870,(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u107 Z2236 107),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u70 Z395 70),(R Z5532 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1517 u94 94),(R (R Z7389 u16 16) u80 80),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2511 113),Z3708⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5780,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R Z7603 u94 94),Z1862,Z1862⟩,Z2679,(R (R Z4438 u26 26) u90 90)⟩,⟨⟨Z1068,Z6474,Z1068,Z1068⟩,Z2061,Z2878,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4980 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1127 70),(R (R Z6772 u16 16) u80 80),(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2090,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z5340 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1407 u95 95),(R (R (R Z7298 u16 16) u80 80) u94 94),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u107 Z2275 107),Z3388⟩,⟨⟨(R u107 Z547 107),(R (R Z5604 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u31 Z1626 31),Z7429,(R u31 Z1626 31),(R u31 Z1626 31)⟩,(R u113 Z2553 113),Z3825⟩,⟨⟨(R Z983 u87 87),Z6116,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z7659 u64 64) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u126 Z2768 126),Z4776⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5195 u26 26) u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u31 Z1163 31),Z6801,(R u31 Z1163 31),(R u31 Z1163 31)⟩,Z2176,Z3067⟩,⟨⟨Z323,Z5378,Z323,Z323⟩,⟨(R Z1434 u26 26),(R (R Z7330 u16 16) u80 80),(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨(R Z612 u80 80),(R (R Z5627 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1742,Z7475,Z1742,Z1742⟩,(R u113 Z2613 113),Z3881⟩,⟨⟨Z1001,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1001,Z1001⟩,⟨Z1996,Z7757,Z1996,Z1996⟩,Z2810,(R Z4816 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5238 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1217,Z6843,Z1217,Z1217⟩,(R u43 Z2223 43),Z3103⟩,⟨⟨Z360,(R (R (R Z5511 u26 26) u87 87) u90 90),Z360,Z360⟩,⟨Z1464,(R (R (R Z7364 u16 16) u80 80) u94 94),Z1464,Z1464⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3641⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5721,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u107 Z1819 107),Z7568,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2663,(R (R (R Z4372 u26 26) u87 87) u90 90)⟩,⟨⟨Z1027,Z6328,Z1027,Z1027⟩,⟨Z2049,Z7819,Z2049,Z2049⟩,Z2853,Z4864⟩⟩,⟨⟨⟨Z182,Z5270,Z182,Z182⟩,⟨(R Z1252 u87 87),(R (R Z7056 u16 16) u80 80),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u107 Z2240 107),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z5555 u87 87),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u63 (R u31 Z1576 31) 63),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u63 (R u31 Z1576 31) 63),(R u63 (R u31 Z1576 31) 63)⟩,(R u113 Z2515 113),Z3733⟩,⟨⟨(R Z904 u26 26),Z5797,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1869,Z7614,Z1869,Z1869⟩,(R u49 Z2694 49),(R (R Z4456 u26 26) u90 90)⟩,⟨⟨(R Z1090 u87 87),Z6486,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2065,Z2882,(R (R Z4924 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4988 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1137 70),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2095,(R Z2996 u90 90)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z5344 u26 26) u90 90),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1411 u95 95),(R (R Z7307 u16 16) u80 80),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u45 Z2298 45),Z3432⟩,⟨⟨(R u107 Z556 107),(R (R Z5610 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1669,Z7448,Z1669,Z1669⟩,(R u113 Z2557 113),Z3847⟩,⟨⟨Z989,Z6186,Z989,Z989⟩,⟨(R u109 Z1936 109),Z7678,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2773,Z4787⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5204,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z6811,Z1167,Z1167⟩,Z2196,Z3083⟩,⟨⟨Z333,Z5399,Z333,Z333⟩,⟨Z1446,(R (R Z7337 u16 16) u80 80),Z1446,Z1446⟩,(R u109 Z2327 109),Z3510⟩,⟨⟨(R Z616 u80 80),(R (R Z5635 u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1771,Z7483,Z1771,Z1771⟩,Z2626,(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z1005,(R (R Z6272 u16 16) u80 80),Z1005,Z1005⟩,⟨(R Z2020 u47 47),(R Z7776 u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R (R Z2835 u87 87) u127 127),(R (R Z4828 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z5242 u26 26) u90 90),Z158,Z158⟩,⟨Z1221,(R Z6850 u94 94),Z1221,Z1221⟩,(R u107 Z2227 107),(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5515 u26 26) u87 87) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u31 Z1468 31),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u31 Z1468 31),(R u31 Z1468 31)⟩,(R (R Z2484 u80 80) u110 110),Z3656⟩,⟨⟨(R Z772 u80 80),Z5729,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1837,(R Z7588 u94 94),Z1837,Z1837⟩,Z2669,(R Z4410 u87 87)⟩,⟨⟨Z1033,(R Z6348 u64 64),Z1033,Z1033⟩,⟨Z2053,Z7834,Z2053,Z2053⟩,Z2867,Z4872⟩⟩,⟨⟨⟨Z188,Z5282,Z188,Z188⟩,⟨(R Z1302 u90 90),Z7072,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u43 Z2247 43),(R u126 Z3304 126)⟩,⟨⟨(R u78 Z486 78),(R (R Z5589 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u63 (R u31 Z1582 31) 63),Z7401,(R u63 (R u31 Z1582 31) 63),(R u63 (R u31 Z1582 31) 63)⟩,Z2522,Z3759⟩,⟨⟨(R Z930 u90 90),Z5819,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1876,Z7623,Z1876,Z1876⟩,(R u113 Z2714 113),Z4566⟩,⟨⟨Z1095,(R Z6586 u94 94),Z1095,Z1095⟩,Z2069,Z2886,Z4928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17101 ok17101)
