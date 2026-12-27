import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s9458 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 2089183) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2080563207) (lf 8389615675) (lf 2080563207) (lf 2080563207)) (node (lf 12416614568) (lf 1098966279404814348) (lf 12416614568) (lf 12416614568)) (lf 123709085524113)) (node (node (lf 22541666230281) (lf 7047258149) (lf 22541666230281) (lf 22541666230281)) (node (lf 221203) (lf 9408965512754617893054) (lf 221203) (lf 221203)) (node (lf 11953940561512800755716) (lf 134153036365940) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 974871)) (node (node (lf 1171471) (lf 15906726059) (lf 1171471) (lf 1171471)) (node (lf 423372451913842702) (lf 3187075) (lf 423372451913842702) (lf 423372451913842702)) (lf 8560226109437932765320) (lf 729113)) (node (node (lf 5704458261) (lf 68727329169461) (lf 5704458261) (lf 5704458261)) (node (lf 1417385) (lf 1523770) (lf 1417385) (lf 1417385)) (lf 3468348217263261270030) (lf 794717))) (node (node (node (lf 1409359877) (lf 53332622934104) (lf 1409359877) (lf 1409359877)) (node (lf 1253401) (lf 17114816747) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 101167016443954) (lf 103916399665325) (lf 103916399665325)) (lf 1728659)) (node (node (lf 110511187370119) (lf 15906676933) (lf 110511187370119) (lf 110511187370119)) (node (lf 10671579275) (lf 2064608) (lf 10671579275) (lf 10671579275)) (lf 117111747289221) (lf 1777815)) (node (node (lf 10671497359) (lf 1135037413527748780) (lf 10671497359) (lf 10671497359)) (node (lf 8191210140627843104918) (lf 1179664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5302214667) (lf 15101272265)) (node (node (lf 83418980840614172431630340) (lf 1135041812513980628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1378133375302656018) (lf 1671244) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 8781650092566125297806) (lf 1024093))) (node (node (node (lf 10000375941) (lf 15101206689) (lf 10000375941) (lf 10000375941)) (node (lf 48380189523976) (lf 68727664967788) (lf 48380189523976) (lf 48380189523976)) (node (lf 4228341791) (lf 129754721419372) (lf 4228341791) (lf 4228341791)) (lf 9003002018649834406084)) (node (node (lf 110511187435657) (lf 1908841) (lf 110511187435657) (lf 110511187435657)) (node (lf 1744994316) (lf 3293461) (lf 1744994316) (lf 1744994316)) (lf 13893181639) (lf 2023575)) (node (node (lf 44531361882121) (lf 17114718415) (lf 44531361882121) (lf 44531361882121)) (node (lf 123705863954585) (lf 1376296) (lf 123705863954585) (lf 123705863954585)) (lf 59928551710733) (lf 761883)) (node (node (lf 99516071190661) (lf 2023543) (lf 99516071190661) (lf 99516071190661)) (node (lf 133053390676114) (lf 2064508) (lf 133053390676114) (lf 133053390676114)) (lf 53331750412305) (lf 14832804045))) (node (node (node (lf 7231862348606289805445) (lf 1925349) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7969822190145161576596) (lf 9335178535360133824700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325179) (lf 114361827065936) (lf 17114325179) (lf 17114325179)) (lf 974937)) (node (node (lf 5167521805) (lf 128108541313192) (lf 5167521805) (lf 5167521805)) (node (lf 6174179340) (lf 3350935) (lf 6174179340) (lf 6174179340)) (lf 3246987285079943315464) (lf 794713)) (node (node (lf 7748434236364146507923) (lf 8389566549) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 123156108132496) (lf 109962706092076) (lf 123156108132496) (lf 123156108132496)) (lf 3394561239868911419404) (lf 4501428942933141831706)) (node (node (lf 1237015) (lf 7919698008) (lf 1237015) (lf 1237015)) (node (lf 134702859460787) (lf 103364831543304) (lf 134702859460787) (lf 134702859460787)) (lf 123709085573325) (lf 1040479)))) (node (node (node (node (lf 1138821) (lf 1826975) (lf 1138821) (lf 1138821)) (node (lf 10268893331) (lf 8523833451) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 103364831641620) (lf 1531963) (lf 1531963)) (lf 941365585509941392)) (node (node (lf 40133852274697) (lf 7315693605) (lf 40133852274697) (lf 40133852274697)) (node (lf 221195) (lf 17114833121) (lf 221195) (lf 221195)) (node (lf 117111747322053) (lf 1099005863165591656) (lf 117111747322053) (lf 117111747322053)) (lf 1777875)) (node (node (lf 43432789811215) (lf 68726792233005) (lf 43432789811215) (lf 43432789811215)) (node (lf 88521357615247) (lf 94567664025616) (lf 88521357615247) (lf 88521357615247)) (lf 8560262142083443769480) (lf 15101272277)) (node (node (lf 3556941829) (lf 134706483601589) (lf 3556941829) (lf 3556941829)) (node (lf 1417361) (lf 113263120072776) (lf 1417361) (lf 1417361)) (lf 4058707078566841466894) (lf 761941))) (node (node (node (lf 2483200005) (lf 53332622901328) (lf 2483200005) (lf 2483200005)) (node (lf 13745371906056) (lf 17114816699) (lf 13745371906056) (lf 13745371906056)) (node (lf 139100906021045) (lf 103366039699506) (lf 139100906021045) (lf 139100906021045)) (lf 1744981)) (node (node (lf 84122371432581) (lf 16443547845) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550660251) (lf 3293443) (lf 12550660251) (lf 12550660251)) (lf 954875284611965060) (lf 1728663)) (node (node (lf 13892837519) (lf 1957999) (lf 13892837519) (lf 13892837519)) (node (lf 8191210140627843104910) (lf 1245208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 13893214411) (lf 15101272217)) (node (node (lf 99516071190675) (lf 1135041812513980596) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816485367955) (lf 1687630) (lf 102816485367955) (lf 102816485367955)) (lf 1712209) (lf 15101305045))) (node (node (node (lf 13221601413) (lf 8302034753247350751392) (lf 13221601413) (lf 13221601413)) (node (lf 48380189507592) (lf 68727664967772) (lf 48380189507592) (lf 48380189507592)) (node (lf 8523341883) (lf 130854233047150) (lf 8523341883) (lf 8523341883)) (lf 8117540287063797563540)) (node (node (lf 110512261243017) (lf 7047028777) (lf 110512261243017) (lf 110512261243017)) (node (lf 50579279872012) (lf 3178789) (lf 50579279872012) (lf 50579279872012)) (lf 15503794375) (lf 6510288981)) (node (node (lf 114908697059465) (lf 16443662515) (lf 114908697059465) (lf 114908697059465)) (node (lf 123705863954577) (lf 112161460944936) (lf 123705863954577) (lf 123705863954577)) (lf 59928820162629) (lf 1007691)) (node (node (lf 117108257235077) (lf 1040503) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 2080894) (lf 1482805) (lf 1482805)) (lf 53331750395921) (lf 16980353237))) (node (node (node (lf 1122313) (lf 1990885) (lf 1122313) (lf 1122313)) (node (lf 7969822190145161576584) (lf 572024230804963390) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551866527) (lf 127555966599272) (lf 140200551866527) (lf 140200551866527)) (lf 729111)) (node (node (lf 5167751181) (lf 128108407095464) (lf 5167751181) (lf 5167751181)) (node (lf 423355409148067854) (lf 3342661) (lf 423355409148067854) (lf 423355409148067854)) (lf 3837319128084159971336) (lf 6510288921)) (node (node (lf 1220629) (lf 8389566517) (lf 1220629) (lf 1220629)) (node (lf 10773348927599370608644) (lf 1474612) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 114912724082885) (lf 1810587)) (node (node (lf 1677910035) (lf 7785480280) (lf 1677910035) (lf 1677910035)) (node (lf 134702859493557) (lf 101165808320524) (lf 134702859493557) (lf 134702859493557)) (lf 123709085573321) (lf 778271)))) (node (node (node (node (lf 1138823) (lf 1843297) (lf 1138823) (lf 1138823)) (node (lf 10671562903) (lf 8523833403) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 101166076919844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 696403)) (node (node (lf 40134926016521) (lf 7852564549) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959676955) (lf 2081020) (lf 3959676955) (lf 3959676955)) (node (lf 117111478853765) (lf 1099008062188847212) (lf 117111478853765) (lf 117111478853765)) (lf 1777863)) (node (node (lf 87420906365067) (lf 1135037413930598604) (lf 87420906365067) (lf 87420906365067)) (node (lf 105014166282383) (lf 102264245534736) (lf 105014166282383) (lf 105014166282383)) (lf 8560262142083443753096) (lf 14564368585)) (node (node (lf 5704425477) (lf 139104664330421) (lf 5704425477) (lf 5704425477)) (node (lf 1384593) (lf 1638472) (lf 1384593) (lf 1384593)) (lf 8781650092566125297862) (lf 8389369933))) (node (node (node (lf 10000343173) (lf 15101305041) (lf 10000343173) (lf 10000343173)) (node (lf 396330512580509704) (lf 2072701) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 138551150149804) (lf 12617973920) (lf 138551150149804) (lf 138551150149804)) (lf 3394597273064513765396)) (node (node (lf 92919001325701) (lf 15369543845) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550627475) (lf 3318163) (lf 12550627475) (lf 12550627475)) (lf 1026932878649892996) (lf 2023623)) (node (node (lf 44531361898509) (lf 17114718443) (lf 44531361898509) (lf 44531361898509)) (node (lf 8191210140077751713934) (lf 1294366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 13758980235) (lf 14564270233)) (node (node (lf 117108257235091) (lf 1135041812513849524) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213615283) (lf 1736788) (lf 133603213615283) (lf 133603213615283)) (lf 44535523155985) (lf 15101305037))) (node (node (node (lf 11074183301) (lf 1594336947366314084) (lf 11074183301) (lf 11074183301)) (node (lf 6789122479188201341064) (lf 68727664902236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341855) (lf 134152767930484) (lf 8523341855) (lf 8523341855)) (lf 9003002018649834406036)) (node (node (lf 5167489035) (lf 128108608430249) (lf 5167489035) (lf 5167489035)) (node (lf 6174228500) (lf 3162419) (lf 6174228500) (lf 6174228500)) (lf 13490512007) (lf 729173)) (node (node (lf 114908697043081) (lf 2007157) (lf 114908697043081) (lf 114908697043081)) (node (lf 123705863905425) (lf 112161729380396) (lf 123705863905425) (lf 123705863905425)) (lf 59928551661581) (lf 614427)) (node (node (lf 117110136316053) (lf 7919796328) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (lf 53331750363153) (lf 794719))) (node (node (node (lf 13745036271623) (lf 1990891) (lf 13745036271623) (lf 13745036271623)) (node (lf 7969822190145161560200) (lf 572024230268092478) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 129754989854828) (lf 17114325151) (lf 17114325151)) (lf 679959)) (node (node (lf 918828891648401546) (lf 16040960235) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 423372451913875478) (lf 3318163) (lf 423372451913875478) (lf 423372451913875478)) (lf 114912455598217) (lf 729161)) (node (node (lf 5704425491) (lf 7852564533) (lf 5704425491) (lf 5704425491)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 130306155323589) (lf 9224371956932425629850)) (node (node (lf 2080579607) (lf 2056315) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 103364831576076) (lf 134702591025317) (lf 134702591025317)) (lf 123709085556937) (lf 1843423)))) (node (node (node (node (lf 80273610948740) (lf 436900847076180048) (lf 80273610948740) (lf 80273610948740)) (node (lf 10268893319) (lf 16980598971) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 103365100175396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1745107)) (node (node (lf 84122371432583) (lf 16443613413) (lf 84122371432583) (lf 84122371432583)) (node (lf 10671579283) (lf 2080992) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 1062963873617641552) (lf 125908377247941) (lf 125908377247941)) (lf 2023641)) (node (node (lf 87420906365063) (lf 1135037413930401964) (lf 87420906365063) (lf 87420906365063)) (node (lf 8191075032088930599054) (lf 112159850332176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5302231115) (lf 14564368537)) (node (node (lf 5704687637) (lf 134705544077493) (lf 5704687637) (lf 5704687637)) (node (lf 11544101008) (lf 113263388508236) (lf 11544101008) (lf 11544101008)) (lf 8191291231262545068174) (lf 761933))) (node (node (node (lf 13221568645) (lf 15101304993) (lf 13221568645) (lf 13221568645)) (node (lf 48380189523988) (lf 68727732084845) (lf 48380189523988) (lf 48380189523988)) (node (lf 1564735) (lf 127555698163816) (lf 1564735) (lf 1564735)) (lf 4280059004650550607892)) (node (node (lf 92919001391241) (lf 7449944167) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550627467) (lf 3326211) (lf 12550627467) (lf 12550627467)) (lf 5302198343) (lf 1630359)) (node (node (lf 44531361898505) (lf 17114718439) (lf 44531361898505) (lf 44531361898505)) (node (lf 88521357598865) (lf 94569274638376) (lf 88521357598865) (lf 88521357598865)) (lf 1679437) (lf 1007709)) (node (node (lf 117110136283283) (lf 1135041811574325428) (lf 117110136283283) (lf 117110136283283)) (node (lf 133052988022930) (lf 1835104) (lf 133052988022930) (lf 133052988022930)) (lf 44535523123217) (lf 16980386013))) (node (node (node (lf 13221798021) (lf 1892581) (lf 13221798021) (lf 13221798021)) (node (lf 7969714099905612644488) (lf 68727262249052) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325087) (lf 107764757299268) (lf 12819325087) (lf 12819325087)) (lf 9003002017000365523092)) (node (node (lf 3020038157) (lf 128108474212521) (lf 3020038157) (lf 3020038157)) (node (lf 6174228492) (lf 3309875) (lf 6174228492) (lf 6174228492)) (lf 1646665) (lf 5973385241)) (node (node (lf 3422724115) (lf 7852679221) (lf 3422724115) (lf 3422724115)) (node (lf 88521290481808) (lf 1409068) (lf 88521290481808) (lf 88521290481808)) (lf 3984911095072614334532) (lf 1007643)) (node (node (lf 117110136283269) (lf 7919796312) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025331) (lf 112163608428616) (lf 134702591025331) (lf 134702591025331)) (lf 114912858317001) (lf 778319))) (node (node (node (lf 13745036271621) (lf 133056612319460) (lf 13745036271621) (lf 13745036271621)) (node (lf 253979) (lf 572022031244836926) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 130854501482606) (lf 1613893) (lf 1613893)) (lf 581655)) (node (node (lf 918828891648401540) (lf 16846266603) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 423372451913875470) (lf 3309923) (lf 423372451913875470) (lf 423372451913875470)) (lf 7969930299079227113608) (lf 5973286937)) (node (node (lf 3556974613) (lf 7852433461) (lf 3556974613) (lf 3556974613)) (node (lf 59926403915789) (lf 113262180548666) (lf 59926403915789) (lf 59926403915789)) (lf 114912724033677) (lf 6510321749)) (node (node (lf 2080563219) (lf 8523849851) (lf 2080563219) (lf 2080563219)) (node (lf 101716973658265) (lf 1062937482385784844) (lf 101716973658265) (lf 101716973658265)) (lf 123709085556881) (lf 1827023)))))
set_option maxRecDepth 524288 in
private def p9458 : Prog := (q (q (ReplayFast.packedGroup 6 0x704161805b048e09540b681eb0386016c0c98219048e099c09e821702d603cc09d80f5061a0bec18281ab01f200ec00581df061103d60e1824701ee07ac0e180f3048e04f413380fd01f60bf409d830706160c0c01d81fd0639003e0f4809f03f60d040ce800f016e020414780f4806700cc152410d85ee08cc16940a584760532019c03305b5019e0218081017500ce154803305e1018e03e803e8067096c05282e104b6019c01981f70642043412d8183062900ce0f4809f00c6027c0f48151042e0484164812f02fa05ec1738043017602d403c8032825f054408782c9042e05ac097817905d104be04f812f033606f413682e2825f096c17282eb025e058c125821502db09c413b412182420b2a0b1c04302c5054610b817f05d103d60f281d902a20a52033c2db055203d4033809f03ce05b417a811100c709a4031416d81ea096c05282e0801f003c10e81ce81eb03d416d400f83ca003a07ac2a50552019c10b82f102da043c0f2809f024203d40c0807f059103d612d80f50496085413882e5037a09da07ac0f504a20c7c189810d0307038408040f5842e07940a7818301ea02d410a805b034a0b2a07ac1c3042e07940a780b500b609bc1238219045609ac12980f5021a0944071818282db096c040820a8243027c14d40818336075203fc039016d018e04f81c30682068413b8227016900d60f3809f04e604540b6826100ee095c12e807f01020a0c14280b5016e09e41178063006a074a033c06705d900ce02d803280cf0b6c0ca812105ba06d4033412184be04820b6c2730362066c13b40a5814a04440b6826983360d020b6c111014a07541a0416782da059a122c1c3048d04c60e4813102f604fa09ec1c3002204f201fc023007d089e02d8255048d087608f8255049d082e0f2827a827b070c123820b04dd04b609e800d0259086e113821b043a0912113c22704d1081e13982f2827704ec10382448533090c192427b8682075c19c4275839205ec15a41ab83560c42130c273036304541a081d700ed06ae1088326834f071c036826081d706d413d405981d601620d2c1a703620ca202cc08300b1068e0d181ab0131024e0d280928067073404b8099006604020ccc275033209ea017c0ff005d032e08b80ca84df070c1374195836a065214bc0ab018d0a46067808501360114013424f838607ac127428983420d02137c1eb0325073e14881cf052d08f601e80da83fb002c0efc03d0459074610081fd054d06ce0d981de838b072c06a8188827708f412240b985aa0b3a058c03b006e0b1a00bc0b103a202e200ac015002e064a047c1c1011d004e0e2813a802300440098192819702ac06540f586160c0c07a8306846f07240c08142846b00e40f380b6840f0a24101412184b20b72000c121053e00020efc1df040d087e11a8237043d09b602180ba842b0a2c10141bf850e042c14c402f805e02520acc03902b1065e009812c827306fc12a8197023e085409c41d5834209da0acc1e7016607540ac40cd8156033210ac19f0121082e115812c82cb052c0b241f784de086c13641e183aa05820e9c2ab042906ee0f480a882af07840dd400f82ae074c14a400d801a003c0c941338266087a033c1e300cd02fe0fd80be83eb07d4105416183ee058205dc1fb017503060fd80c083f307e414e416383ee058a14fc2b90575085615f821480030abc00041bb8376081e0fa8206832307140f88190850b07e414f418983fa0cd202cc18900b1084e0fe8212832f061c0cb4193830e064a0b4c1ff02d105960ff81648407080415040c78406031a065c2030195076e0e481da84c3020c04b40cd84060332022c2030089076e0fe81ed02fa084a0cac26103d2019a0c6c0610115044e0fc8285022504760e381948193080c0ed811d019106160c2818c8583078c03082c0817b07ec05e81a104f10b5611982d8831f078c0c7406780ce063a15ec11504e607ec03e833c8557000415e82aa832b09940ca42c380fa023a0a6c14d03b906be161803905a9024e0d780968117024c0cd808a855b07f406882ac8493075c0e780b48323061c0c8413b830e0922012c233037a0094097816f027508260fa820883e706dc1954195830e07cc0ca434183f602f219bc18703290ac603e82b0853707a419b407783f20a6a037c07700de001a19fc14b03b901c60388006867b02f40eb829a86770a0419cc25b05250cb60f481c104b20cb2089c27302260a6a013c02b004e001a195c061011d08260dc81e10411046e101811b0655065603a8194866f017c05a4247830e091a19ac1ed02fe084a199c203055b045c1564331830e07c40ca432f830e06520c8c1230321093e0c38190849b0934127821e865b01840c740a985020a4a022c0a9008a031a160c1b7031f06140c742b58262050a158c1fb0222029405e42ad810a0caa10bc1fd042d09260f88123032500fe0e08090807b08e41594003807a000c01f424783d60652077c0f704a603ba09ac135000d08ee05780ad000d08e616082b4845b015c0744219802e08b4096406980d20ab4158400b8446002c06d421783d6070c10941a9848e0864124417783fa07240c08212828b08ec10b8238828305140d2814082cf051c0ac409d83fe04c40a5817702cd025604e81a901290cae05580c88653025c04c802f0201) (ReplayFast.packedGroup 6 0x28405182250001009e12a81c90426097c06280c305460b6c179811305c20a1c08581bf020a0174076821f0282050c1148132804b003401282ec803300341768019004b000c0c682ca8033003417680250592000c165802305ca007400f801b00320bbc00682ed036e01840f180050082067c03d8185023e089409882eb02c2051c0a48000804b000c0f982ca803300340d982ec801b0014006804b0031001e0ba8173000d006600182cb05de0b2401b81568013095400182cb032207c4004400d84aa091402d801704aa0b2401c82e903220b94122805b0592000c00c82ca800b095400182cb05920014006824500b6005c01c82e903220b9400cc0230115005612c82f0801b0014176825905e20bb415182f302260b8400c80030596018403c808e80130b94011813900b6022a003c2e903220b92002c2ef0592001c03240038012003400182f3004a0bbc00282cd02260ccc170400d801a0344016400d801a0b3406c8005813e000c1798115001a0b2400282db00b20d0405f824b0336010402182eb005200d4174400d84120bbc00281cb03de0354109802f059a0054039400980060a92002c00505c2000c08982f2800b003401282ef0396002401380d500560b340428055008a00140238071012d00ae06a802e804f0094177800900060bcc1648027059a045404f806705e20474015804305d605e4174803905da078c05b402b813e02fa013c025055a0bba012c003040a0a9a00cc1170199001e003817505c9004602482e08013002400182a68013000c0e5801105920354004401180060bcc00880d1059a045404f801905d2016405f824b0082010c03a40198022034416681e700fd00460e580030013084c0f782a4800f05cc01b809d05d1001604280cf008a014c0134003805a000c04281cb01a20a8c08d82f105c200140648212800b08340f481bb0676095412c806905b5000e166820905de000c03b82c880070b34001803304120bbc002809f05460bc40f480bf009a02da002c003059a00cc10482ef013e001411a82e8800b027c02b80bf05d60104128802880070824177800305460bc2001c08305920a2c166820905de027c100828d03d2000c108820f010e0bac03f82e904da068400282e5004a006416b40058012061c0098011024601b40158005000d002600482ec804b009407082d080ff027c03f4087859a08241778083051a000c10882c9013e04640f4828b04a2080c0d6816500fe0ba2041c2cd04120bbc03bc0d50546000a034c06905d901d601482ea809301240654055810a034414b402982f20152003c1cd026a001c014813e80e7021404d829100a7014c05380c680df08ac0cb406b81a605da034c1c7066d019e13f8115013e0d040d0807680cb06e40fa4063838209da02ec241047e041a02cc1f9050a075c14440578086030405f819f03c101560a58168806f05c4175403183fe0cfa017c0e505a2000c0178137028a08cc1878101006206f4119809f017a00ce08882e08063042c18d402f805a000c0f7817705c90036035800c805b0824177401581ca0402008c1cd00e60042007c2650489003605680588007000c178400b83ce00ec05b400984b206d413b40038552000c0f4800f039600cc00481ed038a084c0bc800b04b202a412c809f058a019c16f400b839607a417682e100ea0cc412a80a88013002412c81e901520b82004c00f00660bb410b81e90396022407981eb00ea09bc197822b04aa098c09681a7012a03c407d80a90011000e0068259036a003c019818f00ca017402d800303b60714152828b002a0c84016800b061900b608180dd061a03cc07f80f701fa05141858307063603a4110823c802b072c0f6821302f207140ed81d10212002c0d18099012a020c0438015005a00ae0528006802b0b4417582e5004a0b22005c0ff01cd000e019800f001a062c12c8063036a063c02d805d00ca040c01b801500060424190800b061900560c5825900c600bc00a8095006200ac0a2812b00aa042418e831906360c5c0a9810c80ab0ba4188803d84860b5a00ac02f04b2062c00a8031012608dc11880ea806f062c12c8063036a063c02d805d00ca00dc04a803d0006042418640038006015a01ec18b030200bc0158055025600f2031c21b03520424190403d807a042402bc2d705d2090c01d82fe807b051418e831b05fa0c5c0aa810c806f040c07f80150302002c190810900060c0405881ae801703cc10d80f701fa03ec1858307063a03a411c82b30016090c17440158206051400a83210646042408681a9053202e200ac14501e6086c07b80fd01f60c2c183831d063603a4111810d0472090c15980da801b0bb4019800f03a2061c10b81eb00ea0054152826f0516056c0ee80ad042e01d4137815d02be072c0f5832f020600dc04c8087001900de07980fb01de03f41858303063a0bf4183805701d2037c01e800a802b003c01980f30112040c03a821703d6072c137832f045604b404a80fb034e03bc004c30b05f20c0c1168057001201a415b400f801e005407a4019806e02da00ac2cb042e05fc0ed82c900c60b92006c0af047601bc094800d0029003e00782a4802304940068011002b005400c400f801e03d6165832d05d9003e174800f013e08d4164400f842e06040b581c30066003c08781110596)) (q (ReplayFast.packedGroup 4 0xb04176400584120bbc0008003059600140f482f10546081c0314005800a0824177800100060b2c031820705460a4c1784005800e0b6c10482ef000600140b5821701ae09f40eb81eb030e0014164823504920ba402d800f00260bc4172828102de0b8417580ab0061001e002800305960b2402f801700a2022a002c00500060b2c0e0801900020b240cc8063010208c410382c1007e023c04882a305da0b9402d801b05e209bc009827503d2047c174816705d5001600282c900720ba400182cb0032000400d802305ca05f40cc82310582050409182ec800b000c16581c100020204048400180060b2c00380150592000c165800900460b940038001059a095400282e901ae076a002c09f00060b2c01c801f000a0bb2004c00700020b3412a82c9001a0bb400482e9003a007e1278245023e016c0ac401d800e006600182cb002b055c1774009859200041668007001a0024176400d80060b2c03e8014800f00041668003059601f4164800d000e0bb400ac061036e0232003c2c904aa00040b58003000e0bbc0e181eb01ae084a006c09f00060b2c03e804f017500160f180610165000616480030596001400682ed0032009400d801f0046008400e805105a20054172816b00020bbc0f780268003000c16581b700c205cc0f180b3030a) (q (ReplayFast.packedGroup 2 0x1400182cb0552070c1788001000e0ba40c480d3059a0a94158809f05c20a6c16d828b013e01f41a0810f038207a405a805b04de0914093825504c609340b68202800f0bc416b82a9029e00f40d4803b029e07ac000800b002e027c02d82cd04de0914069806b00de0bfa002c0e30003000400182cb000a) (ReplayFast.packedGroup 1 0x2820905de000415182f28003000c1658001057a0b32000c20905de000406981130021001600182cb000a0bb419682f0800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9458 : (runProg 5 (evenMask 217) (s9458,get4 s9458 0) p9458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h64 h78 h87 h88 h91 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4497 u27 27) u56 56) u91 91) u120 120)
  have u81 := (R (R (R (R Z4498 u27 27) u56 56) u91 91) u120 120)
  have u33 := (R (R (R (R Z4499 u27 27) u56 56) u91 91) u120 120)
  have u97 := (R (R (R (R Z4500 u27 27) u56 56) u91 91) u120 120)
  have u14 := (R (R (R (R (R Z5134 u27 27) u56 56) u78 78) u91 91) u120 120)
  have u32 := (R (R (R (R (R Z5668 u27 27) u56 56) u91 91) u96 96) u120 120)
  have u60 := (R (R (R (R (R Z5702 u27 27) u56 56) u91 91) u120 120) u124 124)
  have u160 := (R (R u32 (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s9458 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u109 (R u107 Z2420 107) 109),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u43 Z530 43),(R u45 Z3115 45),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R Z6930 u16 16),(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,Z2093⟩,⟨⟨Z158,(R u49 Z2526 49),Z158,Z158⟩,⟨(R u45 (R u14 Z625 14) 45),Z3263,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1754 u33 33),(R (R Z7368 u16 16) u30 30),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u43 Z2224 43)⟩,⟨⟨Z300,(R u113 Z2714 113),Z300,Z300⟩,⟨(R (R Z749 u16 16) u143 143),Z3866,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,Z1886,(R u60 (R u43 Z2252 43) 60)⟩,⟨⟨(R u14 Z472 14),Z2965,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R (R (R Z5659 u27 27) u56 56) u91 91) u120 120),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R Z2018 u167 167),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z2458 u16 16) u64 64) u176 176),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z565,(R u109 Z3145 109),Z565,Z565⟩,⟨Z1550,(R (R Z7343 u16 16) u28 28),Z1550,Z1550⟩,(R u109 (R u107 Z2141 107) 109)⟩,⟨⟨Z176,(R u113 Z2554 113),Z176,Z176⟩,⟨(R u109 Z659 109),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1775,(R u107 Z2230 107)⟩,⟨⟨(R u87 Z334 87),(R Z2786 u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z773,(R (R (R (R Z4845 u27 27) u56 56) u91 91) u120 120),Z773,Z773⟩,(R u45 Z1905 45),(R u107 Z2273 107)⟩,⟨⟨Z483,(R Z2993 u124 124),Z483,Z483⟩,⟨(R (R Z1275 u17 17) u27 27),(R (R (R (R Z5683 u27 27) u56 56) u91 91) u120 120),(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,Z2046,(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z2481 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z3180 u30 30) u64 64) u190 190),(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,⟨(R u32 Z1575 32),(R (R Z7358 u16 16) u28 28),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2202⟩,⟨⟨Z185,Z2628,Z185,Z185⟩,⟨(R (R (R (R u14 Z692 14) u16 16) u30 30) u142 142),Z3418,(R (R (R (R u14 Z692 14) u16 16) u30 30) u142 142),(R (R (R (R u14 Z692 14) u16 16) u30 30) u142 142)⟩,(R u107 Z1815 107),(R u107 Z2240 107)⟩,⟨⟨Z366,(R u87 Z2833 87),Z366,Z366⟩,⟨Z810,(R (R (R (R Z5359 u27 27) u56 56) u91 91) u120 120),Z810,Z810⟩,Z1953,(R u45 Z2301 45)⟩,⟨⟨Z499,Z2999,Z499,Z499⟩,⟨(R (R Z1306 u81 81) u91 91),(R (R (R (R Z5703 u27 27) u56 56) u91 91) u120 120),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,Z2058,(R u109 Z2360 109)⟩⟩,⟨⟨⟨Z87,(R u113 Z2507 113),Z87,Z87⟩,⟨Z614,Z3209,Z614,Z614⟩,⟨(R u87 Z1613 87),(R (R Z7364 u16 16) u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u43 Z2213 43)⟩,⟨⟨(R u14 Z262 14),(R (R Z2679 u120 120) u124 124),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u142 142),Z3613,(R (R (R (R u14 Z697 14) u16 16) u30 30) u142 142),(R (R (R (R u14 Z697 14) u16 16) u30 30) u142 142)⟩,(R Z1859 u164 164),(R u60 (R u43 Z2248 43) 60)⟩,⟨⟨Z455,(R u60 Z2958 60),Z455,Z455⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z5477 u56 56) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(R Z1965 u166 166),(R (R u45 Z2312 45) u173 173)⟩,⟨⟨Z512,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),Z512,Z512⟩,⟨Z1340,(R (R Z6770 u16 16) u30 30),Z1340,Z1340⟩,Z2077,(R u45 (R u43 Z2394 43) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u107 Z2421 107) 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u107 Z542 107),(R u45 Z3119 45),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,(R (R Z7179 u16 16) u30 30),Z1466,Z1466⟩,(R Z2098 u120 120)⟩,⟨⟨Z159,(R u49 Z2529 49),Z159,Z159⟩,⟨(R u45 (R u14 Z627 14) 45),(R u128 Z3293 128),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1768,(R Z7390 u16 16),Z1768,Z1768⟩,(R u107 Z2226 107)⟩,⟨⟨Z309,Z2754,Z309,Z309⟩,⟨Z752,(R (R Z4801 u27 27) u91 91),Z752,Z752⟩,Z1888,(R u107 Z2269 107)⟩,⟨⟨(R u14 Z476 14),Z2982,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5673 u27 27) u91 91),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R Z2021 u167 167),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z2460 u16 16) u64 64) u176 176),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u109 Z3147 109),(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨Z1552,(R (R Z7344 u16 16) u30 30),Z1552,Z1552⟩,Z2155⟩,⟨⟨Z178,(R u113 Z2556 113),Z178,Z178⟩,⟨(R u109 Z660 109),Z3325,(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1779 u97 97),(R u107 Z2234 107)⟩,⟨⟨(R u87 Z346 87),Z2787,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z774,(R (R (R (R Z4998 u27 27) u56 56) u91 91) u120 120),Z774,Z774⟩,(R u109 Z1918 109),(R u107 Z2275 107)⟩,⟨⟨Z488,(R Z2994 u124 124),Z488,Z488⟩,⟨Z1286,(R (R (R (R Z5689 u27 27) u56 56) u91 91) u120 120),Z1286,Z1286⟩,Z2049,(R u109 Z2356 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2483,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z3181 u30 30) u64 64) u190 190),(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,⟨(R u32 Z1576 32),(R (R Z7359 u16 16) u28 28),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2203⟩,⟨⟨Z187,(R u60 Z2648 60),Z187,Z187⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z3488,(R (R (R u14 Z693 14) u16 16) u142 142),(R (R (R u14 Z693 14) u16 16) u142 142)⟩,(R u107 Z1818 107),(R u43 Z2243 43)⟩,⟨⟨Z386,(R u113 Z2928 113),Z386,Z386⟩,⟨Z812,(R (R Z5393 u56 56) u120 120),Z812,Z812⟩,Z1955,(R u45 Z2309 45)⟩,⟨⟨Z500,(R u60 (R u43 Z3005 43) 60),Z500,Z500⟩,⟨Z1307,(R (R (R (R Z5704 u27 27) u56 56) u91 91) u120 120),Z1307,Z1307⟩,Z2064,(R u109 Z2361 109)⟩⟩,⟨⟨⟨Z141,(R u113 Z2508 113),Z141,Z141⟩,⟨Z616,(R (R Z3234 u64 64) u191 191),Z616,Z616⟩,⟨Z1614,(R (R Z7365 u16 16) u30 30),Z1614,Z1614⟩,(R u43 Z2214 43)⟩,⟨⟨(R u14 Z267 14),(R (R Z2680 u120 120) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z746 u16 16) u143 143),Z3641,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,(R Z1862 u164 164),(R u43 Z2249 43)⟩,⟨⟨Z459,(R u60 Z2959 60),Z459,Z459⟩,⟨(R Z908 u17 17),(R (R (R (R Z5594 u27 27) u56 56) u91 91) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1970,(R u109 Z2317 109)⟩,⟨⟨(R u43 Z516 43),(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1346,(R (R Z6922 u16 16) u28 28),Z1346,Z1346⟩,Z2080,(R u45 (R u43 Z2395 43) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2435,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u107 Z545 107),(R u45 Z3121 45),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1515,(R (R Z7297 u16 16) u28 28),Z1515,Z1515⟩,(R u45 (R u43 Z2103 43) 45)⟩,⟨⟨Z160,(R u49 Z2530 49),Z160,Z160⟩,⟨(R u45 Z634 45),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1772,(R Z7393 u16 16),Z1772,Z1772⟩,(R u107 Z2228 107)⟩,⟨⟨Z328,(R Z2781 u120 120),Z328,Z328⟩,⟨Z758,(R (R Z4838 u27 27) u91 91),Z758,Z758⟩,Z1889,(R u107 Z2270 107)⟩,⟨⟨(R u14 Z477 14),Z2991,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R (R (R Z5676 u27 27) u56 56) u91 91) u120 120),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,Z2043,(R u45 Z2337 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z2475 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z587 u16 16) u140 140),Z3158,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (R Z7353 u16 16) u28 28) u30 30),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,(R Z2177 u170 170)⟩,⟨⟨Z181,(R u113 Z2558 113),Z181,Z181⟩,⟨(R u109 Z663 109),Z3326,(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1780 u97 97),(R u107 Z2238 107)⟩,⟨⟨Z357,(R u87 Z2828 87),Z357,Z357⟩,⟨Z776,(R (R (R (R Z5254 u27 27) u56 56) u91 91) u120 120),Z776,Z776⟩,(R u109 Z1925 109),(R u107 Z2277 107)⟩,⟨⟨Z489,(R Z2995 u124 124),Z489,Z489⟩,⟨Z1287,(R (R (R (R Z5694 u27 27) u56 56) u91 91) u120 120),Z1287,Z1287⟩,Z2053,(R u109 Z2357 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z612,(R (R (R Z3182 u30 30) u64 64) u190 190),Z612,Z612⟩,⟨(R u32 Z1582 32),(R (R Z7360 u16 16) u28 28),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2204⟩,⟨⟨(R u14 Z256 14),Z2664,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u142 142),Z3553,(R (R (R (R u14 Z694 14) u16 16) u30 30) u142 142),(R (R (R (R u14 Z694 14) u16 16) u30 30) u142 142)⟩,(R u107 Z1819 107),(R u60 (R u43 Z2245 43) 60)⟩,⟨⟨Z392,Z2946,Z392,Z392⟩,⟨Z821,(R (R Z5446 u27 27) u91 91),Z821,Z821⟩,Z1962,(R u45 Z2310 45)⟩,⟨⟨Z501,(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),Z501,Z501⟩,⟨Z1315,(R (R Z5748 u56 56) u120 120),Z1315,Z1315⟩,Z2067,(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨⟨Z146,(R u113 Z2515 113),Z146,Z146⟩,⟨Z617,(R (R Z3235 u64 64) u191 191),Z617,Z617⟩,⟨(R u87 Z1618 87),(R (R Z7366 u16 16) u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u43 Z2218 43)⟩,⟨⟨(R Z297 u78 78),(R u113 Z2708 113),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z747 u16 16) u143 143),Z3756,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,Z1876,(R u60 (R u43 Z2250 43) 60)⟩,⟨⟨(R u14 Z466 14),(R u60 Z2961 60),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1095,(R (R Z5596 u27 27) u91 91),Z1095,Z1095⟩,Z1981,(R u109 Z2328 109)⟩,⟨⟨(R u43 Z519 43),Z3105,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1348,(R (R Z6923 u16 16) u30 30),Z1348,Z1348⟩,Z2086,(R u109 (R u107 Z2409 107) 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z2457 u16 16) u176 176),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u107 Z547 107),(R u109 Z3141 109),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1516,(R (R Z7298 u16 16) u30 30),Z1516,Z1516⟩,(R u109 (R u107 Z2129 107) 109)⟩,⟨⟨Z172,(R u113 Z2553 113),Z172,Z172⟩,⟨(R u109 Z657 109),(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1774,(R Z7755 u28 28),Z1774,Z1774⟩,(R u107 Z2229 107)⟩,⟨⟨Z331,(R Z2784 u120 120),Z331,Z331⟩,⟨Z772,(R (R Z4841 u27 27) u91 91),Z772,Z772⟩,(R u45 Z1892 45),(R u107 Z2272 107)⟩,⟨⟨(R u14 Z478 14),Z2992,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z5680 u27 27) u91 91),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,Z2044,(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z2477 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z3163,(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,⟨Z1572,(R (R Z7357 u16 16) u28 28),Z1572,Z1572⟩,(R Z2178 u170 170)⟩,⟨⟨Z184,(R u49 Z2576 49),Z184,Z184⟩,⟨(R u109 Z664 109),Z3327,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u43 Z1789 43),(R u107 Z2239 107)⟩,⟨⟨Z360,(R u87 Z2831 87),Z360,Z360⟩,⟨Z808,(R (R Z5315 u27 27) u91 91),Z808,Z808⟩,Z1943,(R u45 Z2300 45)⟩,⟨⟨Z495,(R Z2998 u124 124),Z495,Z495⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R (R (R Z5698 u27 27) u56 56) u91 91) u120 120),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,Z2056,(R u109 Z2358 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2506 113),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z613,(R (R (R Z3184 u30 30) u64 64) u190 190),Z613,Z613⟩,⟨(R u87 Z1612 87),(R (R Z7363 u16 16) u30 30),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2206⟩,⟨⟨(R u14 Z261 14),Z2670,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u142 142),Z3560,(R (R (R (R u14 Z695 14) u16 16) u30 30) u142 142),(R (R (R (R u14 Z695 14) u16 16) u30 30) u142 142)⟩,Z1837,(R u43 Z2246 43)⟩,⟨⟨(R u1 Z414 1),(R u60 Z2950 60),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R (R Z5450 u27 27) u56 56) u91 91) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,(R Z1964 u166 166),(R u45 Z2311 45)⟩,⟨⟨Z505,(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),Z505,Z505⟩,⟨Z1337,(R (R Z5792 u56 56) u120 120),Z1337,Z1337⟩,Z2076,(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨⟨Z152,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z152,Z152⟩,⟨(R u45 (R u14 Z622 14) 45),(R (R Z3236 u64 64) u191 191),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1731,(R (R Z7367 u16 16) u30 30),Z1731,Z1731⟩,(R u43 Z2223 43)⟩,⟨⟨(R Z299 u78 78),(R u113 Z2712 113),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z748 u16 16) u143 143),Z3773,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,Z1885,(R u43 Z2251 43)⟩,⟨⟨(R u14 Z471 14),(R u60 Z2962 60),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1114,(R (R Z5656 u27 27) u91 91),Z1114,Z1114⟩,Z1982,(R u45 Z2330 45)⟩,⟨⟨(R u43 Z525 43),(R u45 Z3108 45),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1453,(R Z6928 u16 16),Z1453,Z1453⟩,Z2090,(R u109 (R u107 Z2419 107) 109)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9458 ok9458)
