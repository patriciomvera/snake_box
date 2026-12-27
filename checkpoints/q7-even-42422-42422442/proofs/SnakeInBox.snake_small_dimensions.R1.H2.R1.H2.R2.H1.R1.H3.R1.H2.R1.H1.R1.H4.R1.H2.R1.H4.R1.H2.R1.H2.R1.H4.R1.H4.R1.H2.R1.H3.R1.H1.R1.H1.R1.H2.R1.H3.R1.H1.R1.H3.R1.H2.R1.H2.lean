import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078634) (lf 864793391090106426) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 9002803818478277361676) (lf 15101272277) (lf 15101272277))) (node (node (lf 79791760533807327459983364) (lf 3424567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046733833) (lf 7527109335172172431384) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 950360685974847502) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 9002839860469435924516) (lf 942187) (lf 942187))) (node (node (lf 87420906365063) (lf 3359091) (lf 87420906365063) (lf 87420906365063)) (node (lf 12886352044) (lf 954876376337989660) (lf 12886352044) (lf 12886352044)) (node (lf 1679437) (lf 1044957720908464176) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 8707746009480191049784) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 94566053412899) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 6494001586253917896712) (lf 123709085556937) (lf 123709085556937)) (lf 66528305913909))) (node (node (node (lf 1597579) (lf 3408145) (lf 1597579) (lf 1597579)) (node (lf 15100747921) (lf 7600959357463881646096) (lf 15100747921) (lf 15100747921)) (node (lf 434221) (lf 116007872749580) (lf 434221) (lf 434221)) (node (lf 1810587) (lf 8781415869095107444750) (lf 1810587) (lf 1810587))) (node (node (lf 2885787659) (lf 3260741) (lf 2885787659) (lf 2885787659)) (node (lf 837764100167843978) (lf 837756396002066460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670172895966150788) (lf 1062965520469164052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 8560226090190170095654) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3506557) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619585683) (lf 6715425577628246376478) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306155323589) (lf 1044951124375568440) (lf 130306155323589) (lf 130306155323589)) (node (lf 893029) (lf 9003056057440805912656) (lf 893029) (lf 893029))) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 9002803816279254106120) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447))) (node (node (node (lf 13221568645) (lf 3440925) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 6715326495137909162008) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 950363984107126792) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 9002749779680795328532) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703013) (lf 13825064988) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874249) (lf 1062972118612672548) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 8781587021274110623786) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 900827137522073616) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 109962706092076) (lf 64324987412501) (lf 64324987412501)) (node (lf 100948774286038799349235726) (lf 1044951125986181200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139654017663206)) (node (node (lf 31337759285257) (lf 1144021520219095098) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 139652204838996) (lf 8120639541) (lf 8120639541)) (node (lf 974937) (lf 8781587002582412951560) (lf 974937) (lf 974937)) (lf 1040507))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 109961363914776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 950357387305697292) (lf 106115691389105) (lf 106115691389105)) (node (lf 2089183) (lf 6789167521225479897124) (lf 2089183) (lf 2089183))) (node (node (lf 918813498284261508) (lf 3440993) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577741) (lf 954863182198259740) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 950357389318963242) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 8560172052492199690288) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 7822338316140471222316) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 8559919828922833928200) (lf 6510223439) (lf 6510223439)) (lf 1657385143260282928)) (node (node (lf 119309428007049) (lf 774698303697944592) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 8265096207105371308084) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826967) (lf 8560027917512914272268) (lf 1826967) (lf 1826967)) (lf 14093884496544902398014)))) (node (node (node (node (lf 155659) (lf 3293443) (lf 155659) (lf 155659)) (node (lf 10551960982613777367054) (lf 9664659472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227823600260169882) (lf 7600977398250670227520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 7674728317161321299980) (lf 15101272217) (lf 15101272217))) (node (node (lf 110510650499205) (lf 3244349) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046897673) (lf 7527136356769936703512) (lf 7046897673) (lf 7046897673)) (node (lf 97926681115941660810297348) (lf 1071972719321268238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 8707800041680603316260) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955783) (lf 3375481) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944592) (lf 94568603549726) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535388872717) (lf 1098994319367241776) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 8781713129760258621496) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 12214255651) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322191048) (lf 8781397851398063046664) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 134706483601589))) (node (node (node (lf 872488965) (lf 3358995) (lf 872488965) (lf 872488965)) (node (lf 123155906756752) (lf 810731499300290584) (lf 123155906756752) (lf 123155906756752)) (node (lf 1564735) (lf 1004379691844468744) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 8707655914397899292686) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 810742494416699420) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181639) (lf 950352990869733412) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 6789194546121779052586) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398541) (lf 3441023) (lf 44533509398541) (lf 44533509398541)) (node (lf 6863008549520194945170) (lf 7822239229252087496734) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121509793800333) (lf 1098994319904112696) (lf 121509793800333) (lf 121509793800333)) (lf 130307900154029)) (node (node (lf 2080563207) (lf 954870335466537012) (lf 2080563207) (lf 2080563207)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 7674674271766769500168) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783975))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 94568200896536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551866551) (lf 1044951121154342920) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241755165) (lf 7674638249566820237332) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 17046683676) (lf 3020201997) (lf 3020201997)) (node (lf 99135754527527676485877768) (lf 950356289538883622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 8560090987698906873904) (lf 1892455) (lf 1892455))) (node (node (lf 9731940489) (lf 774702701744513048) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 11543707692) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405532684431) (lf 1098994321514725456) (lf 131405532684431) (lf 131405532684431)) (lf 7449976937)) (node (node (lf 10330573028832560988168) (lf 954873085252239432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023577) (lf 6863008549512073887796) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 9003056017858387312648) (lf 581655) (lf 581655)) (lf 8523833403))) (node (node (node (lf 11208417415) (lf 3162411) (lf 11208417415) (lf 11208417415)) (node (lf 7046750245) (lf 139648178307096) (lf 7046750245) (lf 7046750245)) (node (lf 12953575601) (lf 950367282910494732) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 8781415881189735350308) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401540) (lf 3539297) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907596) (lf 1008908577555300380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262142083443769480) (lf 950373881993625642) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032807) (lf 8781587024572645507120) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013707411) (lf 107214463729692) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 1144008871808794668) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510223437) (lf 7674485120582419595272) (lf 6510223437) (lf 6510223437)) (lf 7852679219)) (node (node (lf 1946378259) (lf 900799095143366672) (lf 1946378259) (lf 1946378259)) (node (lf 3959840811) (lf 7527109351664846848054) (lf 3959840811) (lf 3959840811)) (node (lf 9076798002143725928598) (lf 6494019602851450667020) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783935)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 12819095695) (lf 7379517363785671557136) (lf 12819095695) (lf 12819095695)) (node (lf 3959857181) (lf 7600977402648716738632) (lf 3959857181) (lf 3959857181)) (node (lf 761883) (lf 8781587004781436207116) (lf 761883) (lf 761883))) (node (node (lf 7379382255801213173892) (lf 3244351) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994520700901422022666) (lf 7822320290746845429784) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 112713432342661) (lf 950352989795991572) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 9003056033251550101540) (lf 1990887) (lf 1990887))) (node (node (lf 927828394321764490) (lf 3473785) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92487031301390908245950482) (lf 98966650126366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947140) (lf 950373882530496562) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 8707908142365311565886) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 13087752250) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 7674611221371986198536) (lf 1728595) (lf 1728595)) (lf 134706416484532))) (node (node (node (lf 2483134469) (lf 3375385) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 918817891967795224) (lf 303139) (lf 303139)) (node (lf 69823350956063) (lf 1004392885984198664) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 8560226076996030562318) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3375437) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 954857684640038940) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893165191) (lf 950357388916310052) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 8707655929791062081578) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750792) (lf 107214597963811) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 7379535385880762466334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117504253868195217548) (lf 1062965523287736382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1067481769849749676)) (node (node (lf 12282175639) (lf 900827140072210486) (lf 12282175639) (lf 12282175639)) (node (lf 4362543159) (lf 13422755912) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 9002839845076273135624) (lf 121510330671253) (lf 121510330671253)) (lf 66528440393785))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019871287689374) (lf 1098994316682887176) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832804045) (lf 9002839851673342902292) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743115) (lf 3359067) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 900818886352863260) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 950367284655325222) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 8560118009296671146032) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026940557) (lf 878300893584719896) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125265038) (lf 1099005866588143720) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449944113)) (node (node (lf 12416393367) (lf 1008922877850550356) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 7379535397975390371892) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827033) (lf 6051198665889813790732) (lf 1827033) (lf 1827033)) (lf 16846315707))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 13745036271623) (lf 13745036271623)) (node (lf 3825524745) (lf 810731503863889944) (lf 3825524745) (lf 3825524745)) (node (lf 1581241) (lf 1071972719187050508) (lf 1581241) (lf 1581241)) (node (lf 1843421) (lf 8707655926492527198244) (lf 1843421) (lf 1843421))) (node (node (lf 43431850270727) (lf 3342691) (lf 43431850270727) (lf 43431850270727)) (node (lf 401453) (lf 954868679756480540) (lf 401453) (lf 401453)) (node (lf 5302214667) (lf 1098994318964588586) (lf 5302214667) (lf 5302214667)) (node (lf 860233) (lf 9003056039848619868208) (lf 860233) (lf 860233))) (node (node (lf 15944596496403) (lf 102258473984028) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 6272631650169745866760) (lf 5436416017) (lf 5436416017)) (lf 16577880243)) (node (node (lf 10671579275) (lf 86871082516496) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 864791192066850870) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 8707628891700623392780) (lf 8120901717) (lf 8120901717)) (lf 2080992)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 12953313425) (lf 8264979093723850162192) (lf 12953313425) (lf 12953313425)) (node (lf 483357) (lf 1008916275747618888) (lf 483357) (lf 483357)) (node (lf 104576584825608356753915930) (lf 8560027918612425900046) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900803498022609028) (lf 3473729) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10994736881380117200906) (lf 774706000279355420) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117111747289221) (lf 950363984912433172) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 8560081975002093977638) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945179827) (lf 112160789856286) (lf 133602945179827) (lf 133602945179827)) (node (lf 100344827939109294114897932) (lf 1098994319501459506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 8781587035567761784900) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087250813074) (lf 13423370312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 100617327796375) (lf 116560715481146) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 7231916385199915925512) (lf 1728707) (lf 1728707)) (lf 2023543))) (node (node (node (lf 4630814725) (lf 3490073) (lf 4630814725) (lf 4630814725)) (node (lf 1351843) (lf 83570937004056) (lf 1351843) (lf 1351843)) (node (lf 11732696719620923932726) (lf 1004399483054063624) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510321749) (lf 9003083042754686468110) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3359055) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 12482723868) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 950373881590972452) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 7674728333653995716650) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015053) (lf 13087408144) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 98967589650476) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898083468) (lf 1044951125180874820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119)) (node (node (lf 12282224791) (lf 1144021519950659638) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136281) (lf 116562057658446) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466033208))) (node (node (node (lf 4764852231) (lf 3326245) (lf 4764852231) (lf 4764852231)) (node (lf 100066766635142) (lf 98966247473176) (lf 100066766635142) (lf 100066766635142)) (node (lf 4362592305) (lf 950350790235832332) (lf 4362592305) (lf 4362592305)) (node (lf 1040479) (lf 6789149506826970382372) (lf 1040479) (lf 1040479))) (node (node (lf 112709673787525) (lf 3490139) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 98964099989532) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1071972720931880998) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 7674701315354766327856) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 900827138058944536) (lf 114910844559497) (lf 114910844559497)) (node (lf 99517816152213) (lf 819749698234925100) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465229) (lf 5239505895649074839560) (lf 5436465229) (lf 5436465229)) (lf 7315529777)) (node (node (lf 119309428007061) (lf 6346364587667236257808) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897460) (lf 7527136372163099492404) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728711) (lf 6272631652368769122316) (lf 1728711) (lf 1728711)) (lf 958573))) (node (node (node (lf 1677860873) (lf 3277107) (lf 1677860873) (lf 1677860873)) (node (lf 3288637449) (lf 7822239225953552613400) (lf 3288637449) (lf 3288637449)) (node (lf 581699) (lf 950350790370050062) (lf 581699) (lf 581699)) (node (lf 876645) (lf 9002812838871671652388) (lf 876645) (lf 876645))) (node (node (lf 9961376916589078724614) (lf 3441009) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 401425) (lf 109959216431132) (lf 401425) (lf 401425)) (node (lf 15772278987) (lf 950367285326413872) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542600) (lf 8707908135768241799218) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801155093) (lf 139651063988252) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 123157382692916) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858316945) (lf 8560027915313891016712) (lf 114912858316945) (lf 114912858316945)) (lf 7852679253)) (node (node (lf 837756402512576650) (lf 9371720687753653223440) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001528610987) (lf 7379562422871689527354) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 7674638245168773726220) (lf 6510288921) (lf 6510288921)) (lf 1835200))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 90117) (lf 90117)) (node (lf 10551960965571011592206) (lf 109960827043856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998078618) (lf 7527172404258653405242) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 7231952416195958210572) (lf 14564368585) (lf 14564368585))) (node (node (lf 84122371432583) (lf 3506487) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825606665) (lf 7822257240352062128152) (lf 3825606665) (lf 3825606665)) (node (lf 46734412161093) (lf 1004403881503293454) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 7674728330355460833316) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3178869) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879678096) (lf 1008919572671741980) (lf 11879678096) (lf 11879678096)) (node (lf 59928551710789) (lf 1062965522348212272) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 8560226100085774745656) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371454885892) (lf 94566053601324) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104703966975552176150) (lf 109963377180726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912724066449) (lf 6789149491433807593480) (lf 114912724066449) (lf 114912724066449)) (lf 7852564565))) (node (node (node (lf 1597587) (lf 3440913) (lf 1597587) (lf 1597587)) (node (lf 15101075609) (lf 7822320286348798918672) (lf 15101075609) (lf 15101075609)) (node (lf 434205) (lf 116010288668720) (lf 434205) (lf 434205)) (node (lf 1827019) (lf 6789194530728616263694) (lf 1827019) (lf 1827019))) (node (node (lf 2885804043) (lf 3293509) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578930204834) (lf 864777994168942620) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1630279) (lf 1071972719723921428) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8707908129171172032550) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 3359103) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213631667) (lf 810734802398773278) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724033677) (lf 1044957721445335096) (lf 114912724033677) (lf 114912724033677)) (node (lf 893005) (lf 8781713142954398154832) (lf 893005) (lf 893005))) (node (node (lf 2080579607) (lf 1597560) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 6789203534629336137736) (lf 51132995510293) (lf 51132995510293)) (lf 8523800631))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 6862900447727854010392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117047) (lf 950367282642059272) (lf 140200686117047) (lf 140200686117047)) (node (lf 761941) (lf 6494001592850987663380) (lf 761941) (lf 761941))) (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 14227767324) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 1071972720797663268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 8707908131370195288106) (lf 16443547845) (lf 16443547845))) (node (node (lf 11879456911) (lf 918841536031588368) (lf 11879456911) (lf 11879456911)) (node (lf 3825639461) (lf 112161729380396) (lf 3825639461) (lf 3825639461)) (node (lf 100949364644900102929465358) (lf 1044949469739343952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 131407344877774)) (node (node (lf 10330428896601853558792) (lf 900827140743299136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279119897) (lf 15033368672) (lf 66524279119897) (lf 66524279119897)) (node (lf 729111) (lf 9002947931467330224136) (lf 729111) (lf 729111)) (lf 1007731))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (node (lf 3288653861) (lf 116558433779736) (lf 3288653861) (lf 3288653861)) (node (lf 12953575609) (lf 950360685840629772) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 7674611236765148987428) (lf 1826975) (lf 1826975))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 864793387331960860) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 950360687853895722) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 8707746005082144538672) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 94568939094044) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 918828890037256236) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 8707493781512778776584) (lf 53331750412305) (lf 53331750412305)) (lf 1657385142991847472)) (node (node (lf 7969822186296669536392) (lf 9663905808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1531963) (lf 1008905280631341108) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 8707601870102859120652) (lf 2023623) (lf 2023623)) (lf 17114816751)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 139647641436176) (lf 10671579287) (lf 10671579287)) (node (lf 4362559533) (lf 8265060184905422045248) (lf 4362559533) (lf 4362559533)) (node (lf 14564270233) (lf 8707745985290935238668) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187370117) (lf 3277117) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940896786848202760) (lf 7600923333064909127704) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 97926681115943859833552900) (lf 1098994317085540366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 8781587017975575740452) (lf 1876163) (lf 1876163))) (node (node (lf 711647915559436422) (lf 3408249) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 950360688390766642) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 7674728344649111994430) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 941365585509941392) (lf 6494019600652427411464) (lf 941365585509941392) (lf 941365585509941392)) (lf 134705544077493))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1409359877) (lf 1409359877)) (node (lf 123158188507288) (lf 819738698689249304) (lf 123158188507288) (lf 123158188507288)) (node (lf 69823350956091) (lf 950337595827666952) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 7674674275065304383502) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 3408201) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 819749693805658140) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 1004396186398179364) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 7231916403891613597738) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398537) (lf 3473791) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273753084066) (lf 8264961087021922041886) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130305886822541) (lf 950367286265937982) (lf 130305886822541) (lf 130305886822541)) (lf 130307497500845)) (node (node (lf 3691241495) (lf 1008913530995081268) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558581) (lf 12885884992) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 8560117987306438590472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783927))) (node (node (node (lf 13221666949) (lf 3473695) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 6641602569237720039448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140200551866527) (lf 1044957718224109576) (lf 140200551866527) (lf 140200551866527)) (node (lf 761885) (lf 8560081965106489327636) (lf 761885) (lf 761885))) (node (node (lf 81000834017453136398098442) (lf 3539285) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7315234853) (lf 819754091852234780) (lf 7315234853) (lf 7315234853)) (node (lf 99135754527527676485861384) (lf 950357389050527782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 8781451916583824146480) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316510998665) (lf 774708756306296856) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557072917) (lf 139649520484396) (lf 3557072917) (lf 3557072917)) (node (lf 8781650092566125297862) (lf 1062977069569114216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449976913)) (node (node (lf 10330573028832560971784) (lf 1144024269602144328) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8120639513) (lf 8264961099116549947444) (lf 8120639513) (lf 8120639513)) (node (lf 974871) (lf 6493893502061884063756) (lf 974871) (lf 974871)) (lf 17114816755))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (node (lf 3825606695) (lf 7084360455804573614104) (lf 3825606695) (lf 3825606695)) (node (lf 1581247) (lf 950373879980359692) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 6789194542823244169252) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 102262634922012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 1044951123436044330) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032805) (lf 9002947953457562779696) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013723795) (lf 100066497314844) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 100067638165556) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53331750395921) (lf 6789068426640514777096) (lf 53331750395921) (lf 53331750395921)) (lf 8255332403)) (node (node (lf 1946378251) (lf 918813493921284112) (lf 1946378251) (lf 1946378251)) (node (lf 8254873651) (lf 7822257256844736544822) (lf 8254873651) (lf 8254873651)) (node (lf 1777753) (lf 7231889365801174908940) (lf 1777753) (lf 1777753)) (lf 17114718399)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 7084387473004291375120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 483381) (lf 7822338331533634011208) (lf 483381) (lf 483381)) (node (lf 1007691) (lf 8707908114877520871436) (lf 1007691) (lf 1007691))) (node (node (lf 900799099506311300) (lf 3350935) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736881380184383522) (lf 8265096191712208519192) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 125908377215173) (lf 950356288330924052) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 9003074047650059616292) (lf 1892547) (lf 1892547))) (node (node (lf 927828394321764486) (lf 3506553) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92487031319405306755432466) (lf 100066161770526) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100344237589254090412032012) (lf 1044951123972915250) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 9003056047545201262654) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 12886237248) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 109963645616186) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 8560054936911655288840) (lf 696403) (lf 696403)) (lf 1103514964915290292))) (node (node (node (lf 4630618117) (lf 3408153) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 927825091356753944) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 950350789967396872) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 8781587005880947834894) (lf 2056347) (lf 2056347))) (node (node (lf 11476885643) (lf 3391821) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 94566053412892) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503777927) (lf 950360687451242532) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 8781442906086034505770) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605734408) (lf 878285499884830736) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1482805) (lf 837756400163045406) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 1071972722542493758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130307833036972)) (node (node (lf 10671546515) (lf 918841538581725238) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 116561923440716) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 7231979435594699227144) (lf 134704470204565) (lf 134704470204565)) (lf 66528306077753))) (node (node (node (lf 1006706695) (lf 3227941) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656606) (lf 950340894631034892) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123160135106764) (lf 9002893894868871446548) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 918833285130780700) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 950373881725190182) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 8707691961886615994416) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559501) (lf 878301993096364056) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740197) (lf 810742498980167724) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092016033906830) (lf 1071986467847127148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449747505)) (node (node (lf 10268876937) (lf 116561319755860) (lf 10268876937) (lf 10268876937)) (node (lf 106115288719513) (lf 7527109350565335220276) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777863) (lf 6272559594774731063308) (lf 1777863) (lf 1777863)) (lf 16846250171))) (node (node (node (lf 40133852209159) (lf 3326251) (lf 40133852209159) (lf 40133852209159)) (node (lf 7046897703) (lf 7084369463003828371480) (lf 7046897703) (lf 7046897703)) (node (lf 1581233) (lf 1098994316951322636) (lf 1581233) (lf 1581233)) (node (lf 15101272273) (lf 8781442902787499622436) (lf 15101272273) (lf 15101272273))) (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 105561169854492) (lf 3288702993) (lf 3288702993)) (node (lf 13893214411) (lf 950357389721616432) (lf 13893214411) (lf 13893214411)) (node (lf 8121032777) (lf 8781713125362212110384) (lf 8121032777) (lf 8121032777))) (node (node (lf 46731190509587) (lf 107214866432028) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638441930803) (lf 112162266251316) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223377) (lf 6493992579054663139336) (lf 6510223377) (lf 6510223377)) (lf 16846315699)) (node (node (lf 12550660251) (lf 6862900443329807499280) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 900819989085880374) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 9002776796880513089548) (lf 5973385241) (lf 5973385241)) (lf 2080960)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 15100797073) (lf 837748703581650960) (lf 15100797073) (lf 15100797073)) (node (lf 532533) (lf 8265069198701746569292) (lf 532533) (lf 532533)) (node (lf 1810643) (lf 6494019603950962294798) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 10603446300) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377182341) (lf 950367283447365652) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 9002803832771928522790) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854093) (lf 3375485) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 116558836432926) (lf 102816485367955) (lf 102816485367955)) (node (lf 130305886871749) (lf 950363987328352312) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 9003056050843736145988) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230218758660702340) (lf 13691805772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 123157785346106) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 7674638242969750470664) (lf 1990867) (lf 1990867)) (lf 8121147507))) (node (node (node (lf 9463472261) (lf 3522841) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 106115691405495) (lf 950357387037261832) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 6493992585651732906004) (lf 6510321741) (lf 6510321741))) (node (node (lf 15944059559941) (lf 3440975) (lf 15944059559941) (lf 15944059559941)) (node (lf 3020251149) (lf 12885426204) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874309) (lf 1044951123033391140) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 8560172049193664806954) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059469) (lf 878300893047848976) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187621) (lf 100067101294636) (lf 3557187621) (lf 3557187621)) (node (lf 61028331806735) (lf 1062965523690389572) (lf 61028331806735) (lf 61028331806735)) (lf 140203773485263)) (node (node (lf 12282159239) (lf 878307492936286266) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 13825409102) (lf 35737953542169) (lf 35737953542169)) (node (lf 9002984002601856041108) (lf 9002893888271801679880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 113643491687329514818043960))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9597689991) (lf 9597689991)) (node (lf 126456052375714) (lf 100065759117336) (lf 126456052375714) (lf 126456052375714)) (node (lf 35738356228145) (lf 950352989259120652) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 8560036937906308562980) (lf 778271) (lf 778271))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 837769590141796380) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 1098994318696153126) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 8560145030894435418160) (lf 16577847527) (lf 16577847527))) (node (node (lf 14027202705) (lf 918841536568459288) (lf 14027202705) (lf 14027202705)) (node (lf 134702322573477) (lf 8264979109117012951084) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523155985) (lf 6493884492663606050824) (lf 44535523155985) (lf 44535523155985)) (lf 7047094321)) (node (node (lf 12416393353) (lf 83572547584016) (lf 12416393353) (lf 12416393353)) (node (lf 864792845495992472) (lf 7822284277342989189172) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2023635) (lf 6493992581253686394892) (lf 2023635) (lf 2023635)) (lf 1711434936395595868))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046832165) (lf 819738703118647320) (lf 7046832165) (lf 7046832165)) (node (lf 1614019) (lf 950352989393338382) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 8560118002699601379364) (lf 942181) (lf 942181))) (node (node (lf 9961593089371192508422) (lf 3457393) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4362477585) (lf 927853678659469340) (lf 4362477585) (lf 4362477585)) (node (lf 13893197963) (lf 950373882396278832) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 9003056040948131495986) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190509573) (lf 13087522846) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 12080578612) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 8707601867903835865096) (lf 123709085573321) (lf 123709085573321)) (lf 8121131109)) (node (node (lf 1946378261) (lf 98965710602256) (lf 1946378261) (lf 1946378261)) (node (lf 102816351084699) (lf 7527136375461634375738) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 8560081960708442816524) (lf 8120901705) (lf 8120901705)) (lf 3162371))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 10551960982613777399830) (lf 116557896908816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998013082) (lf 7600977394952135344186) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 7674674273965792755724) (lf 14564368537) (lf 14564368537))) (node (node (lf 110510650499207) (lf 3178809) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046897713) (lf 8264979098121896673304) (lf 7046897713) (lf 7046897713)) (node (lf 46734143692805) (lf 1044951121556996110) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 8560172045895129923620) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3277173) (lf 113810124972175) (lf 113810124972175)) (node (lf 105564995944592) (lf 123153356161052) (lf 105564995944592) (lf 105564995944592)) (node (lf 42336231399437) (lf 1062972119417978928) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 8707800052675719594040) (lf 7449960523) (lf 7449960523))) (node (node (lf 83418980840616371656237060) (lf 12080930868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407757334) (lf 112162400469046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 7674593206973476683784) (lf 123709085556881) (lf 123709085556881)) (lf 7852433461))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15101075601) (lf 7600977371862391160848) (lf 15101075601) (lf 15101075601)) (node (lf 368669) (lf 116010422886450) (lf 368669) (lf 368669)) (node (lf 2056415) (lf 7674638246268285353998) (lf 2056415) (lf 2056415))) (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (node (lf 1053936882281627786) (lf 86869471903772) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302198343) (lf 1098994317488193556) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 8781695105466144456742) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 3383707) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945163411) (lf 9371756724247253647390) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306155323533) (lf 1062965522885083192) (lf 130306155323533) (lf 130306155323533)) (node (lf 892973) (lf 8781713156148537688168) (lf 892973) (lf 892973))) (node (node (lf 3691192343) (lf 17047249022) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 113262583201856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 7674647250169005228040) (lf 64327135043605) (lf 64327135043605)) (lf 17114783987))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 711652312061558808) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117023) (lf 950373879711924232) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820701) (lf 6494019607249497178132) (lf 6241820701) (lf 6241820701))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 15033171996) (lf 3288702989) (lf 3288702989)) (node (lf 99135164195684672269221896) (lf 1098994318561935396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 8781695107665167712298) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026940559) (lf 1144021517400522768) (lf 14026940559) (lf 14026940559)) (node (lf 3825639445) (lf 116559775957036) (lf 3825639445) (lf 3825639445)) (node (lf 100949364644900102929432590) (lf 1062965524495695952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654017663182)) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 139653010145376) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 8707908112678497615880) (lf 680007) (lf 680007)) (lf 1007723))) (node (node (node (lf 11208351879) (lf 3457321) (lf 11208351879) (lf 11208351879)) (node (lf 3825524773) (lf 123155503644696) (lf 3825524773) (lf 3825524773)) (node (lf 12953575609) (lf 950363984375562252) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 8560054952304818077732) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401546) (lf 3490145) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 918836583665713180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560226109437932765320) (lf 950363986388828202) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 8560226095687728234544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 1335324) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 8265096202707324796972) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465169) (lf 6493893499862860808200) (lf 5436465169) (lf 5436465169)) (lf 1657384043480219696)) (node (node (lf 1269787) (lf 810727101253779472) (lf 1269787) (lf 1269787)) (node (lf 4228341811) (lf 7084387493895012302902) (lf 4228341811) (lf 4228341811)) (node (lf 1630359) (lf 9002749775282748817420) (lf 1630359) (lf 1630359)) (lf 17114816703)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 10671579279) (lf 8264952072126085890064) (lf 10671579279) (lf 10671579279)) (node (lf 4362559517) (lf 8265069192104676802624) (lf 4362559517) (lf 4362559517)) (node (lf 761931) (lf 8560226075896518934540) (lf 761931) (lf 761931))) (node (node (lf 110511187435657) (lf 3309885) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940896786848186376) (lf 864774699392434200) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 117111747322053) (lf 950349691261059092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 8707908128071660404772) (lf 1876131) (lf 1876131))) (node (node (lf 7600770206283894702214) (lf 3424633) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92484965266054652776169490) (lf 774706005379743774) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51132458639373) (lf 950363986925699122) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 8560172060188781084734) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 12482723875) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 12214796342) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008921229322158224) (lf 6789167505832317108232) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 134706416615636))) (node (node (node (lf 4630585349) (lf 3227925) (lf 4630585349) (lf 4630585349)) (node (lf 123158188507280) (lf 837753097467166744) (lf 123158188507280) (lf 123158188507280)) (node (lf 35738356211743) (lf 950340894362599432) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 8707691943194918322190) (lf 1728667) (lf 1728667))) (node (node (lf 10403045515) (lf 3424585) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131685) (lf 900814488306286620) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 950356289404665892) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 7674638261661448142890) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929043885775664726162) (lf 819742001653530654) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629901) (lf 950373883335802942) (lf 130306960629901) (lf 130306960629901)) (lf 130307833233612)) (node (node (lf 10268893331) (lf 107214464286772) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 139650862661696) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 8707691939896383438856) (lf 134704738771141) (lf 134704738771141)) (lf 16577781943))) (node (node (node (lf 13221798021) (lf 3490079) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 6715389545532692463640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551833759) (lf 1062965519663857672) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 8707655917696434176020) (lf 15101305045) (lf 15101305045))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 837768490630152220) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 950360687585460262) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 7010591507102250238000) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697043081) (lf 774702703288090648) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852171301) (lf 6862999537914772619308) (lf 7852171301) (lf 7852171301)) (node (lf 8191291231262545068174) (lf 1062977070374420584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449976881)) (node (node (lf 84122774184073) (lf 954875284275494988) (lf 84122774184073) (lf 84122774184073)) (node (lf 94300641436780481776877592) (lf 819754096281436212) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 103367511432038938879508502) (lf 7674485122781442850828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816747))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288653833) (lf 7527082313574408159256) (lf 3288653833) (lf 3288653833)) (node (lf 12953526449) (lf 1044951121422778380) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 7674638258362913259556) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 17043571204107) (lf 3228003) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062946280693858444) (lf 918839882200645660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1663051) (lf 1062965521945559082) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 8707908134668730171440) (lf 8121032777) (lf 8121032777))) (node (node (lf 7748434236364146507923) (lf 100060054863900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 102266661453876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5436448785) (lf 7674512142180183867400) (lf 5436448785) (lf 5436448785)) (lf 111830139851395719213236274)) (node (node (lf 3959676955) (lf 1008885487810871312) (lf 3959676955) (lf 3959676955)) (node (lf 3959775259) (lf 8264979114614571089974) (lf 3959775259) (lf 3959775259)) (node (lf 6510288981) (lf 7674611223571009454092) (lf 6510288981) (lf 6510288981)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 12953313433) (lf 7379535378184181071888) (lf 12953313433) (lf 12953313433)) (node (lf 3959791645) (lf 8265060189303468556360) (lf 3959791645) (lf 3959791645)) (node (lf 614427) (lf 8781695091172493295628) (lf 614427) (lf 614427))) (node (node (lf 900803497552822404) (lf 3375425) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10994736873683535806474) (lf 954846691940007960) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 117111478853765) (lf 950357387842568212) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 8560054953404329705510) (lf 1892515) (lf 1892515))) (node (node (lf 927828394254614662) (lf 3539321) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816619602099) (lf 102265185058846) (lf 102816619602099) (lf 102816619602099)) (node (lf 100344827885064449117683724) (lf 1062965522482430002) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 8560226106682844512324) (lf 16040943787) (lf 16040943787))) (node (node (lf 810731505810817156) (lf 13087801408) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 112162668904506) (lf 105015642841255) (lf 105015642841255)) (node (lf 679955) (lf 8707628889501600137224) (lf 679955) (lf 679955)) (lf 1103514964915290292))) (node (node (node (lf 2483200005) (lf 3424537) (lf 2483200005) (lf 2483200005)) (node (lf 352291) (lf 954846689523630104) (lf 352291) (lf 352291)) (node (lf 69823216705567) (lf 950352988990685192) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 8707908115977032499214) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624500363) (lf 3440973) (lf 13624500363) (lf 13624500363)) (node (lf 3020251173) (lf 12080021532) (lf 3020251173) (lf 3020251173)) (node (lf 8486430125394151096454) (lf 950363985986175012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 9002803834970951778346) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 89619861569552) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639475) (lf 900806794946347038) (lf 3825639475) (lf 3825639475)) (node (lf 8707854109071898132620) (lf 1098994320306765886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307430383788)) (node (node (lf 12282159251) (lf 954870335600754742) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 123158993305676) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 7674701293364533772296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164312))) (node (node (node (lf 1543626759) (lf 3260709) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912192639614982) (lf 774702706844860440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581121) (lf 950349690724188172) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 6272640672762163413028) (lf 794719) (lf 794719))) (node (node (lf 112711552835723) (lf 3440987) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 954862082686615580) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013061) (lf 1044951123167608870) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 8781478938181588418608) (lf 16577798375) (lf 16577798375))) (node (node (lf 11879456905) (lf 878304192119652376) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 6863008545114027376684) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 1099008065611399276) (lf 1712209) (lf 1712209)) (lf 7315726417)) (node (node (lf 12416393365) (lf 1144030866671910996) (lf 12416393365) (lf 12416393365)) (node (lf 106115288703129) (lf 7822257255745224917044) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023641) (lf 6493920523659648335884) (lf 2023641) (lf 2023641)) (lf 1007733))) (node (node (node (lf 13745036271621) (lf 3162419) (lf 13745036271621) (lf 13745036271621)) (node (lf 7046750217) (lf 7379517368183718068248) (lf 7046750217) (lf 7046750217)) (node (lf 1597507) (lf 950340894765252622) (lf 1597507) (lf 1597507)) (node (lf 1843417) (lf 9002803831672416895012) (lf 1843417) (lf 1843417))) (node (node (lf 43432789794827) (lf 3375473) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477585) (lf 927851479636181020) (lf 4362477585) (lf 4362477585)) (node (lf 15772262603) (lf 950360688256548912) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 9003074054247129382960) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004497941) (lf 107215269134364) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 113261777895476) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 6789140484234552836104) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138)) (node (node (lf 12550627475) (lf 94567664025616) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610995) (lf 927841586850152502) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288969) (lf 6789194529629104635916) (lf 6510288969) (lf 6510288969)) (lf 17047486656)))) (node (node (node (node (lf 1204363) (lf 3293455) (lf 1204363) (lf 1204363)) (node (lf 15101075615) (lf 7527136352371890192400) (lf 15101075615) (lf 15101075615)) (node (lf 532525) (lf 954875279242330188) (lf 532525) (lf 532525)) (node (lf 1810635) (lf 7674611224670521081870) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 810734797835190300) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412634141899923931268) (lf 950373880517230612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 8560118003799113007142) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898509) (lf 3391869) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 123155906297886) (lf 133603213615283) (lf 133603213615283)) (node (lf 112713566560397) (lf 950367285863284792) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613))) (node (node (lf 954862087049461892) (lf 13826023502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 12483231802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 8560081958509419560968) (lf 1728659) (lf 1728659)) (lf 8523817079))) (node (node (node (lf 10000343173) (lf 3375389) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 106115691405471) (lf 950360685572194312) (lf 106115691405471) (lf 106115691405471)) (node (lf 794717) (lf 6567779561946705330196) (lf 794717) (lf 794717))) (node (node (lf 24740957921293) (lf 3457359) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234859) (lf 13422362652) (lf 7315234859) (lf 7315234859)) (node (lf 44535120437257) (lf 1044957720103157796) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 8560226092389193351210) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956873) (lf 878301992559493136) (lf 9731956873) (lf 9731956873)) (node (lf 3557187605) (lf 102266124582956) (lf 3557187605) (lf 3557187605)) (node (lf 61028197556239) (lf 1098994320709419076) (lf 61028197556239) (lf 61028197556239)) (lf 140203773452495)) (node (node (lf 6715326495144419672198) (lf 954870335869190202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023605) (lf 123159530176596) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002017000365523092) (lf 8560226073697495678984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543862660726840))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 126455045701766) (lf 102264782405656) (lf 126455045701766) (lf 126455045701766)) (node (lf 4362543153) (lf 950356287794053132) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 8781397866791225835556) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835717) (lf 3375457) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 900819985864507420) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 950356289807319082) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 8781505959779352690736) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 954870333587488792) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322573461) (lf 837764096744439852) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465225) (lf 6789032397843495747592) (lf 5436465225) (lf 5436465225)) (lf 1657385143260479568)) (node (node (lf 14563877001) (lf 6862873421732043227152) (lf 14563877001) (lf 14563877001)) (node (lf 101717040857240) (lf 864790092555223092) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728663) (lf 6789140486433576091660) (lf 1728663) (lf 1728663)) (lf 2089087))) (node (node (node (lf 4899086345) (lf 3326259) (lf 4899086345) (lf 4899086345)) (node (lf 3825508361) (lf 7084387477402337886232) (lf 3825508361) (lf 3825508361)) (node (lf 1630403) (lf 950356287928270862) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 8707691955289546227748) (lf 876647) (lf 876647))) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766673) (lf 954875276826345500) (lf 106114751766673) (lf 106114751766673)) (node (lf 15772246155) (lf 1004417077924724784) (lf 15772246155) (lf 15772246155)) (node (lf 15638249672) (lf 9003074055346641010738) (lf 15638249672) (lf 15638249672))) (node (node (lf 46732801187861) (lf 11543085091) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 139650057355316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858284177) (lf 8781388844198808289288) (lf 114912858284177) (lf 114912858284177)) (lf 8121131093)) (node (node (lf 1946329101) (lf 100065222246416) (lf 1946329101) (lf 1946329101)) (node (lf 138001260109995) (lf 7600923351756606799930) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 8707655913298387664908) (lf 5973286937) (lf 5973286937)) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126002723126591642) (lf 1008908579166224442) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 8707691942095406694412) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187370119) (lf 3178813) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046832137) (lf 837753101628162072) (lf 7046832137) (lf 7046832137)) (node (lf 97926681079912863791333380) (lf 1062965520066510862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 8560226089090658467876) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955787) (lf 3252619) (lf 113810124955787) (lf 113810124955787)) (node (lf 12886352016) (lf 139646433427484) (lf 12886352016) (lf 12886352016)) (node (lf 59928820162629) (lf 1071972721602969648) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 8781587028970692018232) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091763) (lf 113261912113206) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085524113) (lf 8560036922513145774088) (lf 123709085524113) (lf 123709085524113)) (lf 112434528969722038816768052))) (node (node (node (lf 1089541) (lf 3522833) (lf 1089541) (lf 1089541)) (node (lf 105563720712336) (lf 10200776728) (lf 105563720712336) (lf 105563720712336)) (node (lf 11658630516849915559964) (lf 950336496316022792) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1826971) (lf 8560081961807954444302) (lf 1826971) (lf 1826971))) (node (node (lf 10403029131) (lf 3211591) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 11543085084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217785703672605851654) (lf 950350791846445092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 9003056034351061729318) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 3408255) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213598867) (lf 7600878300367170224158) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306960629957) (lf 1071972722139840568) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 9003074085033454960744) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080563219) (lf 878301994975412276) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 7231952413996934955016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880247))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 9371657641756916432920) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309471) (lf 1004417075240370184) (lf 105015911309471) (lf 105015911309471)) (node (lf 761933) (lf 6789194534027151147028) (lf 761933) (lf 761933))) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7315267629) (lf 983068) (lf 7315267629) (lf 7315267629)) (node (lf 99135754527523827993837576) (lf 950352991003951142) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 7674647272159237783600) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 107212584484888) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852204085) (lf 123156845821996) (lf 7852204085) (lf 7852204085)) (node (lf 131405666967695) (lf 1071972723750453328) (lf 131405666967695) (lf 131405666967695)) (lf 139654017630414)) (node (node (lf 10330573028832560988180) (lf 1144021520621748288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8120705081) (lf 17046683768) (lf 8120705081) (lf 8120705081)) (node (lf 974919) (lf 8781695088973470040072) (lf 974919) (lf 974919)) (lf 1007675))) (node (node (node (lf 13355835527) (lf 3522857) (lf 13355835527) (lf 13355835527)) (node (lf 2617548809) (lf 10201530392) (lf 2617548809) (lf 2617548809)) (node (lf 12953575601) (lf 1004407179904008204) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 8707628904894762926116) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907620) (lf 954865381221548060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 950367284923760682) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 8707800048277673082928) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 1597468) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 1008900882584829996) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5436448841) (lf 6789041405042750504968) (lf 5436448841) (lf 5436448841)) (lf 1990771)) (node (node (lf 2080612379) (lf 837748699420655632) (lf 2080612379) (lf 2080612379)) (node (lf 4228341803) (lf 7379535399074901999670) (lf 4228341803) (lf 4228341803)) (node (lf 2023575) (lf 8560036924712169029644) (lf 2023575) (lf 2023575)) (lf 17114783983)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 10671546511) (lf 6863008529720864587792) (lf 10671546511) (lf 10671546511)) (node (lf 532539) (lf 954868682172563520) (lf 532539) (lf 532539)) (node (lf 1007709) (lf 8707800028486463782924) (lf 1007709) (lf 1007709))) (node (node (lf 684626317392527492) (lf 3162431) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 7600959361861928157208) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 950350790772703252) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 8781695104366632828964) (lf 1925351) (lf 1925351))) (node (node (lf 927820697673220230) (lf 3449251) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031319406406334308386) (lf 9371720695450234617886) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928551661581) (lf 950367285460631602) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 8560226103384309628990) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235077) (lf 12483584058) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229187940496) (lf 7231889363602151653384) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 134706416615604))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1409392645) (lf 1409392645)) (node (lf 123158188458128) (lf 864774695634042904) (lf 123158188458128) (lf 123158188458128)) (node (lf 69823350956087) (lf 950349690455752712) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 7674728318260832927758) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3457353) (lf 11476787339) (lf 11476787339)) (node (lf 3288703019) (lf 918828887084204060) (lf 3288703019) (lf 3288703019)) (node (lf 15503843527) (lf 1004399484933111844) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 8560081977201117233194) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750796) (lf 3539327) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061900174174208146) (lf 7084387480700872769566) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8707854109071898132676) (lf 1044951124778221630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307833233580)) (node (node (lf 10268893319) (lf 878307492667850806) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136309) (lf 116561655005256) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704738771093) (lf 8781478916191355863048) (lf 134704738771093) (lf 134704738771093)) (lf 1144050111280365750))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 6862963498122637312024) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 864796144299327646) (lf 1071972718918615048) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305037) (lf 6789203541226405904404) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017453136398098436) (lf 3424599) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7315234829) (lf 864790088797028380) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147973) (lf 950363986120392742) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 7674674293757002055728) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879456909) (lf 13087473688) (lf 11879456909) (lf 11879456909)) (node (lf 7852171285) (lf 7084360466799689891884) (lf 7852171285) (lf 7852171285)) (node (lf 8781650092566125297806) (lf 1071984268823871592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449944145)) (node (node (lf 10268893321) (lf 1144026468625399884) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719541) (lf 7084387492795500675124) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777875) (lf 8559928838321111941132) (lf 1777875) (lf 1777875)) (lf 17114816699))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 7046832167) (lf 8264952076524132401176) (lf 7046832167) (lf 7046832167)) (node (lf 12953526449) (lf 1062965519932293132) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 8560081973902582349860) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 17043571204103) (lf 3309923) (lf 17043571204103) (lf 17043571204103)) (node (lf 1450033) (lf 927847081589604380) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 1071972721200316458) (lf 5302231115) (lf 5302231115)) (node (lf 991337) (lf 8781695110963702595632) (lf 991337) (lf 991337))) (node (node (lf 1220629) (lf 107214597963804) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 105565196386356) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510223433) (lf 6125057697579801018376) (lf 6510223433) (lf 6510223433)) (lf 16443662515)) (node (node (lf 10671579283) (lf 79172890492944) (lf 10671579283) (lf 10671579283)) (node (lf 8254873643) (lf 7527136373262611120182) (lf 8254873643) (lf 8254873643)) (node (lf 5973385289) (lf 8560054939110678544396) (lf 5973385289) (lf 5973385289)) (lf 17114603713)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 15100797081) (lf 7527109330774125920272) (lf 15100797081) (lf 15100797081)) (node (lf 483373) (lf 8265069196502723313736) (lf 483373) (lf 483373)) (node (lf 1007643) (lf 9003074034455920082956) (lf 1007643) (lf 1007643))) (node (node (lf 900803498022609030) (lf 3440961) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90068884532266470469812234) (lf 1008889887468552216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377247941) (lf 950360686377500692) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 6789194543922755797030) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 100617462112403) (lf 105563719991326) (lf 100617462112403) (lf 100617462112403)) (node (lf 100344827939109294114947084) (lf 1071972721737187378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 8707800059272789360708) (lf 16846250155) (lf 16846250155))) (node (node (lf 954846693886673028) (lf 13422362659) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322675) (lf 113262180548666) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 6789194527430081380360) (lf 1745107) (lf 1745107)) (lf 134705476960436))) (node (node (node (lf 4630683653) (lf 3473689) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 1008889885857382424) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 950356287525617672) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 9003056021156922195982) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 12214255644) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 950367284521107492) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 8707691958588081111082) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956877) (lf 79169333723152) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579221) (lf 1144001175227400222) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 950373883738456132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999)) (node (node (lf 10671546503) (lf 1008913531129298998) (lf 10671546503) (lf 10671546503)) (node (lf 8120639543) (lf 13691191372) (lf 8120639543) (lf 8120639543)) (node (lf 8117540287063797563540) (lf 8560145008904202862600) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543863466164280))) (node (node (node (lf 2617368583) (lf 3309861) (lf 2617368583) (lf 2617368583)) (node (lf 127005875298439) (lf 9371720692151699734552) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592313) (lf 1004392886252634124) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 6494001601647080685604) (lf 778319) (lf 778319))) (node (node (lf 95117487743109) (lf 3473755) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 1008905279020367900) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1062965521677123622) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 9002839867066505691184) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026940553) (lf 878307490654584856) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025331) (lf 8264961094718503436332) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523156041) (lf 1099009165123027054) (lf 44535523156041) (lf 44535523156041)) (lf 7315726385)) (node (node (lf 101715094446217) (lf 684626310076760080) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 8264979113515059462196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777815) (lf 8707529812508821061644) (lf 1777815) (lf 1777815)) (lf 1007725))) (node (node (node (lf 40133852209157) (lf 3227955) (lf 40133852209157) (lf 40133852209157)) (node (lf 3825606693) (lf 7527091320773662916632) (lf 3825606693) (lf 3825606693)) (node (lf 565315) (lf 950349690858405902) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 6789203550022498926628) (lf 1843409) (lf 1843409))) (node (node (lf 43432789794823) (lf 3408241) (lf 43432789794823) (lf 43432789794823)) (node (lf 532529) (lf 954873077803057180) (lf 532529) (lf 532529)) (node (lf 13758980235) (lf 1004403883784994864) (lf 13758980235) (lf 13758980235)) (node (lf 15638249700) (lf 9002839868166017318962) (lf 15638249700) (lf 15638249700))) (node (node (lf 46731190542357) (lf 116561319460892) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508531) (lf 116560312827956) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085573325) (lf 7674584199774221926408) (lf 123709085573325) (lf 123709085573325)) (lf 2007157)) (node (node (lf 12550627467) (lf 774698308798349328) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 954863184614424630) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 7231916387398939181068) (lf 8120967257) (lf 8120967257)) (lf 17047486656)))) (node (node (node (node (lf 1335435) (lf 3375377) (lf 1335435) (lf 1335435)) (node (lf 12953264273) (lf 7527172381168909221904) (lf 12953264273) (lf 12953264273)) (node (lf 532509) (lf 1008922872817385556) (lf 532509) (lf 532509)) (node (lf 2056413) (lf 8560054940210190172174) (lf 2056413) (lf 2056413))) (node (node (lf 1812045835) (lf 3227973) (lf 1812045835) (lf 1812045835)) (node (lf 129204227498123) (lf 819741997224149020) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412670170696942895236) (lf 1044951121959649300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 8781478932684030279718) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602810945683) (lf 10604183582) (lf 133602810945683) (lf 133602810945683)) (node (lf 130305886871693) (lf 950373882933149752) (lf 130305886871693) (lf 130305886871693)) (node (lf 893035) (lf 8781695128555888640080) (lf 893035) (lf 893035))) (node (node (lf 954862087250813060) (lf 14228676692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651925158) (lf 139650460008506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 8707655911099364409352) (lf 1744981) (lf 1744981)) (lf 8121147495))) (node (node (node (lf 11074084997) (lf 3391773) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 140200686117051) (lf 1004403881100640264) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321693) (lf 6789140490831622602772) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143965709) (lf 3539279) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 13690830876) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 1062965521542905892) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 8707800044979138199594) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015049) (lf 878307490117713936) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852171315) (lf 105564659515436) (lf 7852171315) (lf 7852171315)) (node (lf 100949364644900102929465414) (lf 1044949469739245648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758)) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 14228062292) (lf 3825639449) (lf 3825639449)) (node (lf 729159) (lf 8707800026287440527368) (lf 729159) (lf 729159)) (lf 13872496542763149099064))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 105563317338136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047669808) (lf 1004399483322499084) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 6494019616045590200356) (lf 1827023) (lf 1827023))) (node (node (lf 774698310208405636) (lf 3408225) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 918834384642424860) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 1004399485335765034) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 7674728336952530599984) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 7822320301741961707564) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 7674476113383164837896) (lf 44535523123217) (lf 44535523123217)) (lf 1657385143260479536)) (node (node (lf 14564139161) (lf 7822104113566684741648) (lf 14564139161) (lf 14564139161)) (node (lf 105565532897432) (lf 900818889574252596) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827015) (lf 7674584201973245181964) (lf 1827015) (lf 1827015)) (lf 14093884496544902529118))) (node (node (node (lf 4899151881) (lf 3359031) (lf 4899151881) (lf 4899151881)) (node (lf 7046897701) (lf 7379535382582227583000) (lf 7046897701) (lf 7046897701)) (node (lf 1663171) (lf 950357387439915022) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 8781478931584518651940) (lf 942183) (lf 942183))) (node (node (lf 113809185431691) (lf 3506545) (lf 113809185431691) (lf 113809185431691)) (node (lf 105564995944592) (lf 1008918473160097820) (lf 105564995944592) (lf 105564995944592)) (node (lf 8634004080183119200394) (lf 1044951123838697520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638233288) (lf 7674728341350577111096) (lf 15638233288) (lf 15638233288))) (node (node (lf 83417800140907063963435012) (lf 11543273516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 102266795671606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085573265) (lf 6272640657369000624136) (lf 123709085573265) (lf 123709085573265)) (lf 8121131061)) (node (node (lf 10478164980977407000588) (lf 102264245534736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855786745484361882) (lf 7822284280641524072506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901657) (lf 8781442889593360089100) (lf 8120901657) (lf 8120901657)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p28914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36fa182c0a105620a42124cf791ee636a429c8d6d068a3de411c83051f0e36441248db5120609340068259072a36941f48f79060a3e1c6c882491b6a08e4481824d001a097436f8dc10e0e09641ca8da5008a357c05083711f2214e46b6880110ee201415d886d052d09261828f910e6a0922481c5391ada1b146e18f79060a3dbc35d84e51f2e3dcc6d48dbd0f661a8c3428f871b223e446dc803708ee08e412d825d00a201946b480a31f1a0f9c6da83951b4a05843b4800b0f0e240c3fd4f8d86e214e46b686c51b863de41828f6f0d7613947cb8f731b5236f43d986a31f22092439a8db5072a3e327c3c2391eea093434286871f0d3e461248f79047208d411b8d911b4a3dd412686850d0e096c18a82a29eeb0034007825d0d1e0a92124cf791ede36e411c824b1eea092239acf791f22370c11c8735008a09343608f709f1b36943b488010f0e21d4481c91712051cd629c8f791ede3e446e18f7306d61cd47c64f9d8db21bda7c8c5391ada3de47b98da904721b14126824b001e01141ad8d5f1b4a07f40b083e506e6115c18688750ffa221c21382cf05763e166df8d9116871c3c152480182c20c32182cf79060a364429c8d6d1002357c0fe8b431ef23e146e186c50472003c1264879900e21e25a1c239054a1c3c6df82cf154d20067bc8f851b861b14234c23908d10c167bc8f731b520c146da84571b0a3e146e186c5046614e46b6823907ce2004435c1fd01420aec21382911f26221a42ec23904990c167c28dc3060a1b147bc8239049a36fc022804d1abe36e4299850f059e2d0a182cf851b861b147bc8239060a3e446c882bb1003357c234c04504990c166c28f851b861b141198f791ee636a411c84690e5e1c04384870f1b82364436883051ad2028c02b829510d6200442e825506ea092c1ad8da49f373e4c4094f9988f60134363849c9f2f167c2d28db91f1711ec02686c7093d3e166c28f791ee63e2c6de82731b511cd66af86c11b721abc7bc8f910e6a364428080a105763e127c5c5391ef23dbc11c86bb049a01147c58f8d9abe35b40fe8f8d1b713e2e7bc8f6f1b721aec7c58da50472092c12680451abe1abc7c88d9101420aec7c285010e623e5634786f69f27245c4344f918e1e1cba7c7c70f0e613e366df85330a1e0b3c5574f8b846614e46b68f791ee636a40b0876906ea0c4443a87fd113a240c7b78db908ee1abc01b85a50f0e12243d984b70dfa36f2182c143060914e67bc8239009214e46df86c104993e2611c82489f0f09747c0c015054914e67c380491ef208e47bf82508a6714e430e85329ef308e416f82dd05a236fc6af8d911ef23e046dc86c7049e3e046dc86c705be36fc16e8d5f05a236447bc870305560ccc7c38d6d1f1236941ad8f7c9033236c40c4f89805e07f423d80a1046a0fa40b0829710d21ff4409882b019a060c280859f09413e1e1b28f7c9f030b746af82d11b22028416f8dbf0e0608d415586ab0a1e00cc7c08f851b4a0fa414b88690ffa204c06681fd0fb235b41b28dc29f0b00cc23b835906b635b46e181fd0b4a03342458f83902a227e483889e9f030b746af82df1b7e0b446c88f790472093c7bfc6c51efb1f646e14f7b90d20a527bcc0a10e0608d415582390022009c0268245009236e46b684770d56143c0fe80cd102620543fe880510d2227c14b848b07c60fa42d28da51b863dde3b7832e9ee708e47b78db91ee6003c01380450092357c6b68f7504960ccc1a983611b4a370c11b81610ed216940fe818310561ff443a831307c60fa41508d909eeb01246b680451abe009c007847704721a1c35186c10d8a36fc6e1850f0b4a122c44f8805102a0a946c880a1057e07f40664f738472092412683610d82370c7b8c7d91b7d3dbe11c804d0d8e09327b6c90710a53dae356803504853da638c80b5054d23b640288ed0d053d9e0578f658e2a0a92399c7330d0e1cd2089c92510890446088801502253d8e3b78f6186b61e4a510cd77069635b250fca210ae2159c50f4a219ec2287c2ac8a209ec315b42b28c1094e70edc1e58a72944b159c3768f1c943f28942ae8a1e9b7711dc01c848b090e36ec25d85a51ad936ee6e184bb1b753d7e05a86349ebb1dbc35b878c816302c431a4f5b815e1c3c1544b358de21bbc59a46ff91fa22ba37ec6ff0d0a1bf27acc65d0b2e18042f44f5784de098c6bc4f558cba15dc279854c9ea7136c26785e898cf1c543a14c6598ca319c2f44f518e2e0a92275c40703e31f4c3e886a083df07bc10981f10049139627585d309c93d3e23d85b30d861282388c7130e2218d27a6c60b03c53d2e46f8f49923e230a462c1f1016d21060ff88c5121e21027a3c63f03fe19a47a2c83f123e237a289c4ef0a253d0e27d85529547088c5514f418cbe12a427985750a993cfe32e857b0952154279ec4a90cba15ec2a64f3b9b02365c1398d9c8e8f1c5415447458e8e1a3c3a24f39908a24944184bcd8fc224b642688e71259100638c863487ff100431983fe83df06cc0f7821294e31adc37a43bb8bfe0ee43dc43ad8caa17b431c866a87570eac1dd8bf1075a2f721d5ca8d14f60eac53843bb87760ecc5e64f378356081279acdc11b7e1d346cd4f338caa15cc2fc866e9e6317e43334f2f814e02ac31a4f2d846a0f9c1494f2b82d20cb2794c04301c1) (ReplayFast.packedGroup 6 0x1e1e1248d77047e1e1c7d3467d9f4e08fc1248d770cfa1e1e16482b50596357c6c88dbf01521c3c482467d849235dc1ab8dc30d620d546b6803506663e9c11f82310486214448b885b10d21e1c7968fc106620dc41c383891b6a36140028d9105a602a4150400587ce0a4c148867d000a09527e0c01d0022053c06f82e11ee121d62d28db910ea1afc7b84875802221d47b84f2d8f0e09246bb823106ae370c358833306aa35b401a824310ae236c451885511e620bc4298907102a08fc6228c471abe07f47968d8504d236f47e083310022008c0af816b0306167c2d28db91f961ae424f8f530daa1a827e5c6871f9614042504fc1849235dc1ab8dc30d620d546b68035188a311c1c5838d0dfa12dc7a98fc09f9703340508d910e1e3dc2482c2d3054d1e1e7d3833306aa35b41ab8dc30f0e0c641248d7704621ac401a824310aa23cc23783df037e1a5c344882f12093f262568024920b09246bb80350fb21df46df81850e5e07f41708d5e8f0f1d9c34b8689049235dc11886b1006a090c42a88f3120a214c48388150f0e1f642d28dbf1b721cb439785010a560b546af8d9103fa3f1e05080cc9f8b1a4434486f69f8336e47dec4770b4a12227d3cd9b049235dc1318d85071208fc13d8fa6855b08c415680a3052221b4483885304853cb611f83890662005c12c4805847e1a3c34b8261002e0cc237dc7071e591aa611f8015003a098434883308cf7027408d80c4869302841248d771b6a08c41a483e705210d2642882491aee00c46da8231188a311c436880510ee0d246c286a9048619ec35186b10d4e1acc1328dc31b7a36e46d486fd0dee133c26d86910d2a1b541f385e90df636941bd830e8df70d5c1c5816b06591aa61a48d85051e092405c86a905d5076635c83d907c20e2c1c681d91ea617a436b86fa8d531aa46e186bd066609246bb8c45188e09941348da91b7a288437b86fd06761a4434a86d70daa3694795879307163eee30185e88d5309241a68d76869321441248d7700623eec6de86d91f7a36947df8fc1069236e43548dbf1f871ad437b46a988ee09246bb8031113a143c35484871b8612dc53843498db208ec1248d771f86370c1a48da90712096a7e1c6b9066614e27e0c333049235dc35186b10a72370a7dfc6d9049235dc1188fbe9f7b3eec6de86d910a209246bb803104623ef47dfc2430d461bda7dec249067635da7ddc851049235dc01882310d4e090c13f8fb91b51097e035825e9e9f012c7a74fb9866608ec1248d7714420cec1a68da51b860e243b78f2a9f6f1c243974fb383ee07d40124fb1846a0f9c22c886a8ff71fec0054fa383fa2a9a7d0cb431b7d3e460fa84029eeb08cc1ba830e8fff1ffc0054f738ede370a79ac6c10e5d221e6df80a9168521d62cf85a51b72201e23d852b09411ff623b86af0b4a122a182c5270a3618d2124c2491b3608e418282ab1f423dcc12643059eea370c3ec8dbf0d823dd46e18887060a004401380451abe01246b687d91b7e07f46d48f910492366c11c87fd0ece1da479a8da51b6a0d4c197845904960f8c16c8427100e36423fec305009235b47ba8dc3009a36e42d280451abe07f4013800f110e36a47c88fb1048a0d4c6d2823702c2060c41587fd10ea0c4c1f48fa31b213ec67ba8dc3060a009c0228d5f009a36e40248d6d0fb236fc2d281fd1f2209246cd823904960b646c88235100e3ecc6da8fb11b4a05841f48183062620ac7dac91710e93ece22c83e7084d3ec64438da908ca0e1c1ec4f3584721d9c3b48da506a60e1c196483b8392203e407883a860b3cd47d88d6d110e36a47ba8dc31f2208e4360824d049e0b641a98d911b4a08d41f4876902c20c4c1828877120e21b27bfcf7f10e93ec64438da904720d7c1278fa18d761b047d08dbc9f5f07541f04fa19b7e09243ab8d9a910f09246cd82851b7a3cd4360826b1f41201e0508235110e222c3fe880710d2205c14a80cd0e0214043964fad88f612827d5c6d30df13dfe48b88869e6b3dfc79a4fa19f3a36127c6c0a31f5235a279acdbf04923cd27bacfa10d8a09247ba82d91f193ea6032825c9f4f096c7d2c6d91b793dd67d086c51f2209246cd8239049609341b2836106b6003c0228d6d1b5236946af81fd08ba08dc7d18427110e1ff47ba88751b0a0dd44004fa384720f8c1504fa18d8a3e441248d9b0472364411a8fa1049609341b2836106b601146b68da91b4a357c22e83e910d53e8636282491f1a364436282391f420f8c1f48da506b63ddc008824e9f430b8c6af8d91046a3e441248d9b1f420d941b08d6d1b5211744354fa19b221b1411c824f05c6357c0248d6d03fa009c05082351f2209246cd830510d621a417a87fd102603127bdc7fd1ef53e7e2a485e89f230ccc11c8f910d82093c0248d6d069e0cf46e185391b493dfe7bf8dbe9f2f08e402686c7049d1aa635484770066143c3c2848a9f233e446e183330492366c11c8347067e0d3c6d48da51ada012412786890d763cac6de838904de36127c8c2490d8a3e366df8f359b361d5c79a8dbd1ef31b4c37b485f900a217a478c873101b1a0c40688f09ee701141628d5e9b831cb4481c70b0e1a18d2182c2ab04920c146cd42578d42009412b86a1004a1eb40dd83a48e6b007414d832e8a731dbc3c74305860a0a4c6af870305c6)) (q (ReplayFast.packedGroup 6 0xa444368869120e245c42983490736357c01c82e11b7236fc23d86b90fb23dcc350487582161cd603185e88b5f23cc44545ad8da61d02250c16906ba3dda1ccc0a30529009e013885b1b09009e0028da9049235dc1cc8d5f06860b846df86ad0652364415582310942090c7b580271ada05a43ec8dc306ba065228fc23f072a096a250c701055609246bb823110a2245c434851f052e0f8c250451f8d1e08fc7c644a18e0209246bb8231052e0f9c2508db487331c041948d91055600146d482491aee08c401880a106860e641cd44a1872a20121cdc2ab000a36a41248d770462090c35382651b7a3efc6c243999ef621421a8c211089d0cae32685b886530aac0028da9047e09246bb823105aa0b4c6df8d5f06861ab4018824310aa23cc417832906a235b40fe8399053e0cc4195801d02be0dbc15481830d0e167c3c643998ede3df214fc2d31abe35b40fe82491aee08c415582d51b7e1ab401880051b520d0c1218853120e205411f8399001e008404d829f0e6a03341b785010a1e36e436184a1093a1a842d684ab09d21b6428f439985aa36fc11f8c4705521d1c343868f0e2e1f646e185af10b636141cc839b0fda08fc3c684730fea3d64035825c90b700143c3cda9049209946bb45af849235dc0028da9072a147e1328d8487bb3d4c37a435185aa36fc1a8835d1ef90d460b482ab05aa36fc1698d5f065208fc7bb8f7c865309246bb82310d5a00c40028da90686090c42b88db1146214c483888907c60fc46da8457084e1f640fe8dc31ada0d740b481950332012c6dd41d9815e0a92002cfa708de0d441c48d85070e36d41948323062a0dc47d3823f049235dc0ec80051b220f741558faf0596221c6af43dd800a36441248a2117aa370c59c82d51ee100161248d771ada00d45108231056a001448b885104860f743588dbd0f0e370a0ecc351071236141c38db506e23e9c1248d77046221d40ec82ab05aa0b846c88d5f000a245c1a441d990ea0ca41248d77188a311c2d78db910b6364415a8c47188a3e9c19488750b5e36e442d8d9106a20e246c283871b6a0dc41248d770462001448b885103b209246bb80311abe14ac28f485b8d7e0fec1fe870f060a1cc20ecc32906a20c546228c4707ba07646de45af90ea0d441c48d85070e36d41948323062a0dc41248d770462120435980391e5a364415a85af10a2245c002c85b10d200122d7c2491aee08c412183dd069a36f46e186b50b5d3cb61a8887506520c547d38c45188e0fec1fe8f2d1f5e357c1eb851e9e5b2ce420d8b3e90eb0d446df8f2d06520c5419088751abe215c46d88a31f0a3f046dc85330a1e2e8c20d8b729f83012c0ce4f85849235dc0188dbf0d5a167c5a78db90b663df2796c2491aee0d441948321062a3cb401888751abd3cb61248d7705961ab41a8832906460c541188c45188e090c1ee834d1b7a370c35b81d90b5f1e4c37b86fd0b5e1b5c2714dbb9b72167c5a7c4770a1e122a43ac04303aa065228fc0430a3d1e1e35b878e86a31e1c6df83511b763df23c3c2491aee0d446dd8dc30d620ca41f18fa704622d3c3c381f707f607cc6c88875056a3cb41218851122e21a414880a10146357c6b482e10272037c006810a9e5b09246bb8027007200c46dc8d5f0a560b840734dbb847e0d5c3b7832c969f0d4419483e31f4e08fc1248d7704621c2c3b983fd065a3644199835506ae0ad46b68dc3006a1ac4121885110ae245c46d886911462d3c1708d5f1e5a0a425a7c2491aee370c358872f0e661afc35a85011b7236ec6de478786a23e9c11f82491aee311462387870a020c141eb8db91abe1acc01c8f2d1f5e3e147d782491aee00e4359847706a208c443a8b4f0486167c42b848b1f73236c4514faf84920b246bb4f85849235dc11880cd102a241c429887504853cb604d80a11b220b545a14b4f83fa35b41aa81d503311e1e19483e31f4e09246bb82310e660aac16a82e11b22357c0508787052121d611f82491aee0ccc1a68f7306591e1e1248d77006208c4436890710a60f746de887506660d5c3c3487586a208fc7e2832c8f0f370c358824287bb09246bb86a704620f7228fc14f01d10f761218fb91fa10d4600e8351055608fc1248d77056a0b2c7c243d78a3e14b431a4351849205a46b68329064e0c6c0af8011003a0f8c7d38a2106a236fc1ee83d71b8619f635e878e87af09246bb803504621ac4121885310aa241c4798889105e05fc21381bf08aa0f5a1eec1fd1abe053c17080de86a33df40b48249144235b419483270636057c1a881bf07b90d461248d7704623dac42a88f3105e00d40c0859f0f210ca67d3846f049235dc33e823f169e0cac3b78dc3065205a46b683510f0e08c4358803504862154479882f02be3cb41ed81fd037e357c43a8180969f0e246c2867d169e370c3b78bd59f821e3a5a7c3871b6a0e341c587870cfa3e9c1248d77069a3f3c7e98dbd156a09246bb834d17aa2f3c5a783e71b220b4c6af81fd1f5e35b25eac2491aee0d343bb8c45188e103437e83e11ea6182c0ea8db90b7635b42d28bd49fa709246bb83891fa309a46c24fcf88de3e9a7e6c1691f97010c0ca4fc1849235dc35b82691b793cb63c3867d047e09246bb823106560ca43b7815f02d2370c6b686b1006a0d44121885511e620bc0bf81bf07ad) (ReplayFast.packedGroup 6 0xec047505b8d6e1e3434886f6898f1bcc2634fd9876a06946bb4dbb8b4a3422472c71d0a6522be17c87629157079c49648399156130a41ac6551b76239447088e7121e244c41a904a8b6b19547ec44c78b2e01fc2ff83cb20b6172c2e381c9106e20e447e88e7115e244c26387bf09021ddc2da47bb9ffe1eea803c5ff0c96401a825c5ff079601fc379904a8cd71954335505d876e1e843dc505b8b2e17fc1e586f320b21ef42e48911122623f447388af1072131c0e1848102de16da82cc5ff079601fc379905783921e1c3de505589e6193c2bb852ea0a7196c0d182049fb708e47ed505182de3e9a456c90f1159413e7e981c2a09b17f40e448439136210a825d03b039121de4838876a0932f543de4c47988e170c2e08bcca08f05442975045876e410e3d087bca083036401245a98b2616a281fc1750c8a1e046bb503d82ee35da81dc5cb0f79392e72581fd1bf540e625284c89ee719247b950378eca243448788f8906308e41b4424d86d209341b547e188621e741e3865b034617fc41887e09013002c46d88089fdb11247f650358c7e079c7ebc65b1fad40ce0fb8f65847a3d92818c6b50d4140be0d181c6a05b07dc27b8634a05701e40e44f378cb610dc79b50298b2605bc2d5424d80920932813c6ff106d40763de8739203a2442413c89b104d40966e38d7d04d2362245cc9251171408e369873e968700ec06f41cb847a2d0a0e1c1cb0b86070a810c5930be205f43c086450b553e962cb8fa4a03f02fc2ad812e9147165c451501d8ec623ee47e88fa9fdb0c5480e4f678dde1ef279dc7ab1ece3efa484c5f31fd9225674c82891e7520c64928895121220c422f87bd050e072280ec3d1144116e62cb85b89ecf1f3c22481f31ece405a80dc435179b19645e6439f8bfe0e7a803c59302ee401a80cc1930316009280bc663037207cc10950158dda1322809c5e50bc60e827b9c0bf03fd248e2798634908b195431e87c11ee51f864228923040a185c3f050118c86230a1cfc1c70f0e1ee21cec39d0bce0e7a461c7c10f3a164c2f8877d1185403e3228177034635da806cfdf0f692f365e68204a017187c3108402a013164c803c77d0b5540162a38110a00718147d748c988923cb2461c5ab1186232448f88e71216249c49087b50fbe40063a487da9fff3d244854ffd8e46289243fc92510fd3fee48587b89ff33dc448448cd924a23342e64ff78f4a1ea43504dbd8c2e36f27fac7770f713fce49588bd91fa22f27f8c1770efa35da7f7c723017e145a7f6c177038d24b632d843712593fae3bf87b89fd317dc31f866a9ee71f847b9866a9ecf3d9c20245b9832216e27f3c5fb1fcb1bb43de4fe3862a0daa333c5f50ade199a7f0c59b0c693f7e2e384c89fbb17240e24fdb8d76092a496c7c1125a3cda7ecc63f1b750cae2cb832a9faf36ec0d188e9040a213e44d884e9103243c4404fd58c7e17e46dd81c71fa723847e8c90f106924b64968dbc9eef3ddc4224fcf8086065400e80e69f83166c3e587749f7f19843e7844b0fd93ebe2cb86510b713e9e2cb85b89f4b12342da4fa18d6a1cba7c6c06f03913e162cb85b49f03239c4724f399e72071a04cc1b7095a17a204bc097001a02627bec31507fd3dee18a8402988f19646234f77924a2372623c66b11ba24944228923188d35de2f985931aed3dce46e8f71924a248a796c3150741370e08c81fe9b7f19643d1842f0fc136f632c87a3086e1f826ddc5f90cd536e625484e8923b247c48e48ab9186247c4554d858b2617b42d58f4b075935de2d581c71adb230c48f8832988f08142e587e0909b239c426483f923e20fa5eac8e511ce244a510c1b10f560e8227ec1f709fa18d2451c651091a16da445c3c90bfe0722434c0a91ec91b8e37186e10bd1216e38a874084bf08ec371825e90a7010c07347879226147e4738838894302a406f43dd8d6e1bda1cdc6b907b90a7e09c80de804f1c3c05482db054d00160028da9049235dc01382771b3503a636f8740816702cc31a4027804e00146d482491aee099413f8d85053e36f2013c39b049235dc15a8d9107363ebc6af8027047e09246bb80a905963e82072c0e5001e03a21cdc4731b6a009c0028da908ae2cfa1cbc6df0e2a3e0413043498e1e0a8a14fc23f072a1b6412d40278692364416a8dbf004e3df20afc6d50ee20e5c3f487ae804f1dbc1248d7704620aac0028da906860d246c882d51b7e1ab41698d5f0062090c42a88f3105e009c0df823f053e0e6c22b841f1b6a0fc40af429f8ede09246bb8231055600146d483430692364416a8dbf0d5a0b4c6af803104862154479882f004e06fc11f83e30832057e2508d6d053e05fc0af8330894308fc250439b800a36a41a48d91049235dc11882ab06860b546df86ad05a6357c018824310a6241c444842703fa35b4239835d16dd0e66361878e869300141a487871b090d260028da9049235dc1a182ab047e08c413f8dbd0db2221c28f8d691b6a028c1f3829110da21a4483891710a60d241cd8d5f007200d41708db91ada36fc35c87d91b861dbc1ae878e86531c1c1cc402790b6361401380650651221e36c8fa8865300146d4823f049235dc13f8fa504b9009e6b483291b22028c0028da9049235dc1a1885b1b0a009c1948d91055608fc118827f1b7a1b6428f8db507ce))) (q (q (ReplayFast.packedGroup 6 0x2372884c47f0c69430e3bf90c2a20f1b143c6510591d2209c09851038c7219a284cc77d2131440603d86ed0f0d43fe36986b70d413cb638c80b50549311e2eb85d508763cb23e4c1ed086a1f24623480b9016002a87ec6bd21f71c2435050f980f20f2c79848d191a23ee424350f7862a43d63e78402a1e71f043ce87db0f6a1d243ef50f187961bbc3df50c581e643142a1412d81e604b2877c0f3040543b642e800d04b92d96006826094a343b452885f916c943b62f985ed14a5216612188a510b143ae39e873b0d4143a635f849c840b079c1025077896a17a2289c6410a2641dc2d350e78b4e43967ff87b48a831504101501fa03e1d3428b50e38d221e3a7a2cf450cd5438605280dea1bf0ebc3dc50dd8f9e1fb286dc4a90a9543663098516a1af22cc45684c2a1ab18c429a50d3894a2a8a83dd07b0b5543463799044a01b01f480650cf86461dd2866c5d30bca078a846c8ad11664232865c6c71f593d761b38f5d06dd15062e48540a19310cc0f69068a18f1ce42a285430b92431630a8202921306941dc8908a1870f0c3dc50c18da61d0a7b5c07b1ed542fe39b87dea17b011c24e50bb8a7e3fcc3ef509b834603cc0e28fd121353f7625280f31fba426a6b6cd6d0b553f7645684c88997132c26485a51fb942e632181790f0a16aa84bc1b90f5611341d044c58bfa1ddc2de84810996425c26250b78cee08ba85ac7ab089a1fb27facff51f4d42be3e0879d215d40a63bb9028a1671f043ef50b18786071c2e587b8a15f1ce43ef50ad808200ec29950ab8086037a854c7a706321dd279bc6130fbd36f60898f711b7a3cda853c1f3062a405c20183ff0fa60762852c7c121471e743ef50a187fa18d23c3d08f0f0e410a84fc1f304250c5e348878c836b06d418b509d815e3d9284dc849117623ca84cd08f0f0e0eea84bc5c90f6607227b5c6ed0996132424085c90b8e07143da816f1ed5425638e8760a0a31ddc82850438772410a849c4a90a99424627b8530a11f06941dc81c8908b1e74422508d8efa4036376900ca117175c10950898d7a1cba843c4f50c6924060dd8900a0fb41f446048418c9605dc4209006a10b068c0f38202a10718e43be83ad1e96169a840c63f0cd6079c83fc8dd20fb044c101507b9e92237c3355079890616a42889077916e231a41cc641090620e42d45073a0e61fb20d9c1b3004941d63918760a0e71cdc2a24317862e05b27fdcfff0b4d1e5e279854a8f231e5c34487909aef17cc3be86430b5635dc7a485cb1ff541c630a8540a0df1b7c130506d8e221d0a832c5bd1f320dba831c6b9093940ee7e888b30bfe40ec4844fe98bfe05dc8038d6d9ada07127ead01309c5130e26187b49b0b1c8c3ae4b4f91662d3c6c284811ed71ddc2de4f57809a1b1c1284f4797aa19ba261c5c70985361637687be969f22b445986ed0986171c3de4aa389de14fa539c31507392496064891f9006205248cc3b520c5245e3bb87da921f00f402085b6921b06ec483c0610bd1241602485ba920306d401248fd8a2214fc45c88b091e7195c83248ef8caa3f52435c23510d507be33181ee91d719547a348e78c72361246dc6551fd102663318098869308f41a448d9847a241246bc6ab169d0e5e11e839691ab0f1c53948d384da3d5a400c237100108c61188f6a9137085c55142078cb6081a337c6550cdd0c4611b8310861f08dc1874313846e0c4a186c237061909561198254852b08d414a4291846a0a4214bc235052d0a4e11a8292853308d414c448788ee121a244c4770911122e23b848a848708c412145418cae15022d5c5930b55169e2c985a68cdb195433642038cb6080a104c65b04111f7e32c87de8a8b195c2a2453f8cae14fa2a1c6570a85219e44d88669153239c4544803920e200a416c9071059204648388108fff24643ff48b791fa22da412c8fd1049219647e88648b9b243c2e648b3921e2432414c91f1051229e48f88b28edb24943b64893924a229a0b1c92502c5202e449880a914b224c452481d91b62072417c8f3105d1a0e48b86828ff7245c3fd488f922e223a3b6c9010ed91a0e475868291a323bc341461991ae1862467c8d50c3122a646c8618914f234430c482991a618622e6c8cf0b99129e45384a6901722a425341639052058a005c80b0015200e401800aa0d71e7480dc7c903da406a333c6550ccd41a60d582058cb60812334c6550cd13e9630186511f490eee3d083ba8ffb00dc3fe4329846a0ca20ecc23d03b13ea611d8fa890d308f44344f5b847a3d6a7b1c6c51ec5419e36f8c669ea308f47a84f438cbe3d0a3a3c23d0e8d094611c8250849f08e4127449f88f6127a3bac59b0ee905b62ce816c849708e4125426184760982150c23d0541097611d825c84b708ec12d4259847609622dec5970b7916de2cb85b68b77165c2dd44ff88fe13fa24ec47b0939153632f854c896b11f425a42a9847a0aa2151c23d05450a9e11e82a6854b08f4152454f8cbe153a2a5c65f0a95154632f85508aa7197c2a947ed8cc21fb26d2c0051b490cbe11f832e866308fc198432d847e0cb2795c23f1e55405e22390169f831e947e04027847a009a443c23b110d3da611e8f689f0f0b447c342138cc6084a832c2030c2a1502831c1a51e6317e432a81c91fa63cc2830c4f30a6920ee41d88e8a0bf) (ReplayFast.packedGroup 6 0x312a691c2870506348a8b2c285050e30fa8b1c41917353dee31386251ef5453e01781fd229d458636c9150a2bf017c12e515d80be09628adc05f22b31b6412e5157822e08a28aac63d0f91454e54980c4a2a3097400d86a0a29f2064062514d80be452e36f825ca293028c14a5147822e04428a2c7070529450e08b80e0a283198432e87f0a27f017c012513d8e521a82811c65f0cc21c54811513b815e1d1a89cc1e70c7e07fa881c5ed220544de32f86610e890dfe36f8fa886fb0dfc2e5837c94a309ec1408d96839b0734528513586d216cc1b340c78066121c7c180c6a26701ac032854c9c9f44cc727834b1ced44ce19e833b1c7d44c63b7832c982315a46084c158ab2157460a4c118ac215bc608512f8e121cb2462c107118944b625187370aa544ae26e86b90082127a096c55b025944a62fa866ea24f01947f250d78bf61bb486b512585460aa405482ec9eeb1da47ba51238e1e1b0416c873081cf0b5c02280e6a243448473d8e5b04e235e2890d12104ca09f46c351219b56099c74e511f91f6238a83cc4b70de936066c0827b04de0a1c6b74d81a0f20a041348d80a0f341e46b9511d9cea0b24700511ba2360abc1608e64a23739bc15a8eaea23344646fd82c11bc1446616482c51cdd445e88b82bb0592399a88bcdf1056a378a88ac00f003a065a106c00d002e065a056c20d015a042a889c1d3011d444600c801b1fed4406360885ca17302fc09950a7876e4122125c6c50495426e0228f88a0fb3cbc855494b92961ef283dc715054541e613a8e56a09317dc37790490cd50ebe83c83b9075e296283cca5b07862daa3ddc7810f7541a6360824aa0a317dc335503d8a86183433441098212041c012503b81520382819c0490b793fe6024804d0b6d3fbe34387429fcb09843d486df0fd920ce0d587a10bee10dc4198dbd9b7a19aa7a3c8b31fa23fba451c5f70ade3d1c7f247798c063e94451877702de1de27fac5ff22013fbe2ff8fef077514fe309853e9fdf41440e347798f421de27adc6010c9a3ce67c28f391f4d3d2e0f982289e773e9c7c281691e73012c0ca4eb58c3e18842024a958f4217fc86481ed10922a54459816f1fe935b63e087b91ff21f7a60fc60311452f8602180470b6d2606022898096d3029408740c18fb6030486c4b678bf219aa5b1c62f0a5d2d762eb85e509cd2d6e1dd8bd50b69202e0d181ea8d9b12c4081854c897312e4366880a96b31e144734b578c7241ea5a9c1a30e092d460d288ee965b00ec070439f8eee0e7a475c1a511d506ce0db81b2961f17c42fd8a90953f06940d18a9e8f7717c43dd85aa961b19140d2903c9617079c8294a9583563ce48344a3b894a28ea3e6c7cd0fd92a4e7b6881494af0b947ad82ec94ab1dfc3be8be094a7294c16082b5059237a2529ca531bb60aec72f4a53855e0b146ec4a5182ca06f2527ce0105763ad2526c0490d8a09424fcc5f713f1292e0258fac947701ec84d49f98be217fc54949d98dae1b542f44983952a17e460f49818d820b8c12845a9890616a24a6c4371711252e5ea8668929317fc4598fd10f7a172c0e34925801e0a92475c1a31659230e051829090830b6c0e548338c22183c5e64783853a1a823bcc1a5073d1db62b9866c8e0b05d447746cb88760c54805419f9e96408203ac3cb00e906660cf801103311a0e2b580bf11d507ae0bb88ee80172d145248b3f154e002c10e822503d619640bb864511862d2230ac1a303ce17cc0bb86451ada16ac46088cb0226210c6e1820283d72cfc0f587ef161d07ae59f87ef16d207ac4fc44418bde41e20f5c1a303ce21048038fe9023241f20f4c04501bd070e1e583ad11c21bbc81d4163815e009203ac0790385002e5288aa702c62d1459f800b03d6294c5858b6702ee07a43be890b106642c45a8807516b507ae59f83ad11ba237c4708f711166247432281e9129628ec52a877d21e6106452b8f3b149d07a67a49007217210645868b5316ba01d622090a68017002c5298b5716ce01c60bb892480170eb447088b311be24747a488a711ba3dc43228593001625244a68a3b14aa293410c877d210643cc3d089d9083216ac52b87b50ae6293c0bd84450f9e1bb437586e903e6100c18580710c261f0c3e28683113a292a038c7db0eda1c8c38f88d080170eb447188fb11c23f4446f8f49114e237432a86450b2605dc80385ab0b522c344c0898316b21de43c18219034a27dc0e2857300ea01ec038800b11d602fc09287d90faa121c3b087651126227438286cb0d05002e30a81e903d6002c4528a4b9fde121a0b1ca51154e08041148b45022e2cfc322816314a62954211877d08320eb45258a4f11ba237c4708f71123a22cc8798a57087e1f3c82e8a4d062a40ca0b1c16316c62d1a887c3150f9e40ce87b87ab07fe40cc3f64b63834605dc32281e70cb640d42da88ef0852237446f83a9107e3d242d585a9068e12043bb81770c8a07fc05c85930832401c3ea8b5d16a6224c18a84ed0a0a0ffc805836916c614dc886c70f1e69058e0bb816316ae2d9c492c3b91aed058e0d181770c8a079c32d90350b6a23bc46e88df11c2044c41f8f491fa2080c0ff85ab0b52071404e802d00a611dc0bb86450b26401c3ea898116b2224c1b9850502c624925adc41916b540ae1e5902aa21702a41524dbd9b7a)) (q (ReplayFast.packedGroup 6 0x1f5c414524d88322972925c6a7048549260b78948a48f103c57348e581722392922c6b30485490e20f8abea48310b455b523f97c20382445c51111161f6a91ec495121e2f847fc804ea1a7155c869523b862a423c1ff823d1f6548e62fb9232a013190c8045237891a180c7e4808509c548d61e48a58892f125c8cc52338c7a19aa918c74321b948be20f840f15990e662db83991f4d48b620d922b883e2ad2914c6650fe9489e87191e10e85489617a89e28987159c2615223956a05dc52c5221878e0bd422f521f87824852261c64109061bb4261521d9a3e33d40918c8081c70b5c071521b8f56112486e44c38bf6130a90ccfc909cd485e05c82e4a1cf17c487344c38b4e231c7a486ff1216130a90ac6ef0b8113fe38c84fea4271bb4821438b871617a2195c60106553f2623e8fc89fd71e747f552118792068c3d0842d070a225c22f45c58b8a20a2445c4810eee4662440c6b50de90e161e488b31fa22204821888b04ea0e128b4c40722d21012907c7a90fd9483603f81c8a41701148e250e38d0a438a904c34b1d011e3e345869d0f1d479634291e4a3571a4c34e87af2355481e34586930de93a96349847d0d3211fc75252058d1a1a5437b5203876e2f2a900c0a52197016c08549df80fa277a541c04d2195233e2418a828b9b17344674f958d0e3e528ffc35f23fb0124127505780f2415a8fdc4df0df947e602482508e631a3434d8730a3ef096412d80690dc547d612e806907413c1e3a68f06a3e702d4154460d8e1e0a9a28cc239047a0b9228ac5150c1a146253cc3cb14f147c603c86ef0f0d418e26b9062a3df05a420150098be240228f6c6b523ca3f0a8f5ced31e121d4c782470d8d7e1c3439651e98d82093a8f3c70f0e594796347872c94f30edc53c51e38baa175c1d051e18d0e1a5c3c751df80b6023a8eec6870d2e1e328edc6c523b30b742344f7f9efe109a8ebc395066147561e583c114dd3eb60238faca38747248e151d3834643ba8e8c2e10e65473e1e58a84a39b1dbc8df51cb8d7a1afc2de51c98d121a5c39650b18efe42c2128c6c104a1038e05480e2a38f0a6c20251c58d8a093a8e1c6bd0f190e061dc87a1116622041dd83810eee0c2c1b551c182c20c4a80dc79d20353eee32f84a91f7503063be80c0a16317dc33588e111663f4485840ff895203fa86fc7a121bd46fe362878ea37b44bc3e6872c9ebf19843e78f5f080941968328fa6a31f1af48c750658c064192060c91d114e191c39380c0a37708e41b351b9a05e3f4c5b3501b8346406a8dbc00d001e042a6dcc6070af636e286cc6771dcd183e30790d8a36b19dc76751b38cee3c128d8c5ff07921ef282bc5ff20ad46be73882b51d612f6e3bf877d17b546b66818d4b0ea2354a8d5c47d0b3217a28d4c63b0ccd407606880d700493fee2f88ffa835b0c6c0d64e019c0216946ea41ad835a05b2641c1af00d925be11f823b074525ae6418c810bd11efe4b7896b00491ede3ce901c8b831edc2e087be9ff73fec3df51a78afa424a3d2c7ab0f4a0cb22d4c6410b51454611d9150a2c308ec8b051a58c7e36f2853c7a1214d35b63ce8d6ca05717fc81550f18bfe43c23c3c5ff0f0d20e62f78838a30b1c3c8c24c158ac23052889c6b71ef143de01e911294a309fc528433986723dd24c1c9f91305420e2f69082a11f112487b50438bfe410a253c5ff211d11e623c84a69b7f1f046df51a38da63f0a0e6c05d0399231627d88c481cf02a40735011807e3e22587c5ff161d311e05782a091af0f3c62347738066235a3b8c7710d2e1a443a187730fd9196632c90109a0b18046824a4d86ca29328d0c31d1f813fc63258ff0a33f199c2b788e311f61d927ddc5971f7523263d588c891fb13bc47e48b78ad6146445b91029e0711ec23e86930d16180c7814ebf9d7e0abc773519d8efe1df44d4519b8d261a2c37b51998c0219347c2518988fe1a6423e86930afe46228cbc47b08fe193c2c2852ea04b11ec23e86930d16181c2c38f038dee13826c0cd81204a09d41408e5c9d433c0c772826b1d41465623d869d0d1618142db8f8503221e3a8c9cf1d1dca1d3478f51898e82152a752c7410aa5371e39c89a49b03371c75282671d1d234e6c0918911a6396c13c8d86a3230904165911687ef0fdc31a518fa24a0b9a45bc8b711c5463623d847d011a462e30584e2a31336046ce8e6f04ce3a628c3c1b90749461616a873091b302a446c40ff81fe13ec2a650758ada41d2682c64d0b6d2a5621983b91529337e3368f77040d32be30786171fad32ae65782af058232aa657ccaf056a337a660ccc105820b2c6824cc1995e0b1c6604c31a2f630c2403c0470d7e201a8c1c00d001e0452876c6d90d7643b28c0d1810549210605488408e371c6c3504c3980be023a618cc31187144060229100a3031a1c42e517f81520a828bec6bb08d145ee36c825a98bf1da41894c57a2f6317c1608c56a2f70b241628caea2f300c468051778d7645d601f885ca2d30c542294cbd8a162aba625c6b122d130c66188c4b04f232f2618c27b186145ce36c8fc2a2e3222443b830ea2a700c404e8d01a2a6090a61cccaf18720a04680516f8db209828b6c6d922d7017c13050578346415a618c287186145a60188242a2cf1b7c12d488d903222328b2cac90e722b02691cd2322ca) (ReplayFast.packedGroup 6 0x27d482bc6ef0796415a904caa70fde107c59f4f538daa3d4c37e48598072216424344b989720d3c9044e77869a39da95ec33f1cf1471e043808b1e2f00947d991c69d073c5c74486ab1d053c5e35986ad1e2d151639c8545215d4aee45c8f711546171c3ef52b9807e023a95bc19d03c521162fb8844a10f421c350527f8aee18e2035c06b04b9472e2fa856f0eca23fc7c088ce838f06941dc81c690132024438514981aa037401250bd91461eac1bf83a691a311dc4684fad881a49fa548d1cb0b7a3e9c29586032179288e3f587448e3716642cd86290c561c6a4efc9df00fe01e451149df93be2a4215cc703229101a62eb839100d1098635c8fac84bf1c0c14b406984be098403485e884630ae41185117802a003c0474dd9a22e0b3c15e8dd886231da418852b581460ca407dc0fb103a21c2944c1b9114618cc1094b6980b62da2370c3cf062a29cc1d086e11f5149be45c811303ce4a220c4c08d0c1619442468c1f0b0649bc27181891f92034c84841818302185c245417f82c205fa959c35d1e5507e60b381f8a0ff079c83f866ca56326fc20989aa929717dc4a552afa3ee320a618cc3123ed4ab67cb824f0d76139a955cb9b08262de2954c5f72101337e0f38cdea54f47a41748f88a54b106455a523d8bee1bb43338bd597aa1ed28fec03f224f1aec1274ff38b3a165c0ce45459fe615127f2c36523f93bde0ed808e9d0302bc1544ddb801e043a5a0cddb168106de7f29127036e084a2dcc6050b712cee301923c830707f40c14383968e2cec5a48383161139e67408e7906863bda740c33506763a02935c5f70cdd47d60b7926aa3e71c3c3858404a1933d94821c01504b940f601781fd0189407e1b091c49e6f02740644e3f9cd639ec1378e589bc707f45574ddb85820b2c1648dfc96832d0416382cf1bb52d0673882c51bc525fe38b82a292fb22e4089903c917f059c0ca48a38f561fb22a1c5450a86171c79b484789de156c0798649017e079c10188bf108e212c4538825203d21fe25f84868cb70b6412844b99ca20d3471f44a78e1e07621c1c97d16722a9c3d0923911be3d2425c8a490772401c5a283830c06228c5a04383954e48e446f8f49167212e45249007168a23847e881ab0772129c45990430cb62cf44198b4b087e237443f87a11e8e402c1858275070512e6553923911c222cc1ea84b9168a18140c8897f0eee0dbc7bbcf6f0b7525fe2fb905c92fb108c553465ba1923ddc91c44b9a3e62cec3d081ab0efa079c32d85f10b2625f44bf821f044627d45a383ad21062d5c46e88e102e605ec08988cd1166080c3da80f301da03bc25c51f38efa17c42cf83d3036210642118b3d167210ec18a83a10f4e088c5a38b5702de441e883836a898b05bc0e084c4a19f0e7434887a723e943160dd83a0a17f22e40899292a043212c81088bd0b7e151284cc63d0cd9169e2f685a6900b1e9c867470d8a361c322d4c5ef0b511c6638c91f28d530e541f886a9100a0aa27a3c3b91e8d132e2fe84caa01b17ec806508d8bde42323bcc3b90ef141de2f8909882630be43788131099203ac25185c7217e154a39ec6610e792eee0798bba917f03cc45f85429fa703cc2b18fd30cda10a446e87ed022622e439b90c48413158c1044fd38ac619b410488dc837b06f483b47958d8a1e526e6c2e923d20b926decfd3038932be6e681251c491e8e257854c8c2301e495244378bf2068c21b87a31b7a32bc3088bcca37317e48dc52a5876a0722838c01b004211f4085854c841322e408980f30412081c2e49070a54706840f140ff8afa03fa071c04501c52d763058b5d03c54a862eb83a6a53f13dc05b529d906a2e4a884c59922114a6e1e39214a20f441c1b352998dba1d0a94bc6ed0eb9163629b853309e61632948c59b0f2546ee11f91ba9247021c7a6463989e6153a30bc82f1141169e31c85a68c27197c49145418ac603cc45c81130c2e184c2a050c781e6431a924c0970dfa234a1cfc16f073d2d3e2fb86ed119e15bc4709249169d4316948856321894a4e0799292a52b0f2c82450958e6e4252949d0c5252317242a25001a0021ed2947c77d0f694a36279857521b51cf6279873d1fc14a2e2b1863b0cd2237408988b925113f8635081f11fc14a26277903d81e61502810c84b022622f446e903c9fff1e048108fff0b814a1e190816ca33f1bb48cf4f458c7e3d1489c50e5a1ca16aa0cfc19f07594a164ec86f6a5072f5490f52818dce1d7293fc415167d49f63779044a0b31e7482c503f83460f0c81f527b8c7e429a93bc1a324ed49e60fe8514a4ef0f2c0f552759f4e16f43018f98a4e70f2c1e08a6aa4e301240ce523595c22a062418ade919f15bc33743bd919e2a020d6c3bd2469061e0c381ac885b06ac2168208a4df182c0c7923ca4db447c3b1526b8eee0caa934c0eb1e81499e37782f70ec5499611f823d07fd498e3668fb2a4c31ae437b50398d7e1af47c25027a04e40e292fc043032d22fe45f884f040549761e58ff0a477112491d525b88322fea92cc6650ff1495e2198fd68d1f1a3c3975253a4a6244a92ac8b30f69494e7c09238a4a31a6c397524f8b061234298473580ce1cd2854c78921513f5e31e8fd6a37318f48dc518180b60092261c77d098543462fd90d0835b07d40d64829808a02a416b91808faf)))) (q (q (q (ReplayFast.packedGroup 6 0x237431f85f703ce03dc4a583b71172044c32b84751362254c49884a50992068c7eb88cd11e601dc03984390b2a03d497440f791b623847e888dd022618fc2fb84750b961e843d892a9040a10e44a989311e6240bc07b80f5112200ac0b888028a27268c4b390bf24621e644d085f717aa236a217c3b9136d06263f8812d844a1a74345812d08f61e34682816f25da1ddc03d8201133a1a640108693003604343f7873f031224e407985651b8d06264b3807b03ce268c4ce8555031216042178941128a17ec376853f0f3a4952217c3c9139625842fd842e879303cc2a285430b9243ba0c4c55512ce01ec0f389a3133a06240d183c921de4b54427855f139e24bc85243c98cae250c4a2864b0b8906260f389330312256a096c9a3133a01ec4b3812d07921df400d82010042409408686990d261fbc111873f0a26251430a89608a271df428986591265144e07987391c710f26812847b2332079c50285650fde088c4ea895d0a86474a096c9a300f6259c4ce822308f646640968959232e272430a8225128104b623d9199025a0f2458786ed0aba1df44e6895d0346144c7ee8a048a271a643458eb28793481c37683c8825b11ec8cc8b0f0ce204b42ab801308f6466401181970906144c72980bf044a05dc49946718efa04b64ae82250259157e39c89ce885f157c51d43c98aba3c821cfcdd5058237421c2c98b1066269203dc07b25ea268c97b8991137e0e144e0897312aa0e7c32c89bc873f4bd403d899d13464bdc4c889bf070a27044aa85ff08f646643bb839f25ea01ec97b89550796268a1cfc7391ad90e163f788ba80f726ec4bd8021003601ec49f901680f7268c4bd92f700f6068410e8957070a1f3c3389108870b0e1420f8946870b11ec1e4838512f226e468291990f420e7a1c2c0130046008400d8385083e1efa1c2c79d085e36fc1c2892892af087423d8957135e25d43d083b91fe22714682839f233101ee4bd8021003601ec225909f127f086c087407b92f64bdc33189a32356181c3008e330436087449f8957135e27144e1897500f606947f452f792f6085c4ddc991134122ee97b89ba8a7f22ec494853e932325ec92c92f513221994010801b087a0864087909f0bce48c297fcf8506ca16da96bc35906b616f2918c6990d2648c43f84b5788f6004c01181950f1e16ea4bbc9b516b625da4e3c17716ad25e64e389d512f24b5c4b052fd9c6626528cbc77d1391408618a83cf220d3ace8cb8eb320414bee2b28542a5f30a1413f8d729c67107c4b34dc79b8e38ca97bc41f12e542fe97a8990a04311ec23f85850c9e14c22e1c63f03ce158c0799021217e170a97ac41912cd4b9e1e592e6a5e7182c23d847d23361382978c77d13a13ace06d872e825b25dc50289c900f604b2734ceb3058239a2731cead0582398a790c6771e414a263289194a323341452691989cf311349444dd9a322376273bce791cee0d1c73c52ef8c0a16da884c66303e64422858c5f721614bb63269194a15f181485752eb8d26006c12e46258c5618942f452e990062242973c63f2092172c47752e585a245d2947c5ef0dda4a3a6edc00d1bb5298603c807d14c14b8e2098ab4a5c310645ce52df88322e7a96eca5d0832289a126c83104994b6e11986d11019428e0d0909e8a7f12942ae87390a7e428a96cc2651da1443e318852ea1770f841bf83a4a15f06442dd4927887e443a096c55b025917163e0879d0ab213bc85787392176171449352d7879235da32cc1770cb14b560f3818983123dca969c7770c293f7603d8fdca56719943f0411184220442200c40108113ca63b792b28d4b0294794402d805a1a92968ce9d04f63a5a2e1c20311ba170c33452cf8b0614d2826c07f2099418e1c791668f7717e4308c1a50c211c9e0be86450f750a66291906281f3080407c40fb814614ec07d8298810306fc04041818b4a1aac0b0872703014b363028f84a5973d045ddcbbb163d3ef601b8fbca0670aac7b747fd8ca240ca30bc7fd006e169430b52c9802a037a62fc16118bd0a7e052829ea58f0aac39950a18efe2792072c2ab01c9185e30b8184812312dc0484d7782ee35da7a3c1910655212e0d28f468a87213c497884b117a03cc39c85428b5342842d45033809a40ca962c1b30bd14b0e1e987ab074949be67a8cf306ea3322927d0d31a0548de3a687571a9d434e3ec8d08a1631df45ab50a1918222e48694b3b8c9605d4858481f87f64282096c0bf24de207c096483d83262cea0c4d26f1079036606c86310c42160c60f924f0312059c45f80d3246e40627a9cf530ded036631886210b06124406c8530a583151c3a252bf8d8a0ffc1ad8538a50b1aec9424fe58d8a3f9243fc23f04760e72352c6a510fd38be0f987cf089610126b4ce311ad212fc7174eb99d7212fc6c8520f84b6459c90752998d6a1cb2904ca5305ca2cfa827d04f0cd53da67b4870f01660a9a457c6ef115d1ede2b287b69a03166c19749ada33a26b2607c6fd1de12f767c180cc97b706bc4834b4784e63a6a063c50f018d0b3616686ad1a011a3e342868e9613477484449d397b6303c3c28bdc935b274c3c289ac8e2317a438892988fc32d1c3f08b0914912d2e2b886ed1dc92c261118b4a8fc32d1c3f08b09043a2d2e59f841f154d1f865a4920916961e743f08b3f044a) (ReplayFast.packedGroup 6 0x22563ad8ce88b1722542c58c90912b22ec01e86f48b17233c45d87bf19c6162c67484df03b6025a2c5c8950482162c66e82e7234623ca2c5c555112a0aac45d85972256339c01c86b30696090c42b8fb91032233c314861b0b1624bc62d853103fa14244f58571090d24be314861b00760b84052852f01c1162e2aa8ce7055618a42ec861b18f615344978c5b05c233b42978507090e12dc2c5492f823a24a604e903c919f233c12088951176055417248cf829222ee45d88cf19ba1efc671846d119e337418388cf02b63372479c75319dd233e13c8c3491231b4c44848bb986a17642e7828104ce33ac66386fd0db2498427148b78b4a143c5b04895916e0c0444a48b7912a1efc2368ce2912b337444a827b19d5225644a8263198d225616087bf19c618b43158279186a45b41c7838919ca1014670845906760f9459f83cf16991efe3df827719b922462cd85990d6a43ea427c15b060d201638487428f7f099466387bf19de453440247bf84ca331c3df8ceb0db2457c402c27d18691efe239830702b61d3c67447b1841a097239fc03b0b32167405291808b17162c50f8ce88deb165c2ce81d3032d1a6664c81c118811a4e64981c1186d1a2e34582cf057a37a2345cdfd05763ac217fc2ab05fd19e62878d368b8b1a1434387408b1f142c69d401b80360084085457b91663f4482544b99c0a381c2838e0288ff4af473b447d8cee163a233c4b9068a0d0c1a38e4088b7119c0a18306885f19e414b43f7896e43a2103c3f907ed04160b48196815b38046fb407b83e643d2039c07300f6081c4cd857708f611fc327853108fa152c7aa81050cbe166400d8137015a1f8c31a420793461c8c34586990a021cb403d80730026008434989670f6215fc2bd893901c2266437a80bf0dda384a082c07b0b8a006c01085c9021638cc10e899480f7268439f8073085e03ac082897b109e01cc39f842f020a25ec07589a100f6265423f847d12ce079c4d188db2552051446e88e111c6172c2a592f3022622cc47d87371332081c2b786ed1fce116c3b1442f8e7e01ec4ca89a108fe01cc23e854d0aaa154c39b91a7133210bc47188fb0f7d01ee39f89a100e611fc402897b00f615f48d3918d01d6213e4a785f9034642044b3407b8e7e1a4c34c807308fe11f403d87410b9205142a5407b934226642b7880512f61cfc039847f08fa213c2bc854d12ce03ac39e807b034606ac214894f13164bac338484f93321cfc039847f08fa213c2a581450aa5213e39b89a1133646a447188fb0ade1c8c427480584321cfe97e873f134220144cc842f11c23f4445989a3042a2664825894e8e7f1a4c34589a1127220144cc842f11c623ec4708fd1115a22cc2b9807308fe11f4010801b021611d42a9858f0e6e22444d186f50dda1d8c44a873f2512253a44ac9a30dda1a74345899f0f1a1df4846811f1c6d22464d08939085e11f4039847f0036008408585530e6e238c47d8573109f4a5c4d1480592720be44d189a1127215cc039847b24d623a4471882711f6259c40280eb025e02e405f899b0aea4a3484a8532900b01cc23f847d0aa63d0439b907513351efe93389a28f63268c039847d08fe152c349868b225e266c3d890250dea28944cc47b19336259c0098021127203842b680bf1c1d1cfe2aa85ff00e61c8c4cd85750ca23dac4cc40698bce01a2166c0310599060e01781828e7b18fc83f40bb855e02ea39dc5ed138d071e2ff81c68ce306c4961465982aa3bda159c2b30571195e16c910c86830d0462f46418e123e8231dc135240118563578fbc88eb11fc23a45c99d4a01ca2e2d18900e5170e01f901e8b2b0b748be44ff85c6440205ac0b509fd157e39d873c870306941c0425790fe095a2a2c565218d150e2f890e48a7f18ec45b45138bfe430a25ac1f71ebd1106320844088eb41c4039442f8bea233a0d6c1ad24e50e163e8880484031c0c050889d114a3e4c40d8297083203320ffc04906be3e220c4c7eb258105ee73d82751cb105c60b8817b112a0a141418d8682f705c46c18e97050e3a720b8c17102f609b41378daa82f705c46cb82751da105c6135827304e23672096c171025a38fc13582731cdd05c60b892d104ee09fc74c41719cb2395c1428e5a825b098c13492d881eb12dc25a40bb8e0e0fa4149407b8c7e337a03bc645017605ec0ff40739c6626544b3807700e603d403d896703ce24b44d24073a17e01cc07b812d136e268c07a838500f503de1ea86990d3a1a4c345843b22a229ca07ac073043e268c4b380f511b62374089863f217e1f3c039807b03ce267407b842312763f4c87787ab0356269a07bc8db11c222cc46f891d11ba044c31f85f70f9e079c7f680f70b864a2c7e990ef0a821e640d589b320024a243be89b481ef429c49e40f5825a268203bc423130d01ce096807b12ce42fc4d180130d3a008c039819701ea408403b92f10c7e1df485389b480ef1a740098023032e03d481089f90d161e3403b895f0c7e429c4a984711fc501de03b89c7085e403a07ac9f9233a03d407b8423135103de4e3903f135503d64af895d033e254203bc97713a101ce096807300f608041144073a33611ec23e80730c063c0c0ab84e680e742fc0c4843f0fba04b44d1807b12ce115497a899d0dde48c428987ab1342158446d88e1115a)) (q (ReplayFast.packedGroup 6 0x351a0cdd177055602e402882e90336075c28782ab0d5e00cc1008461890e103625b86fc83af02e430d84810c5214dc028862d0c56165c2ed85dd194234941ac840722b634541d18cd707d20dd45f58be9090614245f384df1a89066e30d80b9090218a429b85970b4a066c0fe8afd0a1235140ac84df08f9066e2d280330a1e08043b94181807e3bda028c58b19520604028819b06ca075a188c5011505066e2c58ca903020c441ad8cf100a2162c0cd8ca8865f3dfc4004311862206042cd8597220d0c4602881810b1632a41b081d799e2066e27f87be80a306040288cdd0b1632a4316862b0b2e316c0cd8311081a075c1a98361192233842038cf103fa1184673832f1f1511862cb85a515ce0f942328ce4881b0c440288cdd19c611b4135915b198d0c4661a858b195206040288cdd03360c44123840d19d63e741368cc6881b01441438cdc8623014466e858b19520a1c136828319d6331c67186bb0db20f3c5b2885c8337014466e8c5b058a06042c58ca903360034122803f167e30d4143826d08ba11646758cc719c633941c7916e8337165c2ce819b032e0c421a8c13d23bd0c460cd805119ba316c2c58ca9047218b431485990b3a32440fe831119c6117451781c1186a09ac663805f004a023c09e80b68623316c64881fd0c5a06040288cdd0b1632a4315859706a60d842038cf10466339c7c58311065f44ac26c889519d50c462cb858b195232443168c5b03fa06041a98ce10c56101c1b08cf10466339c54185011f161da40b08237005e014466e82c5066630d409280cf102a204c43b831306220f941b88ce506a2014466e8c5b186a049463d8053013a1fec49b858302b908ce2d28ae7081e2bc20cdc05119ba316c16281810666162c654862d0c5606fc0cd8c91005e07f4119835306c20f44670840719e205840bf8769105620bc7da8817062619ec1f28c7b06a23392119cc5b00a2337416281810b1632a4671845d167e091c142826b19d63e74663419b83a6162c654818100a233741af8ce3050630d20c0c58b1952165c2ce92710b3a166c315862d0302101c1968405070e10ec0cd8c5b00a23374671845d19220d140fe8ace8337014466e858b19522604676819b23fa233a0cdc58b195201140288cdd19c611742cb859d186a08cc0cd8c9103820d1453542338b2e16742ee85cf256d0606230859d0b1632a42cb927118b6166c2ce832f19c2060467283e5192207f419e8acc8303166c2ce832f00a233742c58ca9030211841198ce3071e331c206803f04da30d2206c0510b164a9c654423398b63384028858b19520ea419a840d0465233e3ab8cea8303060462d846188c230d42c58ca9008a014466e9127050e33aa45dc5970bb2173c27384e90a462a0a230c58b195226048fe846108db338c0288cdd050a33aa230cced0b1632a42e18930830301442c58ca901720604119cc35007e4a9a0c0c0b90b3616741978ce100a2162c6548181198e08cc2068461009237340ff446180a2337416280b9192207f45548dcd050e00348b78cea881b01bc2c58ca90bba173c671833f1922078c0fe81c114510cfe2cb859d24e10606028826d19b901462c58ca90c5a18ac2cd859d00a206041a9832f065a0c261c38404830301442c58ca903020b7c676830906c224c2184c58b1952060467082330c5618b4203805105be33b416e8c5b0c52186c7cb8ce70a6e143c5e9830907ca2f642308ce48613186c3148f970a6e103456942338b1632a419e833f19223f9467840518b1632a40c082df19da24c46718051186a162c654818105ba316c01482ab0bba173c7f28c9103c60d140fe81c114520d6c138828919c2331c675817f110e20bc63d8817023224a20c0c051186a162c654818104960d841198ce28303014467881810b1632a40248c3503fe217467186bb051233aa0c0c58b195218b43158597192222ec6718f6f19ce16940c08ceb22fa3f6c62d8353080e07f4573841715610606648858b195222ec6718f6f19ce16940288c350056165c2ec85cf0dce12fc2738b5f119e06fc236830918b6011427f8f8919da0ccc1a9818119c10c262cb8b5f0c52186c05c88f3182614c40ad830891e7030c57b48cf8bb2173c02886e709ce30d467384bf0c52165c30d89df029e056c62d8ce90a62142460948bb80a230d42c58ca9046709c41448cc721da33aa028c58b195208e431485970c36233c67180510e7e316c1198c91117645d48bb8f6f0d821b146758ce70a6e33b467887b30b4a143c60e48bb80a2233c2c58ca9007e08cc22d8ce5192208e439f8c5b19c618b431585db0bba10140fe88bb238a0d6c67083a106e60f9456d48bb8b1622ec654423380a2016c09f90f680a3233c671858b195223cc2c58ca900a23f9445d405198f6233c671858b195200fc11c862d0c5216642cb859d0bb61774648892f05560b7416f8c5b016e33b404e802f03fa0094028805f198e08cc49991c506b60e8c670837502c225b44018273102a33ac066912b0a1e339a499cced12631f64678492f919e338c2c58ca911e745d48bb868519d609cc8af8cc6919f162c654803f203e33c446791750d821efa467c58b195200fc80f88bb99e20b7c3dfc7d919d9075e01f85970b3a0d7c0eb819a8b1722ec3df8ce30b16055423683068b17162c675827b19b9) (ReplayFast.packedGroup 6 0x40f465f88151eda492a156cd250a16347a0cdc6e7155e165c55885d90b9e0d4c1ad8a8309c20df45598aad0f66120c69e40f9800e08fc04982b101420a3c199889101f235047d88d2d03360d4c1428d1e833700bc17780b91972492c42b8819207a0bec235920881f3001c04980b906663ec407c875b030308fc44887091a5e3cd465d827704c61b2466a40f9847e2244384828f05de166c2cc82e5048e0d4c35086df0eb63484016c26b19a9001e049800705620a3c17780b9192a07f40168d1101f2066c17282390301066e4b1818191221d6c68940f99a2202e4314861b1a2a0ba429a8cbc805b001c1998c9501263ec468681fd005e0ac405080b901f240f440a88131f2600b468a82b3031231fa016c89f051e066c0c085830a02148468782ad1a2600b40ab8c3a855b1b4c4404181851e0bbc0c08d13112208e4172873083033db41998181249632c20c0c7090b36166411c86c103021a820cdc70905de166c2cc89e1126a0b9412388910d42344c0c0c6df04de332a07cc117023631fc108900481270ab40498007056202842c885970336309468b8c951996451401781fd01f221c41f683ef103209b481e80cd0cf630ec08b850118fe016c54181811a1e0dac282850d0a1e1ddc45489210fb5066e15682b10142165c1a9835b06220c2c6938d29005e07f48a2887110320334280819b15063472188c093062209ac66c431181260ab41ad8353056202841478597228a21c440c875104d6323c66d8cd5005e07f40408311019910b61588fa286fb34a42d28d1c855b0ac414782ef01720b941568fa319190ab617780b9051e024c003837d05ca0ac42cb82ad07520d5c185826304f609e466d8cd5186607f48958ab10b4a33421becccb04c632c2156c27704c63332049c00705620284049845508ba1164185802f03fa0ab468b8d0d1a1645144388819207a19ec0928c7f1876076c33f42ad83fa00bc22c845d04a60ac414782ef01720ccc3b98d330f7e349c1ca83e306a60d5c1728cc31aae2aac358837d055a220c644884d042210b454c477383fa00bc22e82b101420a3c17780b90b2e45144388819019a14043b9835306b62a0c694819b1a391dce1728aa68617001c15880a1066632546518c97228a0d4c1ab886d191a32947b68c4a83af1ac41214093800e075c36c80930ee6328a049c3331f620c2c1f187bf01261d4468947bf8b3616743df430b866621aa0ebc0070666075c18583e310d51efe68b91d71a650c2e15880a10126345c8a28871103240f4092915f1875024e0fe83331f6200bc15880a1051e166c2cb859d06620e241ca8d1b1a664514438881904ee40f40668751196a04942808d2f06b631045418d35012634aa0ebc0070b36167464a830b0662075c1ca83e719310c2e0038c95062a096a0ebcca3000e325414783330b36165c2ce83310712325c13b8751191a327c1ad8ca503ae02048958c9a800f166c2cb830b000e441a37cc285193d001e1f480b9051e03e415882ef0b3616642cb8007191e08ec37c86df0f7e20441ea800b0ff60b92408c59b0b322cfc90487fb848e43ec17447bf8df20fa407c8007191e11648318c988df30fa407c80070df2323a3b9c751193d1be665187510e9a327c8b98ca081f30ccc07c4463911a109a07cc2b101420a44435887105ea453a003c3e905620284199829110e22064003886b05ea40f2003c33305620fa4050829110da21dc42f800706f60dc4438881d0c5618b4147830b080e32641368c2d08c6076c33f80f918e919fe10886f8800f0c3418780070cfe095237cc13d044d1b2636f827920c6457c61e46998b36166487e458b842208aa236c82d02fd0c461888cd088cb19dc3fa429584de32ea07cc44f0236015c07c41d788ba0a0c4358c2c8103024c24080b90d76014431485970c360bbc15880810a6e075c626850f052a21745b080490b4a30b214ac0b905d1075e05c805105620bbc17480b90c36120431485370b2e21740248283192e22dc69240818472224402882b101261abc019847701420ccc35d82350b2e16740eb8295187a325c693812500920d6438391451a1621b41f4876910ee204447683130d92001c37c84b70102065a14ac0930d760a0c1358f9d1865075e3bb85a50b9e17740b781e305620284199859706d607f47d88a3503ae30f46938125228a3e6c81e41d78b2e0a0c34c826b076a30cc1ca8ae08127024c0cdc5a50b2e07f456140938472066c448917705be0aac357847700a2028411a80930a12075c6838c9319f61c1c1ac84df19e622041f487690d9223c414b41d783ae45dc155829506b247ec64e429580a202848ad914510da21cc3838235052a1da4685826b19950a5647692db0d92334c26f888083af08e444891fb1a8d024e11c819b112245dc16f82ab007e1abc019848100a2028405c83330c52186c049835903ae14c426f88810db20a5440a881310ee3e4c8a28d271a2e33641f48f74852b11940644093806602846518c930e0e0a544368871113e206424380c9096e045c08d809300b631d20ebc239033622448bb82ab0d5e00cc02880a10c5a18ac1ac840703ae0fa468b8707052a21b4438889f1032121c06484b708cb045c0e9809683af0aac3578033014218a42ec86fd096e137c243854b113a22946028f9310360a5c06487070aca))) (q (q (ReplayFast.packedGroup 6 0x334a064c333194e323c01786b30486215c7dc8460812703240498333058a08cc36c81fd056245741b8837d19760a146598389071e32c41978cb486fb0dc413b827b1a420e241c78d131a5e0cbe1f28459065d0ac6158827b04f23122158cc2f050e32ea119c0c90126001c028915f04b607f41588233071e1aa41b342b188b20ac4617828315760f3c65942b184ee09e461e83cf157508ce65a8279188103260038051019206240498081047a02e4314861b03fa08cc1be836120860ac46268c3d050a3124148853718860fb62878abe86fb062411e904305620dee626830b8fb23142158c5990b3a00fc89f42958fb23542119c189047a166c2cc8283050e0a5411986a10d76060214ac1fd058a00bc05c835b06c2342c690823702c2221c1488c81052a3472119c1fd058a00bc05c82331a5235441a98887052234646458d3d046e058414ac09d00a619ec23b891e846702e40c0829104661f64692423383fa0b142cb82950b4a2ac414e847104650a563ec8d3a852318a42cb861b15063e2c26b8534830306046a74189847a166c2cc870f0d821a82064c0930102001c02885970db2032414182871a42353c1b08d51058a07f40c082d91ede2ac42d28d3883031d346a540c98db2024c040800700a203246278c49050a30f416281fd06c2314407c82d90e92313207cc5971ede2ac42d28c4281931b643428081000e0144177803f10ba0b648d686d9010248da049c081000e01441998ca30126032434286d9193e0a1c616803f10ba0b643a48ca081930ccc0038051012608f42cd859922be30b41418287192e327c1b086bb194a1a8438782b0812708f42cd85990b2e03e464682c304f609e464f8c2d110e1b648958c751936027408d86b30486215c40c80c903121c3c818408181260204646826304f2323c8a68c2c8103001c028823d0126020484e82ef01720bb444881810337098c14a418186fe0a42040c093058a07f4040818118ee31e413c86df22be30aa0c0c09301f2001c02882ef01720ccc04e811b0cf620547b6819b05da060465382cd19ad066e11e889103361a6436f8291994e09ec66a419b86660db41b78291194e0e248b340818126001c0288715047a098c14a8891010232fc3ec8cc483031b7c864409386f6024c0038051047a1c541be82c503020fb464f830b213a0b640cd430b847a1c541be8c9f18ea0c2c08d82d913ea1d6c8918c9d0af2288a1f6c2c506c208f438a837d03fa0fb455382d904de1f646a543ed84de35420c0c09306f6418c003805106c20d4c66d8c8f03020fb484e418183fa0b140c083e3005e336c6658c79068219ec1f7c81910f506060c0907b19b60fb616c87d919ad0dee0498353000e014411e871506fa0ccc316862b0bb61774201913b03020e9c162837b199e323c6658c7908b200bc0fe83e508c619ea1bdc2c50c5618b420183ef07da0c2c64a82d907ca0dec5aa43ef84de34ba1f6c1fd07da31fc1f2837b15b50fb622c81fd005e0b1433d88170b5e109c1f2826f1a25060638a823d0b36166436f86a1048e41ea049c00700a208f438a837d0126348464b859b0b320b140fe8aa7048e0604350437d8b36166436986bb0d41024e04983a9000e014438a823d0b3616641be86df0d42091c36291671fc641ea1bec093000e014438a823d0b3616641be86a10d7600b21bec6d300590c2e64f819b8eae3282049c3a9000e014438a823d05de02e4049836f05da020434c86df02590626650850f1935024e1d4800700a21c5411e82ef06ce0dbc83d8315072e04b4040c59b0b3243fa003c081000e08fc049818903360d6c18588910df10c2e65282b18fb232820cdc08104ee32320c4c189033508c6384908883370bbc05c828f05ca10b20c4c0b90102001c11f8093051e0bbc2cd85990312091c174870911221a8436f802d850a00b20c4c00706b6020419982b10b2e3ec40fe845d15622cfc2358d350b4a3dbc6954081800e08fc049828f05de02e42cd859901020b9412382e906a61c2444886a11a42060636f812584de3332040c2b1000e04940c0808101260ccc2cb819b19663ec40fe835b1a362ac40c4837d19022a0c7c5811b0b0627820cdc2b101420ccc2cd859d06a60be481e8fb1102632d47c9838703120cc463b83e3118506066468353192d0496040800701260ac405083330062066c0c08c9706ae0be465286b10486214442b8f93103204940624181806208fc15880a1066606041ab830b11220be481e88151eda08c412186b11aa90c2e1ab82b100620904199829110ae206415880a1051e0bbc05c903d08e20bec9044291a496090c3588d5083030ac401880a106663ec40fe8d1b0312320408d867b059a20546928f6d249606020cdc241051e0bbc90b4125800e0ac4050859b0b3a0a441f1833103fa3eb41e78c9681f300c40178c8c8103001c11f80930102327407c88910eb6327a07ccc9d0eb23282040c1fd056202e430d828f05de03e417486290a6a2abc00383330b2e066c092835306b62a0c1568d411a92020469b42ad8a12163a092c0a10b2e0494284850b197e34ec6a5912b04f23132092c5971a82351465c82cd0a1e049469b912b1889066e19982b10172186c14782ef01f20ba43148535155e001c0cd8285055a0d5c1858d4506231f646a4430b805e0ac405081290a16) (ReplayFast.packedGroup 6 0x1934300865d0b2e0c540dc844724ca0ac4200c7d121510ac620087ad0561259e0fb84f71fc106060d8818092c7108c5b5496186b20caa069c0d302b910060f884010d41163e7d980250536163a4afc423162125760f8908692b712542dd49598b2e40e46e049059eae24124abc4930b752556481872e9287250c1b44817862a3df41ce91e3102e0a743719150831b0634122836692a722ac52d4951884629ba4a7c62d04252536039802492970124176494799ea47dc74b494583fa04ca4a1d02906cd01ae2f486e300d525060e280eb214520e6395913c894b12942ab8838927f113449f45778c9e15dc830493f8372250480b49398da60df2499c7ab089a461a498cfbf0896179c84f48ef85ce482c174486990d22d0246bc59f11ad1a4634888ee925f05f45ac48ef8d2e1d0a46bc17d10d51cc622487308feb1c8c3af47d78c961f5a3ddc6ef2056172c8d8458d883e0f265d3800b80162b0a1d0c43b062a408405ec7a70741002e499858d00162ecc3dd80bd079216343b6c6651fda1fc2370d03b05cd16361e4822317790f4e1e98a2087930f2410e8a630b1a28141e487ef17822c6c5df86958f3a415a2c6c225079110de34a869b0e850f265618a63086e0f245de800b176619242da88e11fa20864502856b0b1a24bc2e590f887930f2421b8933087b06e480b843d0dc110de53187f50eda2ef421b8bc08feb24cc58d83c908760c541e78bbd03462efc86783cb204205bc477462f8c5e18c4201476d8792002c5de876d17661eee324893117111db62118b7708ab10fc1e7873087932b0c05ec4191731002e5df80bd044a2814111800b079228d48f88ae0879302f410e8b1b017a002c3f781e7178224b45c4400b958602f43b68933043a2c6c22a8223043a089450287ef079e10ec5398f7d1782079c531842500160a6c33b87bb175e0f245dc84f31e7a44cc08543c98aca0f223ddc1a320b11db65cc876d044602f23b6c76d0fde02f23b6c0bd043a2f045318b1b034641ac5df40bd8a022ef405e8ac28d9718fc3b646c38c3e18bc298458d8f762fda05ec419017903de3ce9294817b2b0c5cc80bd083e2e9a05ecbb30fea085458d893907a610ec43f81b112660c5436588d714e6404c40b83ff07423dec37187a7043e408407b816f03a628143328bbf0bee3d1405c80bd168a0a7435082470e560da435b86c309ce163249ccb8924f62efa498d0a7177d1fd65618b99127224c4332893f0372405c22389330fea250618a87cf217924fe332822a927740ac2e5929492732e644988933126e0f3c21d8731178124de3ee89358cca1fc2499c42316ed034e069904092632e245618a630b6a238445985f924fa2efa494c52305d910de21b8929165124be53c9048886f10dc58d4929929a40d2492c2691b05248e17682e52072479a05ac0b5040d246e8bf8b4091171ce43e086470e4613bc95d88b11236222a490c64f0c2523ce91788f2923f04b40b8803f23d123ce5e78419159d23c628584b8875717e482741ad835a0eaa476c8ed05824472476ce75058a3792467ce63056a398c1578e6c916f22dc46782af058e399a467ce71057a397a45bc2c1059646ba454c31b1f210a9e05482a6912b249442e488d859238ea1dec3bd14fd221e4438ea905823982443c2b5055e39aa07dc70701f5220e52782c5055e37ca345c68b055e0b1c1628df08d3f1a7c3d38025064a1dd243dc017001a0672435d22316ed19a62fb86688b5b1c242d6485f8b6a41445434851850639f2426c01d0022037a40ec1d3007a065240bc5dd0bb60e82220c4ef0881047e177812b023e32ba18bc685062d204635a87fb887e1bdc7bc87a921b919c622186708f7f0ed45c647738ae6441479946c98d920e72398ca7324360c54364c6df0d911be62b98764820f041c7a146c984b609743d590c48d531a241274699835e248a33dc67b04fa0a0c737467b9da209e473d46798ad236122f9c5a50fb516660b792a28b1f1f3c20443819fa20e04286c16f038d04160cc810506d113161528f2d054607dc31a4463878e0f141d88a7a88c31e642e3907280f7112c03d445986b64712216c6ab0066121a1f6c2df1edd0e667d98901250d0df635d86f686f71e2c7d3432f8bd60e644c189f90bda17cc54b42c38fde2f0a156c56f098a2d3a13dc27b08320ab2158c6e3074d0ab63e78b6d084609ee971827a852317dc3bf925321bd09ee3e78ab883db07b492b426f878605e43c08e5084c71ae435b8f8484671674680419b868e0d144734189855a19e46a2418187a2078a07cc59b0b3a0fc41c38330819311c43f940938b36165c3c64081994235542d28d3a800f020400380510b2e17642ed8093019209b416281810336062416c86e522ee30b40fe8b0901f231420cdc0c90336098c1368c2f0102330c8fd87531971060616280c904da098c17780b90c52165c30d8181191a066c6178cbf225614dc65b850f05da378a0c0c0c904de09ac05c86290c36060464b8d251a4207f4148853707da34720c0c0c904de09b4040836103020dec05c861b0c520a4429b8597046632846aa8d3b03fa169457e82ad23f63512119c2330e9a328a119c1fd0fb20fb469e40c98126032466b80810e9a3362064c0c9000e195c02840c98126165c65382c304f609e466a8c3322563344064850923f6)) (q (ReplayFast.packedGroup 6 0x2bf40e184ed13f914f60e18a0889db1db43328a110451070e10f81c289970bf40f5ca110cca10941c141c395fa24dc31f81eb214e07ac5a281c3001649dc52d41eb8386002c5a284cb0356299c1da81ea89970eb447188fb11c23f4445688dd0226079c2f685930c7e195453d817703461cec842902f0faa071426587d901d6224c141828917e61d7c276853d234e2fd25a2c665143711543f841c38386284450d8731a4f62c4a0e1c00b079e087c508873103852cf601f803d06dd2ca65088b1291931e747b890a50f82232258dc42316d92bf620c8afd161f087c4ff4afd8832002c1d688df1e9229748038b9c955728445884a8786fa3d72523c6f117e5286e5088b1e83872cdc0e18a46911f223c21c47738c7e19ac47088b311be24743b94a1181324962418c23f10611b8637082ec8ccf199c2b786f124d9104620892a4934b2df41488b8e933f1bf4305928487571d247744099842a108c04c4175a436405c238837f126502660ba8a11013218fc2da88e11fa224ec5bd417582ea02644fd41ad884627ea0baca870432026450d827b0c7e107c4cf81ad07b626940ba85b508221c145a883ab11c206845f28bf100de07cc2258949036e427c373814302e1267e10c8099143609ec0dc844d0f5642d44cf8a870432107c4d28411167630024d2c21913492a3e0ab84e0950f026410c89a6949315842b78a8e943708649144a118132283e2118a5893b7107c20c8a7c936f107c20c8c00930f107c92d495b883e10645f249418b76120493c493f87be0daa04cc09924b102f618c80bc927b3dbc96b48c9a472238445988df123a17dc31f87738efa400238bc425167915ee2b590b883df1e2c0c9836e813307bc04c8935088a15ec17c8573213223a441388e11fa201e42fc857302661dcc0fe89408af710640f780990ae642644708fd10c7e24ec5ce41ef83de299c1e7898683df299c31f8419013224d42b981ef213223a441388e311f6260c22287ab0372232454382f90dde22bc3b287370e3a1fb473c847301d604bc05c871705d107be04c86cb11c23f440f7857b0c7e24ea2bdc425169107be2128a48813324d44ed89b70432111431f8419127e28244fb92651c5e01ec14d831b214e16d447088b311be3d2431f893d252a4b9c2bd90f1200e1e640b78a110eee1634301895b0b2e02640d981ee927f24fc4ff49f7a14e283a4dbc63f043226dc4fb90a713f927de21289f6936f276c10c8935124e0f3c55589b714352aae55589b78b6a23847e888b30bf218fc94a92e7079643c42e5816f02ee07243bb836f0b1a3dbc2dd8603136d2aae20b89f693b708644ed49dd883227720bcc59f02f1259e20f924081f7048407d42bf878a2aaa034c5e100d1007e00f896684030afc100469f8d3a1a7a57bc5ff07964832578c3cb1ecd24567268ee30b4a3bd20f7c23d02c607ba265c07f0ade1bc4265486790ce2452569c77d1dad26563bb877d132a002a55ec19312b7180c4ad49578c06255a156c2ad03823f7c91e49c5984e001c61b402b80562712559c0611ea925be4b7913f019d2ac602e80611eb12abe20f8ab8955b284c20f89e68bf717ec80a4aab837e23541da8bf0935326a45d649a38c5a1cd207fc0ff13452a6660f8abc952f23e43b24a7992420452094c1230252356253ac1271b9529ae20f8ac6886310c454d4a63883e2af207dc05301f5298616c8f6e91af068c2fc908090d71c242a390c081d31c24074439387220e4a09ac13516d105e643588d702f2289a4dccc111371293e01f824e948317740f14a3b8d763e7251ac00d2591288615582a4943f02a416b81e894072f8c1dc8a6e9403280420f89e2920f017448349f9807e471206fc2ab01bd27d6310910e93d7188486a47139752107c56245c58da61d143a085c50e26424c7d54875939e21d24f0c4f3226526de53089b713b507760ee81cf0bd1277e00a800f012927569128aba93a3194413142a385560a8a4e7c663258927360d98212936b00fc61c40cf92020e8a065c9b51535000e0658003019d127625b849c8217045c08549c5838205fa15bc2b71389272e38482d5069213143e785c50e5d0ae67cd82b89393028415f80cc938f1c544e149c580623f1a4e1c2d32215031e35580c69383135c7cc4393872617a24dfc6c105be45d24dec03317ba121a4ddc54718cd10ae55d8ab908562b2238bc7171d0126e660a8c170ace306a4dbc07f140526d64f180f3158126ce387871901660aa24d8caf30efa1f424d7cf9b2289241634486970e5d22fe5ff877d180106560ca88bf23dd092e12589051f1122f615588bc925715e427992630c2522f65a08a5320723e3a39cc1e7125a2e2a2a2d2fb0e7243bc2a285cb117a24ac85949a98e722e923c1c1f10f05222e2ac888a934f107c5b749a5883e297a4d1c9011f75267e85d9016933b1ddc3be85b90b19034e27985790d9a034a4cdc4191791266690d837f202d265632885b89323098c37b498b9f5e3e624c3c63f1307429c52d497b852229024bcca75090629da4bbc6450c922eca3ddc8b31fa21eea431d2db10c51e0e3c184048ab7156c96a4975883648ba237c46f0ff101a62ee806887a7110c1e9442d8a1e10b2049c6bd012525ce35b809292db0d6c8e647d180162bc214cc04705311eb693291c6888f3f2427442b183e6) (ReplayFast.packedGroup 6 0x1bbc533453fa0161f3c454920f24ca20f40b88157010a3c0c2c744478f9e483c22385eb246623847e8853f0c0617ac3e7920f025a1f3c90792650b2e0d64122856b0ca24b5c0b8847b00de055c49585751492158a2bac1a303920f2c3df456b8cca49d430e817100de055c04a86cd137215142b1ca670dde3a822a2c665137218fc0d181c912323a841e58a468a8301b44a644478f9e483c223853f92da04b2278cc1f09da035c0a880d11f92052427444ed85ca0bb414e872c888f1f3c907844708c204b223cc5f9034636f45b3446186b2262c2dd44478f9e22a49328fa5157a11841b7844702ae052404282e505363c0c80c444788f20544068844688f30b94491829b0b624862230cabd1f4a1f3c454920f24ca0d6493a85bb1d6a11ec14d8025010a05c221cc7cf1152499437e87fb0c06091c0f782630d721ad475a82ed053605440a48fc909c510067eb895314d10e763c491a084af0d647bb418b862a0e749758f7d053a0a6c18a840106ba0d9c1b4819303161e2c12b435d9efa0a6c7bd9265048a091c4808816841314bc4208530838b2d140b9c41914222c5420c8b1b083208241ae80770c0a079c31f8173173a48e446f883f043e27dc2b580bf1ee61c8c48e88a70c1e245c0e24209883201dc1ae82090823064430281810362165c33087ab0ce22434371825c841305cc1ae80770c0a087c5ce923911c222cc46f891d107e23747b885f703ce18fc4ff8b9f0ad21c8c7b9820921e50d7620c8a5d06ba05cc5ce807711c222cc46f87230ad218fc41a90f125ce2e4c3bb860303890d7631f885e82e705cc5ca42ad8ad219e488f909884131ddc0e2c8a702de25020bec5e30fd905ce211817d02e62db20bec41102e705f40b98419173a236c47080770c0a064432885b9183e16dc24087770ae6435c5c94173883205cc0be863f14ba17e40d1908101d603cc0e28f41172d071694e8b9c82e728440be863f148616d44708fd102e505f620c8b0f02f9069e0e187f082fb0d74970841911b62384459893500ee493459d81a70412266c0e2921302f9082613d88db11ba044c84280eb206a10a431f88a3041220d40be42099f4a3d0491341a7a49a4b8420c81a70c7e071441a863f214e2f9a0d3c35d249a4b8420c89350c7e069c0e28835142907161568076834f0f3c81a842903464b8446d88e11fa217dc03b81c5034e2e4a0e2d03506e2236c46e8113210a068c4708fd1115a237c41f87dd0bee140420f820922720714212802909d9082603b86510c7e08221aed2e1142210645218077055a284431f88351661069e3018c1f091a3e942c1816f034d0ab660f816f25cd08262b786ed169e17dc15641c38cc206c433881a98f5601aa0d3c1c506ba01bc7ea417d88462f420b9c93b166504c6936866a80ef002c4978173034e04c4005817d03ce06a42b98077038617b431f866b11c623ec47088b316f62dcc1048b6b035610e4840926916e108265bd921b0e6e22ba098c1a702e601dc0be800b03ce06a42b985ed0c7e19ac474882711c222b446e8f7116fa2dcc3e084f30be604c45b841a7801617b431f817d038601dc335817303ce237445c8113034e10fc3e78b750ac64a4c079854108c21dcc5bd41a796ea15145be4173955601de27881e703861db449a8fed0f9e10fc0c383d502fa002c2f68a110cca15cc21281a92206238445981a703564204039838300ee1eb410480ed81d64b2c5db407782fa002c2f681ab210203b407785732206237408981e721de237c41f807711c222cc2c986550a7e42c43be90830f4210e40b984770f6a23344cb87ff0dd211e229fc00b0bda06ac84080eb142205f431f81e70ae6440c47088ad03522ec45db8bbb099313cc2b982f90991069e0be800b09e2079c2b9910311be20fc03b88dd0352070c3b689351fda1f3c21f87dd030e0f5420f853f03d62e34858908302de11dc240860b07c601cc4c48b850f5a069c86684e30aea2e1a29fc00b02fa2e343be85732206238445688b3201a2e0a278c00b0bda18fc50881c3126a19ac47088b30eda3fb42788b28841342c43be90830f4205bc24082090f6913c62f6927d163d10e63d0928e84131b9c5ae41a98ae617b431f866b11be229c29f41a7822608244be90ef09e210e40d481a725d114fe05f87230c1e14fa264c07d0de2199c89684c88be74a347a0873701d61cec3ef453f8bda18fc33588df123a02fc391853f0be61a0a098c07d0261070e20c81c316d9189631287ec8387002c2f6863f0cd6238445981c3083217b45ce927d16fd070e0e1876d001610643c08b9f0e2e002c0be841905de17b431f866b11be20fc0f3807711c623ec47088ad116615cc2f68b9d131a1df484186ef201a1ed43b2879f0f361c8c390871f11a11c5e005817d07aa06c420c8717088602f41e9888d036219845ce90b10efa05bc405488da3ba1e347b1918e90172e741b782f90dde34244cf8ef08f0317b431f866b11ba23245ce476d82fa199450891568e77172c84041c39422067e20c8b1482fb002c0be81c3033e28220e1c17d038627ea0cdc2c5111905f6005817d0e76067c0cd880b043e299a39dc21f038629640be800b10160f2c0e18b7a8733035c0688399203914f65be91a516d513b679b888f102505f60e18aab001605f450888e70f022c7a0e1c53d24f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3de07b84710446278c5138ac700f2164c10e8223079604c41e991b706a10f4e2398d96826301e42c9821d04460f2c2398e231b2e46d408e8097222e37d45968f41019503de0988705158a18f451380f7158d04c61e981310e0a085454d821509e21c9c21a8845158913c6562863d00e62b1c91c85f711be23847a488b309e22ad41e08fea886b10d455c470582622b22278c47108760c8c0c5831506ba250c00543d382620f4c10e822313c62b245138a9b0d2a2b1a208c77900150f4e55b83d3158a278c56392390bee23847e88611144d0f4e10a8131158e1c1454d41318fde13c42388131045211cc56386610f5606e449983d30b26104451b83cb00f21bbc6cb915b1da1104691c88e11fa218f449d8a2687a7164c4f689d713de1cec31e9239079620d437788e119ea25244f48ed100d605bc36c8603150d04c627885930f02278c563847307a604c42088319001622343be8d090386182c3778c0e8263110c13d88a30e6e04c23c0c5931fda486c39b873b158e04c60988ac48e7727b44f785f70e7513c63f784f1158d1dce34a92e08ee327fc80d8a088edb1a545bd4761862e1ec239ec3cb031635dc005473b93da27bc4f2923321424a0a098c6ef02611ce653488ab147917ce20c85f28e4f2c145758aa522aa2c1a38fc63d0f922b22098c5f70c7a04c2278c4f1156d1c5e1e092028e0b2b1455b883315911b8e0d583988d9727443fd44f189e22b12364c7cf1f661012354c43f0f9e00822f6c6fd02e10a462f6841315d60a4456d46838832301a336c17322c510ce5c584331639195692992148c1f219441b41318ae604c22fcc41917d917d676d83e51d9117ce5428a1917da47c460345ed95d2104c56b45c9884610645eb453f80161bbc29f45138dde144a2dcc6310c4214c4171852e8a7f3ffc29f87a1179505e60bc88e68803022404284008b6f0d7c93a45b585f2281a2c9c2f913c5163e29089288af701cc2c7457583ce24b44b1456b963a1ce45e2456388462c920f1c1e3163d157e8ae8c308a8b108c506453d91b62384459853d0f3a269229ec5f70f721dfc2fb853c88c300f40ca44398a8a063e582842317c50086010818e8733181421c8398831f0054007801d0801038623080e1031d151603b8ac68a7f2b143938b788a27002c1d688e111661df42e044f18c7a429a276c6470fb5132e1488a2a8993284424d85f9142218fc33588e11166126c38285cb0a2623aa24dc97b148911e67e0877107f6157a230d23f12450386328900b1d6a44c414d801101c21b8435e84ec88733e5c7f291c50b6e0044898900a831f1814328900b087216ec0c78f2b23921b8221cc4390936011c276443981c21b8435f84ec873318147cb92cd0b76402c0c786a91e550de603b80ff065f19940d3401b803617220d3c6050b2e069a191c323219d0ab6899914a81ff284433280ff045107ae75a85bc81ff05cc49a843f24ca1f3c0c6807705fa03fc0f5819500920044009804306f20b9417690dd053a17543d28ff7201640e20f5c173087e1f3c907818d00ee0a940f58205825a27e40b841eb8c7e10e43e7920f0c7e108c5b388e111663f44102812c81ff01dc0b9818d126a10fc17e92650f9e19943d5921b0d920c841918379055a1e3c87191e1237e19f43a182ed01ae05441cc80ff0d9a1874197923311c222cc7e8842303d629621bcc73702de065440e804900860bb438e8a0f0c7e2d9c46b84792372238c07588fb02ba15541418760855b05cc03b818d126a10fc90d86c906420bf41528379055a119c52c42ad8e6e01dc7cb85bd0b761944301842314da0f541564379a4ca18fc2118b6711c222cc7e8820506f207aa1eac6ef0de22f7a1bcc60312ae13c2102cf970b76180c0f5cb7b20962dc20f1cb8d11562f1a0d5c187032218142dc90af06de0dac30f847b048a118434c8400831b071403b8133126a10440f54133838a05cc49a8133031a48e447088b30bee0bf493e8204831b10fc3e7807708220bf45c681ab241e0bbc1ea87cf030e284431f807314121b2c2b988e111d21cf4456882701d62eec0c6806f0f5a15ec5d88bb70bea1322099c1c5126a05cc10f81330bee48e447088b324fa0de20c6c7cf032246ec0c38605219a078c64185e7080243740c6824503de0c7487543798266081691c88e311f62384459807708220812152c6fd0ff61a1415242058dde17dc21f89fd05f215cc3b186f90e6e1c8c86e8b850f3226543da413387aa01dc2089141032218145c681ab087e1f3c9078a090d960be42b988dd11d2044c413820506f2391c4a381fd026601bc1338171088e39aa1bcc3791c8607f4099806f04fa05c472b84478d761fea0e2c6651422071411444399306299a200d2651e2d071623881c4854b1fec1ee895684af17e40d1883b16cd07160e281e702e6095c214843f0801095e0e284cb02e6071449a87cf241e01dc21c844704ae05c409689df22ea1a1c1528eb5127a0ffa12bc7cf241e4994301817102ae02140448f031f66100c096845904ad111e03b8a110cca1bf43fd86030d0e1aec13186b51d6a0a940548b41070510e63328173038a24d43e7920f0cc201dc2cb863f0872111c1ff862f08060a7429f8171025a01bc0ab8149007e0254123865722221b3402e806113d626e42f4866d1d4217ac4708fd10a8a) (ReplayFast.packedGroup 6 0xbc433340238826008c57540e194062f2a00dc6512599004600d82190021004e11287f08023006c11287f101c200443f78013058604cc58f40ff8f9642a2070c01101c21fbc009845501fe1fbc8b140ff88aa05ca070c0ff01c21fbc8b1801281ff038400887ef002603fc0ca8b2b077206947f8800b16561f3c21f86ef0f0e01bc907819e832b01cc3f78b8b0f9e10fc90781a31152006c1dc8ff100160654200819f8f42006c17e8471034e05c448982a50a3e14320cac3b900360bf423886fd0dde3b4474e826d0f0d03fe3f7801b043e2992070c7ef0026038439888db11c23f440b987cf087e18fc03b85f700360bf423883cb241e40bc12b816f00de0a940b840e180221fbc009801b043e071451e4013958e2b1400980e10022289c91c88e311f6238445984430c7a11c41e590f1106a1bbc4a4877d02de002c54c90f10eee1bbc832861f11461cdc33c8abe81c318f48538ab68027087c00d40118036089400980108047104c3bf8a2d07861952009c01316f22ad423883791621004e0cf8423158e48e447088b30efe487a008c7f10022004c9588173038625a2009c0230d3a0cb400d878f08f6004c13d8471087e087c0ca900b0b7a26b407080ff13550386070819e802300440f192ab003605cc54e8acb159a07b410f8a2883c7004495581c382e60a42008c1eb002103fe55a81c303c62d6c07f41eb80360bf423890e307ba096c10240ff88e203fc59141e388e203fc59041c388e203fc51f40e1801610e40cc807704de132a008c01b043e1fc400881e315ae070c07041e38036087c3f881e30387006c23882fd043e10fc13d920f038611840f7881102e1070e21f827b241e11c400d82fd054a247c0b8812d0386055c09e8149007e3e5c93a82e9049e16ec30e829d0d0a174c2ea854d0e861fb20f1c439075e144a008c011033f108c5624011803611c417e821f087e499413d81e3033e07ac0ca801101ae0124172847f1e561e9434491c90fda194423c41eb88ce3e5c16c81ea833f10fc238801b05fa087c13d920f0412078c0e181ef08ce0a940cf8f970c6e16ec2f5866b11c23f4419183bf16a61322191ca9f02e20efc7c6420988e2289c07f849a83df065406b894a83c711c40058439033201dc1378a268387006c23882fd01b60bb47cb853302ae160c2f641b79c9e0d0c1a283351c7906b66d1833b1ae906ae1ee837d06dd069e2ff8af0833f49d4233418f9092414a0c6ca2915960ee456c40f78c5e08241ff40ed83e23ecc0128403064e1e0a070c00b0872108c52a8bcb14de280c58640bd86de05a41b440998e3e2ae200dc0f70132006c05e821d033d02f607b809901da006c05e87ef0ee64b7a05ec01b0132088c92680f68037069c0c68099017a10ec3f780ed043a088c07b84710646006c0c780e112bd063e238843b0646063c211876c834f03b40c68099017a1fbc10e80f7087611c400d81a7166e1cf42b141a788e210ec191842316fa063e18a818b06ba002c9698368831b026405e80f708e210ec1918223043a19dc23a80e1141d03b604c821d01ee03b40c6841913e5063607b809901da063411189dd0ee2282a0c6c7ef013103b604c80f7017a10ec3f7821d044611c4191801b035a03861ae8315031629cc1b48761220d02f604c80f708e211cc3f78223043a02f407082f900f2087411180ed171e2e341e585ff0dde1a546cb87b71da22c9c33b8097222e432c2e28f3e81db01e410e8223076a46d46cb8097222e432c711811d1bea2cb428080ed20ee1042070c9fd13e222ac50540bd8e72296a04cc0f701c202f404c8bc28263266449940bd8fe211cc23880f701c202642da8131088a0854331818d0be606e43d58933212e02f40c7859700d6180c37e8419150a1bbc1e58ed0831f11c4005888d0efa3b5c20c91ce831b16d422282150cc611c47a58e2f00f610f435487cf24ca22a40db829d063a26840c68597031e1fec3c18ff702e204b47df8097048a1b7430188751399063e123878b03de49240968fa50d6a1b820c6c47100161df40c687fb0f1a3b5c5a38ef0831b091c0968f5d0d6a497c1764131888a026410a84730dde475413d8ed10b9225442a28131054a01e423083d281c311cc07081a722c603da070c0e10452069c3f884710ce23fb490d818d0dbe16d43c8914b22be21ec0c7869914aa1bf476b8da105123bc20d3c0f701c201dc0d38228831b18142cb81c281c3038407b818d02e615aa0c6c47301c203dc2b580f701c208a40f1846b00ee11c446d85f711c222cc1cc81ab171e2c4c0c68574835718142cb904503561b9c8ae8d2323ed0e662358399076e0f04589818d16d50e6646d88e1116617dc03b86050b2e11c467b91f703562c4c0c6853c8357411482e86e70eee1b8c09641318016416c56940e181ee11c4070817302620e6423981aa873305cc2da41ab82e61a0c23581731d9a0edc2fc413188662e6a070c473026210fc3e7920f045203dc07080770b6a2f0c0d583b7171506ae238843f0f9e483c4d081871d2e1bbc76887fb0dfa091c3d68e6b04ce0f4a098c473087e1f3c907822901ee038403b8bc300ee1c5c29f40e18c0a165c21f92650f9e198423880e1035606443c582a502e204b412292bf12da0a748058403232a3ecc7fb8bda81c310fc35484710c0a0e6407086cb0259)) (q (ReplayFast.packedGroup 6 0x107c365466788ba199c1e589b715e50d46856835086430c6c19083da8d33045c6ed467d88ce11fc0cc81691eb519966d682bd1b19118e2318cad058e32fa231c2c10596340a124c46311aa092215fccd70fb2336a14ac62b0c520a5434c4249857e2a3208fc6650492047c33e46cb878e0f1451c467d8cfa3592218c41f08622b2233cc6cb1dcd199633286788dd30f8418a83de8dc735d41608d968dc31b8416382cb1ae51b866cf82c11af51b2e1658e6c8d931e247a346a99c1e0b1c6fc46819f263ed4186830f00121a0414b4065814a01944a641298772101a08fc129023e0922350c5450c691a766138c290c691a666a68d4b0c691a562ea92a08d1f173c5204129823e04a2076c6d301d91a2e2a285348d13016c5594683896e025213bc2771b3919f6091811d1ab5199609086648cf332bc0958a748ce31b5c1e942878cf60a1c1408e6a8cd71eac1d34287850e19ea104c0110411199e4ed8a2e8ccb047c65781191bf11956360843e8c8304dc0a181ee8873109421c419f8d8218f2009c0130fe506562b7856115e905e60cf81790eae065231fc045007e057221cc41d082e2b8a155c2ab08710a9e15582a68c7b0aac7db439985560e620e1c2ab213505d6155817480e701cc0e145b98b72070a31bca57038510ce21981c28b1f163c0e140218042070a0c5c18b0385004600881c28c3f0aac347461d855628d2234c2ab08d1183615589048bf30aac855457b8af6070a1e9c3d3038517de155895483970aac0e545f3855622522f6c8ef03851786155907c8ba70aac8c841e9855607a2262c2ab09891726155884c8b8b0aac7b445bd85563e82118c2ab046116ee155860c83ff0aac0ff44a78556129a2dac2ab0c810a7e155829e8b4f0aac8ba459385563d5a2bac2ab1fb515ae1558b088ac70aac4bf454585563cb229fc2ab2111094615582508a7b0aac8fc434985560d221e0c3c10385146615591768a270aac8be450d855641ea278c2ab213913ae1558f6489970aac87044c985564042250c2ab20d1126e1558c4688fb0aac526424d8556093223dc2ab1f9d076615581d888f30aac429439785560e5a23ac2ab1ea1118639481c285c70b8c0e142df85be070a122c24503850b5e16b81c285bb0b740e142e185c2070a16dc2db0385037606e81c285b30b640e142d185a2070a16ac2d503850b4e16981c2853b0a740e140d581aa070a22ac2ab10b911161558f8886030aac180430385560c0a150c2ab05410bb617681c288871cac0e14247848e070a172c2e5038510fe155872e81a303440e140d781ae070a14dc29b038510f645e89230385036e06d81c2818300440e185bb018110ee02882af056a32b221cc14b168510d621c84351dd910e615782c71d85030600580ad815a0b141638e0b1c2e16946eb40998132220a056c915059e02b204cc099018202b221ac2bd1d5d03b638a83aa80e701cc076443380e64522084c07302111046039896e819f01cc067440980e6273a200c0731399034e03980d287bb01cc4ae401f80e6007a158c07305610f4e039883881b301cc06c41b380e606ca1e7c0731fc10f0e039923a878301cc80e43bf80e624021dcc0731f650ed603990ea875f01cc7fb43ad80e613aa1d5c0730d410e8655c8011082e070a1ccc68d24a10e0e0088732826704cc03b83798de21bbc60c435d80e61b2219ac33505820b2c77643359d1a0b1c73741338dde1bc457c40b1802204cc0e1402580e617842ee80631f6602c4012432f99f236ec649432397c601dc56c42fd8ca219f42de42eb85ba3dba174c01122fd0b9e75782c51bdd09be13782c3883e2592137c26f13250a9611e82390a32294c0e1429185ce22dc0e1426f8022070c210898484af08f411f83ff131d093e3428fee8497187c5b1416380e608f40b14209934e2ad2102cd891d3e09f472e41f1897636da0f7c68b03db0ba40e141eb97fe2fe42418bfa83c70bac6ec81c2838b13d4481852e83872a9c0e18aa7038a4acc20f8383167d0716553841f167e008c3f041c394221f820bcc2ef02f206520d8cc0b083e2bfa0cfc19f1dca3bb43a58eee833f067c3aa874f1de5067e1d58ee6832b464c3a987591e4905e63a8875b1e4505ce0ad847c81830abc6e985a51bd5026616282bb1c8a16947554023804603040118077038624d40118011124e01dc00581c502f2087c0ca802300ee070c0b9802300ee004404c8aa6832b008c060c077033d02663328229032a008c00580770022026449381b103c61df41d688e311f6237c48e8f490c7a239c2d38037082e25c4392857305e61f6c37c80c1233e1f0c3e286e90dd623420f1c41713cd06c620b8aea813306c4011800b00ee2b1c3be80230016065403b88e702de02641e783a0838b1df43c28ad8832b008c03b81948133105c04c8aa082eb2d0425088b682e705d449a4023802219940118173004619940e241a5951e139a099c91b116d008e00881a5154e11c40d2832f0266008c20b8acc8267069431e801103c6180c49a921b0e6e108409941e3865e24d4239921b002210ec43f81e3049621a445b41e38e6619445ab89050d1e19f481c8f3b1e721a840f881f50e1e10220b9ca1b02e62a9a0e2ca1b02e6070e20b8ab8834f004418141a5884a00442118b38833f0044553419588422ad2099caa915a2) (ReplayFast.packedGroup 6 0x31b2014c33f000e00241b0862d0c5618a430d802901ce014a014c62b0c5a0cfc0048361000e18a430d802900a7318c141869c80530cfc00485cf0bb2139c27183610bba3d3402882af00520abc00890b6805308e42ce85d90bba0f0409d8a3b00d900261ca80290012039c0288d09067e0abc1718d551a7a11dc6528037008a0ecc628805306a60a0c694405380a2167468c816100a6322c032826d19b5014e11a80a30566014c40443b3872a00a469e800901ce014468482af05c635543558ca5006e12dc11c873f19160acc436889f090e141c6a484df0eae35421cac00907ae17642e7859505ba139c0a580e4805300240738029072a13fc382439585c61f646814293847216742ec85cf09c6138428c8182805300240738051055e0b8c01487d90101039e1eb80e68053002411c85970b3a00a40c182f914090616372871a830702141e040298b2e17642e784e305f205445024009867e0f5c25b82390b3616742ec85db0bba173c3b684e7088a1e944e287ad0012314c6348c5d0be618544489123113a31c40288f930e0e09b405d873b0526316463086fb07c60cc41ca8c6480131eb41998597000e00a46498cf90c2a07f445088a50fa20ecc417881b15ce060c0c2840b001201e481e47ad98e6001c68447a5888a165c00585cf0bb21db43c1c84f09c517ce3ec8c6e888b173c2ec876d09ce1aec19f83d7096e17cc22283d7067e173c2ec876d09ce1aec27187a5065e1eb42ba87828be71e941978c730f5a15d42f980808f5b461416f82bb00a11e9617787a48edb0cfc25b876d137e1eb43d9832f0f4b1e940038c728f67165c3e892470b2e18b43e889bf0d8200fc31583b3000e1174631835308aa0b6420343b387c6165c3e8833318ba34246498cf90c2a00bc44e88a11f6a20bc1a0818519e60d4c18a8cf507662b823d8c00718c60a141358c6d22da31623d6c33f0eda26fc3cd87a50b2e16323d2c32f000e11123bccc6f03fa32823b6c33f07ae15d400885970eda2ecc3cf8c6f000e06243bc8d028f3f1e24287878f8fb234f23c4c7d918e51db619f8081096e15d43ec85f39a7a31cc019842d0a1e001c100832f05a201422bac4250be602042ba82cf18e517ce2cb841d0fa115d604082cf088b314c2d28c68867f15d401f8445067d050631686290b3a02140a080b712990cfe2ba89f90aea00fc8f485f30eda0cfc3c780110aea00fc11c85970b3a07bc3c4808d010e253414d897513aa274c3cdcca503fa31ca3c4c0110bb2173c2ba91fd09c2055c85b45758aea00443c445758b9e17642ba84e6868b1e6c65283451a511e6e1a3834f192d1e6617b8aba8f23163417b87d08f1f165c6498c5d065e34241a781fd15a91e262e785d909c61e1633b87f88edb17642e7876d09ce138c2ba87838022213a3bcc159060d1db626485d90b9e47f427081590e2f004418345f38bb2173c2f9859505ba132427345f38be6070c00845f3808a17642e792ad23fa2604905924f1302482c3b687170b2e17ca3b6c61b0c5a0a5238bc7571aa917ce17b89d287af1c5c1eb85830c52186c3b6853706061b0439d80510e1e17ca3b6c3d70a4a1c5c2c1830310521c1239dc2bb055e317238bc01107ae17ae2c087f887eb340c692828318990f5e31485d90c36173c297853109c6138428c82e286930d2400842e785760b9a150c2a11bdd0f5662e82c118a90e6600888ed22321ecc238827b84f60b241628e6a84f737d41608ddc82670b2473640df88aa004206cc0990015034e0c892ee814f0a2497c401b8ef2006c35e8473002210ec38f8cab07324b1c30f83f501a6029c53880d90ad5029e239871f0ef2006c00892c70a4a233c11880a681a711cc008871f0ef2006c9638525119e14fc385861f0f0a08c421d8cab0bc215ac60f8a71014f446c3ad874f07ad006e239801108761c7c655877901a61e1423883790bd60394292852b00360f5405380df0d6a3cbc88d827b06de074c272813284f709ec3f843d588e6004438f80e50a4a14ac01d8043219a0dbc23383d523161bf21eac4730022446c5ae83d48bd7034c1bc822887eb1e142fb437988e21de4069837887e70dbc10443d79cd20ad47394379802211cc38f92c70a4a088c29591990e76446c30e85c90f02497c82f836f09ca0f520cac36f0ed9034e3c180d308e20dba09bc3f507e60f5a069c01108e61c7c10f804308e204143c180bd0e2e05444678137029205bc008877908e61c7c3c2822501724b1c30f852b1f4a034c7c288810bd6446c59a83791e8a06523c1c78304111e1629692c68f07087c239871f08e21e06199847f1f9a119a3bcc47305211dce27986390e1215342a784af0e811dc67108e1f0e9e38723b6c46704111d861b482088cfb19f4104473d8d8a169a39dc0110c3e3f0a39ccd2504e6335a2a0c5dd0bb216742a040a781ca037c29680a70bed1cce360804908a90a861578dfa816715142b180b305411cc69158ace8cb7045c06f41cb8396003c32d472f878a4132104c209084a2ad2395c86304a9032e08b80ca8e5310c455d4441a24a0a4219bc557088100ae19b802a8d4b04dc352423b80724912032c23b00c903b611e80ec8e4f2884008471f94a60b9238bc83104dd08fe11f876f07550bb65a082ec812f045c04b470580a21be615782bd1a051bae1e58d768d97))) (q (q (ReplayFast.packedGroup 6 0x36c00886c70c5a177445d873f00be021c7a0810700aa089a092c009206600442cb8a830c52186c2f585348053002481980110b2e2a0c314861b07da0bac01441078bb2176c0c240b798e60b3c6aa402d805a31b202aca23042500b6003875b18d500a6967830680130cfc004836500aa00a4869833f00120d7c1b28029005a1c74316861b050a0a0c1358295057e1b648af830a805b1f64694402980aa0cfc014800906b20d7c2ed85dd005a0e8c05b805105b2340c69282850506352c8ad8c4c816f176c2ee833f00120d7c1ac802d07460dc402a8029048e0d94024833307ae08e41478107016e34a46928d0b0ed20b8c1f48125061e224443c8d2710de02ea083cd0919e6340c3b483e905c60c3c62e8879014221bc14b87010e5902de315862d067e00241ac828f080e0d7c016802906ca0ccc2ed85dd07460dc402481411a2a0b8c05b82851a2502de14785db0bba0e8c31686290b3a1b647d480b70822041a0a0c45d0022165c2ce83e9050a2ffc3408885032e06fc1e6877d1aa245cc6aa402d80aa0cfc014801100120d641b2835f0c5a18ac2cb814100a2101c01682e31aaa340c6928d1508ba0fa445f414180aa0cfc014800906be0b646818d25028209ac66b41418bb2173c8bd915d09cd04962ec85cf09ce13840a0805f21ed00b611c83d7067e00241af836506b200a402a802d051e07b42ec85cf22f6139c8f2916a820f0a0c61d402d8022041c092802d0299049667a81251a41041e14781ed0022224407384df020e318c68e8d291a16333469380a108ee1abc3b4870725b621cc8a24107829a09ac0838c58829b18ac316828f080e04ee679926f07d2256c56d41078c5618b4147840708ba09ac6658cd119a60fa42848bfa81cf039c078ccf5199a09b461e40e78022039c315862d051e101c1f480f1083e11749378ada81e32f949378375050630ca073ccf3187609b46654055867e00a4123801100120d641b2835f07ae12dc11c862d0c56176c2ee82dd05a20b7c028840700aa039c1d180e31a4a34546378cd707d20dd45f4818904e2137c62640e78bb2173c36c871b229a1e0a071c7d91a7a014c63940558bb2173c27084e702b21c5c014c33f00120d641b2835f0bb2173c02a80f109ce26fc07182cf067e00241af836506b20154078802901ce01647c3805081e31aec12640e7867e00241af87391a95038e014872518dd015601480090e6600ae0158c6f058e3172015c2c5059e340a014c3d70bb2173c014802b0e0a038c149814d0a26139a015c3d70bb2173c2ca84e709c2053407240298e66002600486c5005611a4015802907ae015462e873b059e01448918d0280cb056c17f40558b9e176402a84e30056056c1814059857a0aec637402b867e004400483610bba01547a6802906b60ccc316862b00b2039c8ed8051080e33d46498cf3186e1a4c1f48a7d083e0ec4032802a80b30cfc00483610bba01547a6802907ae016416882d919ea324c67c8d0318ba1a4c28781fd14610166316833f002200241b085dd00aa3d342e785d909c600a41ad862b00a2101c02c815b216d016667a8c9319e6317434983e903fa28b202ac029067e00241b0835b066618b43158055137e33d46498cf919e600dc02c82d905c601442038c5d01df0fa40fe809a80b31cf4004405580121b142d38029067e00241b0835b06660f5c25b801100aa014416880e719ea324c67c8cf31a0631740fe802f0a1e10b457688a1078a20bc0bf4055896e0cfc004802906c20d6c19983d7047218b43158591046a0a3c20380ef23b61cfc67a8c93184633e46798d0318fa058401b847707d21aac051825f10da21dc44f880310020c4c244848700b201541bb876b0b46168428185cd03f6026a077c62b0c5a0a3c2038011066612dc0f780ef18c2318c6108c5318d231bc1f480370136107c0fd8bfb0a0e140c0788155155903c6037859121721f5c410409b8022026a077c62d0c560a3c2038011066602840778c9b1a76347468781fd005e1c0c1f4829715c621b41e2846c81df18b4315828f080e0044199803300a61de46508d251a2a0fa404dcae3078a0ec40bf80658d0220aa029c0330a1e08042164029867e00241b0835b066608e4316862b0b3a0bbc014805300a2101c032873f02761be40c1809b09be0cfc02882ef0df200441b0835b07ae03bc1f48d0f1a2a31fc6888d0b0a0e048c22e8a1c81df0cfc02882ef0df20044315862d06b6101c1b083d71722117468e8d1f243a34942838a1681370bbc09d86f90136327c1428c96813708e439f809b01de03c468940ef8bb2176c2ee85cf01de3214142896a81df0fa4461886d10ee20040778285024903be690837519a9026e00882390e7e00fc2ce85d900be26d44a681bf01de34e46908d13190a11dc01b845d07d2026c50940ef81de03c63ab8d1481df00442ec85db0bba173c1f48aad050a34744b58477006e026e0b0809b002208d4461886d10ee20b4401880102fe03bc0788371083e2cbc5fe906f020d04ee15782e280cb18ac316833f00120d6c029840700a200a400382ef06c20f5c2cb85db0bba31846318c5303de0fa422e838317fe2b8c0bb87b1050a29f41d18c6d010e4562029c029067e001c00486c501ce014c63785a705b1014e2cd85d90b9e014c27080ed0e9a31c2029c4df0eae) (ReplayFast.packedGroup 6 0xb24656402d8e2a1c2414840298826108c57140098b2e00240058029029e0bfc16e4029805200242cb80071f1618a430d853717661e140c48c6918de141c635402986020b7a004c02900120b7c2cb80071f1618a430d802d0a624b1a016c4730012019416f402980121b048ec40098b2e1674014802d005e00a40048597000e3e2c314861b006e0d6c02885370aea014c3ec8c730f3602ec69e40538022165c0038f8b06b60c543ec8c731a521e6c69e850f00bd01460178239008a0b7415e80511f0e02a402985a70a8204e450f405381523e1c16e804504721a1c0ec82ab0a8100de2cb8009006e1b149484037868a0822017c0290b2e001c7c5859b005e02043628f60805f165c2ce802d80920d640ce4029805234540048d250b2e001c7c58d3b0c52186c02a85370bb6177401680511f0e0e8c66b8375005e1de45408adc805f3e1c66b8053001234941ba82d1046e165c0038f8b1a7611dc23e80b70d5e1da401783e3067221f443c8861101a00dc38081d9190d014e2cd86d10d9e354c6a586bb01d900de66b805704a900be3b483750a1a126c6a98c870da2015c3958701054500b668a80091a4a31bc2cb80071f1634ec314861b0a6e18b431585d9051e01641f48407002207ac22b8d3102e6116c0c4854d1a8a300c2ae8c04805318a430d8597000e3e2c02a8537005a3e1c028805900523f943c4878f1fca18ac3168f87080e014c02840299f0e014402c862b0c5a101c314861b0b2e001c7c58537001200a4017803718d100be0088597000e3e2c04d80bb1936343c68e802f00d902ee008850f15da103c572409b8b2e001c7c5841f03fa326c64a83e903d500a601486c50b2e166c199879280a700cc287809a805b00b4314861b0b2e001c7c580550a6e3f9402987d9016d014e0298fe50b2e001c7c5862d0c560b44028840701c6121424187890137028400889871392204c7c9825f07d21f6468c40539fca165c0038f8b0f1d00b6314861b0b2e001c7c580550a6e0024316862b00a600a436289f90b4e4b941998051080e00b46348c9b1a1e347401780ee80db0fa404d402d802200dc28785db0bba0e8c0368c971a1607f4016406d80be107c0fe8bef191e0dd464a405f95da0ec456f40378022165c6318c5318c200dc1f481eb083e026a029c6290c36165c0038f8b00aa14dc004862d0c561a3c02f82d100a2101c0298c6918c6314c630869d07d207041de405380aa18a430d8597000e3e2c29b805f00521ddc00485db0bba0e8c03680531936310c0e08d1c80a70b4402880110012143c029859701762bb456f807f076230f205dc41f12ee05dc7ec8bee80db186c008868f0c52165c0038f8b0a6e01b42878a31083e2a22036cc4319a209c468e405f80121a3c2ed85dd074618b431586290c36017c03680bb06ea030c1678c5303821a72061c597000e3e2c5158a7712f2030c63440bb859e318a036c2cf18c1017e1678c5880ab017c16e8045047218b4315859d0bb2177420380551f0e02a4343894d0b4e0a7c036405f85ba017c02880bb08fa0af402f805105ba165c68a8d5507d2107423988be8177017c02885950012165c0038f8b01761a3c06f8d3b1a4a328468a8d4b189a12fc0e083e914fd037e15e82dc81770b748ed836b0991017e16e804504723e1c05488d909361a1c2d385408013002416e81c306a6011422a868700aa13fc8ed81ff0b2e001c7c5805f0102002c21c405f80120b7402284550d0e070c1a98055054e0af402840558c5a18ac4e18406801300242cb859d00be49c402a405f8b36165c3ca40558b2e001c7c5800900aa18b4315859b0b3a00a42ba8233065a0b44184405589420b7a004c597000e3e2c316862b06be0d4c1b0802905be195c028840700121e6c20f8597057610546348c530b4a002c5ff40098c5a165c0038f8b0c560a3c2038597057631a46298c7318c2169400440298c3618b42cb80071f1618ac31485370aea0b44028840700521e7c3ec879b1a3200b61f48ae48053165c3bc8d15010200261f48ae6800f00a4004903300120154073836106a6013436380df0b2e2a0c11c862d0c56001c403852305ae036c0288407249e00b468a8d4507d22ab40958123189a1cfc643402d8eb20c42003c0e700aa0d841a9805f0b2e002454185010f5a1f640038c931a063174679802f14c207f402880a107d203341f78340800f0154073836100be1eb43ec800906a6165c54182390b36001c6298c6f18c2148453083d300a20fa41a0887910de02ec63886d30059039e7cb800880bf002402680550b2e16741af819c80ab002402680e70dea00240738597150608e4819859b00aa0f4c0268a61100e0044316862b0b3a176c078805f0dbe2534946929f0fe604f408887ec81e300247cb80290b2e015440390330c5a039c5308051002218ac2ed85dd01e2101c1d187b1027503c62ed859700122a0c11c90330b3601541e980e709ba17643728a61002218b4315859d0bba1fcc3f5810681cf002402a8a6100a2165c54182392066166c1e98521100e00a47cb80110bb217742e784e90db203c40738f4d138a441c12483150cce09c466440e78bb617741ac83a301cd0156004859700aa44ac01486c712e60fd4869830b1f3a09b415f4107874a10141984055801240cc09282d70b2e2a0c11c859d0866)) (q (ReplayFast.packedGroup 6 0x18fc4a686cd010a26e2021c02303fa006c0138095201600441c1847300561fc425a862f07fe13ac0058145004607f43e78661002240cc3f685d50bce178c9428553034a1622013c01b105211cc013801b00160044289847102920122013c02303fa009c10e401b804611cc00d4023844a002a00dc46b0016006c17681510022118c1488043015207f48a0800b043e00442388023201618bc1b384790a5e44d4059925e80370044238802300b2006c0e0404388d607f4104800b043e00442388023201618bc0fd847f036e0bb40cc85b3208e11ea005c00b00460044238847300b2070400d82ed008605d2024c1f9086a0a24070400b802240cc10a800b09fe07a407280ab0c9e19dc297400b842a004481985d3001601240d3903303de1ccc2b580988093085411180112066174c32b8303001600448198229015a012488a84550d0e0302114c0110d8a477422a800f0181085610c8011206607f410a80950462195c239847108d61fc4015900b00f612d411480d314421a1c8ee824c846307f410ec46b07fd08560fe82390022011450f861d08d60d743f840c18e4e07ba04ac1fd08e6009c0f783fd0022086401583590fe219840608715098a0254328903304290256239802703de004406087f109d6003c00a802b0cc21c540fe83fd098a086418a83970ca611541ad835306b21aec3638957215e02540b840c1804e11ac0fe847303de0ff43f887ed0baa08641ac835b018240cc00842198022108410442158022002c7b180ac81c308540708d9e842b0af41638d8a840305fc6cf41ff83fe0b3c35441ff9dce0b1470741f983f20af41578ed283fb19b41d041fb836e006c23f41f99d520b1c75b41f19c520af470d41ed89e61e8a0f5c58d0c8a150a0ecc74b1b59072e26e86fc838b45c421341c3889610020b3c29d016201ea000c32910e2206404e853b023a031400092b4816f11cc18340b18d6e08fa00dc47d003602c438f406580ca0b041628dde803711f435e8841258e14fc31e80b7195610ec295852d0e1607142f08f2f02ce006c3fc416782ce11f411282211f960d8c10d88870fe607e490d82488037086400d402991e625d401441c188fe1d820bdc473060105066e481411d210146028817a82730a1c09c417ba24205ec4928d7482f70a040bd41bd9b5a369c2878d5c8027004c117419d876a419a0cdc68d0d361cb405d418d9526090a059c01d0a8a02cc23a81f50c6906260c48db51e1612fc7874189831236cc2608f0c831312f40f84185863625320c1c18304f221420c1ced304fa39c20c0c2c51ac505fe16382cf1ab503be15e8eac81c30abc6ca40d99d5a0aec6fc40bd85ce0a82013c02709fe008a013c011004640cc05e802306b200441c18027019211cc008800b0cae0262064c65125ad02f61c180230022009c12887fd0a7a164c23980d903960042013c47d0ede0d6c3ca859305f9008e23980110046009c38f82ed01631c3c29f4077884a2b02013c011004e11cc1c1829101520394058802f9f2a2882013c0230ede11cc00880270522330423180a900ee0ff41fd802f144102c60088473066a11c40a480ef0dc100be27a802e80ef11cc01382e9052100be34386350ca21e32013c0230ede11cc00886bd0a5a00bc0138cab003610ec10c85c9066217dc013801b043a0044118846b0c66228c3f8402f802200bc06481f3003500be011846b002247cc29f402381620e0c23980110046165c328846b005e198c10c80770e3e14ac54880430bc23e142658633211501de017846b01620e0c01186510022032403b8f850bae0612017c0230162006c0178077802203241c186510b2e11cc295851b18ae18d41fe8348805f006c0088183004602c41c186511f0a1744008801b0e1e165c2624023805e02f40588473002211c40c0870f1082008c1b78105167a16f40bf402388e6004413d800b0332119c03b802315ae29bc0bb819b073d01de0708077031906162538212830311c401784730022006c38f82190f02172492f83f2805f02f4058838308e60044017852d0ca21c7c38785bd08e611c41cc817f03a6119c1b7832282ff00440c0827a805f11cc008817f0e3e00bc0c1c3fd0ac500be058817f08e61c7c387801118ae00bc26241818022029c88c417f8162210410a801a819318cc313862d0c42032205ec223017903261fd85c4817b1fbc06480bd0cf905ce0549090817b0044058861f0c1a0e0c32787ef0cba11cc238836f017a087433b867506f21c3c21f85bd20721afc88a8105041a497c2dd8b3d005e14c418a84e509e61ebc0de40b188e211cc14880b107f60ff417680a90022118c6608195008617e423c821f020a194435040b188e602c20a6c2a90e8e1f320a0c2671d4d04ee25c850911e23c02028d12104fe014209ccdab14a235d2099c1d51f9904961338dae822311340884123875e1fb2088c1b90cd5041e2c68ae081e311cc1ec40ef814e0a1a073c3bf0cd5038e307828c81bf0b944d982ec81871ac43598f1a817708e411e8290816f1494963409b8c863fea040caed0ab22bba036c679058e0b047444065826637e202fc609030101660db83670411015e13a8e5480ab357415d8d8c80a7014c74a82671b25014e14082691afd014613982891add00de01b8c95069632c201bc33d06763232017c3d5058a) (ReplayFast.packedGroup 6 0x1d420f83c9067606946828f2900f50fee03881988563107c10e407187f6107c10e8075083e01c402c417783320fec03a841f043a3fd402c4087810e253203ac19907f6107c10e813105620f240bb90071196203c03a821a8563066409883fd0f160ac21fec41f0262193430083fb043a131c098919906420ac615883f287f7085c0984379835e0de21fac6850d6a1b048af812c843f15841604131883e04c410f43f3883205d21f7c77d1ff50fb62aa8571066e159416043e182ea369462283e90c6a1c646c843bd881e0ef207ac6dd01e90f7e1a583db858602ca1ecc0450cb50f5e1f18636821b1cd4086435d8fc61f9c1ae89a308090f562eb85e506910f363699078878341e436b86d30f2d0ef620c802687770a44295871e87670c2448380b28763486c0ba43a58332009c1e486eb04390e8e0549142835727640d543a1920e1a0a1cfc70f0b790e6620183e502e90e5e144833506890e5617d87bb0dde2a5a1c6ccfb18ba047463e434189e6045a0c9cbe10326243c7fc8341009d0e2e14483350aa10e0e736834386863b3a07ec0fd12990de618485e886ef0b0c1a443378512154208bc2890a99024608b8090811f045c047410d822e0432087c117021d08b608b822c816f045c05b40ad822e02b2113c117044d030619b80c0866b0cd4060408981120302042c0850181023604680c081b7036c06043758b0a03021b7c57901810dae2bf80c0828b0514060415182a203020adc15b0181053e0a780c0828f051c060415382a603020a1c143018105560aa80c082af055c060415982b203020a5c14b0181086e10d80c08203040406041038206030207ec0fd0181034606880c081af035c060414982920302041c083018104f609e80c0827f04fc06042e9827a0ba21b3cd690381070e0f981c282cf059c71743658fa613f21aed26506b90bae30d82ea82670d5409940c38d4e030a1afc6bb23fd0d2e25b849e816713a4059434989c202ca1a2c4e301650d0624a80b2867f135c059433d89b202ca19dc48d01650ce624880b2866f160c05943358afa02ca198c4db0165022604480b2865b13440594325899e02ca191c4cd01650c8624980b28627123c059431189a602ca187c4d50165021604280b2810f021c059408b811602ca185c60301650c2625680b2858712ac059426f84de0eaa119c233083e28ca123c2c3048d0c1e932857a860744dc83640f7a01603da15dc41f043109c61da921a84cb066418382ba840b02cc2c380c0824b08140928d7d04e239fa092c2650249071e0cc8303077647d40e343078c9a26743bf82088607107c0cc89090791004640280108603160405942ff8eb21d2c76a411f823e05760ae80c085fb19843d485e8858b0e341c541f183320f2c365821c81b3036416282af1bd904ae6fe874b1bfd048609580ef024207c2095c2c702563afa175c629000e14ba16eceb9097613046c742a19d7a3aec25e8d92846b1394059823505420b746cd42a1897613046cc423589ca02cc7728d9d097a3b82110c17b005d08062ee894e8303157416041398aca15b409c841f046905fe100817f030107f67048d5f1c1a139415040ef81de3afa0dac1fd062a0892067c6410181007611080c0802f1e9c01f8017003a0c9406785c3149e47fc34f863303690ba602d92b884ef182c0594073a4ca01ca09cc56d0aca2bea053c139014e19ec13b8d7885cf1b5c3698550805f066414882ed01521bbc0178334831306240e042e58a760b0216ecedf097e3b92160cac1083e07e215fc11706050af6377819884db459420f826c85771df42c642318462107c58142ab8e6a0452154c3610b6d0a9e17686bd053d0a8e379819883af0d340eb42a1897e02ca14fc2ed23ce1c7a14bcdb901650a5616f8532852716742044289895202ca143c8b325350a1621182088507181c059422f8aaa159c0d3419d873a486c84783151efa00ac310819d0c02131c073883d016504ee518841f045d006e09d801a84ff490c1114097896e025a009c3e30881002e00580128103002c040427d80160c8213dc00b0e610926005824884f3002c37441b1801606c213ac00b0e5109ce005893e84db002c4d4426b8016162a134c00b1361097e005842a8053002c0144255801619fa128c00b08c909360059168845b002c11642478016264a115c00b0455089e0058226846f002c1ed423580163022119c00b151508c60058c0c845f002c544422980160f82112c00b08a1088e0058ba2843f002c5d4421d8016297a10cc00b162d085600583de83fb002c22941fb80162eb205dc0bb0a560a920fcc00b1749001e2cb80071f15023604680b283d30cdc2d487490949070627280b2833329ac0cc41b789e6069e86d80b2834b002c3f9419980162eaa0bac00b155e2e42098c00b24b1039600587988183002c50040b394c6002c5d040ad801608ba055c00b00f61ba40984099807600fc176409580161594577405980162e02024c00b0e25010e00587f68057002c3fc402780162aea011c00b089d006e77f8f050a1e12e2008cc6703c5002e235800b004607f400d8027012a18bc1ff900b0022195c8198536801700442398027070600ac01181fd0036025431783ff201608643f887cf096a22a4021800b09e2111c0bc400b80460e0c013801103fe006c11c800b02ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1f646d840a3816236b43aa8da9028e359c05181531aba35ac15c903c816300d438482e105be35746ba80a10062031440a8f6d03ae36c435e91131b56492c02886df04dd00d66d780b11b5203343a5874f1b5a36ac16f8034819b02c46d480cd1b5d02c66d780b102a2365c1478d5d0e3e02848a288711032031400180330a02369c4e087511b5502c66d7828f028e054c6b382bb1aba028c4388819018a000c01880330a0235d46d382df138236b43a48daa806b00d46ba82b5019a02c46ae80a1135e031201acd75056a00e401a80311b4e35ac6ae829901b636a41308f4f0b620b746d780b1019b1d4c6cb40b185c2076204ecd751b5a0b2c35680c10da630fc61e89c710b61c546338d5d006202c4121885710323ee404e8d670a8e44ec0578da90a16000c3ec87e70ae236c421681671b4e042c1988734813b03044e38d5d006236b435682cb0486215c40c86d301d60274138811d022603340de833f0d7241e2058cd75069a06b40588db084df35d4199834d035a09bc3b78db081830b34060815105f2365a063c3e91b4503066cb8d5d05fe36b40f782ed01821d646d440c18d761b4c4dd8d670236027406089c11b4e41e406340c1823641e406042ff86420bfc6b34321859a1c246cb8d5d0da6046c190836f0e850c8635a912e85ff21ac16642dd859a36a46d882dd0fb236b216ecc3f187a272c2da8d8d05c20b7c6ae8d75014200c4358834d03ae016442b856d103209ea166cd970da636a43ac8fc31b590aee6b38d8d065236ba150c2dd0541097e12f8edd04da0a243cb827e80b301648bc42b780b2454a158c0592469025602c8094838b01640e2400180b20002072c05901c9020602c80808527016430b40cb80b2032a13ac05904e9031e02c80c684d30164134428580b226f213dc059056d097e02c825e84e30164166426580b2226a131c059084d031602c80c4819b0164066400380b2000a123c059156d086602c8b008407016451341fb80b22b220f5c0591585079e02c8a9a839f3b1c1f28ed8837f018c085402780b2009a0d5c19300550676149894c83270a0c300834a8323016413d80278836009a098d1eb05fe3c1c767408b8e32188c3148735022a01ec0d9808a822736a408c8e2a806f016413d8ff3006d034e13b8605069502fe02c8026811718c4311862907e21c4486e4059850a109402c407586820b02038ccfb1a061d2c683405980ea01c40898131017e089c0c9841f0c96034c132819100b206643d0813106020be437783b701163b440ed82348323069403a8071044e3fb41f940d380ea01c40898131017e193c113841902ea061c37382470c960c040c982830cba107c0cc81a504ca3fb43e780590f42064404580d3068a16340e9808705f2416c197902c81170664240833b21ce1632043c08b010d06461618309064a10cc7e18532817f04c433b841f00ea04c432e81130506064c0c882f9017e06fc0e981cf03321bbc0ce8cfb03563b920dfc0bf032204c40898283037e04c40898283051202cc1a286b90dee04c40898283051202cc05f807500e2197436a86d305ce152c31484fb06f2042a0dfc07500e2107c10c82230582156c2cc8846832301d4038822700ea06641d4813104ca1bbc2e0891111f60be420f8191033b15b41114191883e1d94391822282ef267c059412f904a23ec09788e50ec9044e03a81310226193430080710326089c06981911e8e0dec0bb849d048a2f841534193816e01d20bbc1990de610342b882f91dca148c725411380e2107c10c8075033201f42c681130ae20be484688231289044e0cc858d0efa1bb42b8864b03ce40240f588c1118e232c2e585c702261bfc42182031b8617ea05fc2b100ea01c40df822680eb107c0c982230262098c05f8075111607ea03fc55909de144447e88a7094623dc94080b280eb01c420f8219026201fc10282830e46066405f855904e213bc32482630c9a064c0bb841902ea01d42888517090202e48cc92ff054e05540e0834505861bda03ac24702620664131864d0b2e007445888b5022622cc7e88b0b00ea10a425a819c83f7107c0fd427182620074158407f832602fc098801d00e2107c10c821d0446068c2ab819900fe17f4379902715ed064e0c982638262007420f83a4832704c430081990326193c00e841f098e08720c9c1a5032604c4141842501b60dd400e841f07e6091c1d2833b073a0d1429982c307a5071e3a28178832710640ba806f01120214098801d083e06640d286ef078608743c3805880cb019432b80d882fb13cc83084430a6201041a540bf8262007420f821d017e069207fc283072d02fe0cc80bf034603fc92e858c81ff03fc3e783f281ff04c40cc864d0c0202fc20f82c106d605dc0be80ff073a016454a817482fb091c098864d0c02068c0f38199083e064c1da8059109621241018b0b01d610a40be855082ef04c43268601207205da0c9c24704e20fca0bbc1310c9a180420f878b092e098c8cc82231ffa0c8205fc2bb00e304c410d8071034901d6098841f043a071c02c407187f604c40bb828300e21634326819300ea02fc2b6872307e604c432685970cba07cc22584b512b219dc8a18e0e80eb09fc038c177026201d41ff819900e21632084c10906810ffe19d919880eb01d41f943fd8676341203ac3fb0262) (ReplayFast.packedGroup 6 0x420c2c24f0d221b4c0768805030a14ca06dc0db033f107405f418b8c3618a4298418786fa103436b8283068904160828194828b05142994185800e078a01ed183007a05720bbc9070e6a05720b8c29b02e9058e0448161867207020abccfb19fe1d3c68341538bea073c3a78ecb07ca3b720a3c4b1020615320a2c00705d904e64838090823b1b9c32183a907de0662089c1b1036e08c2080c1191c1903f60dd85e901c71eac0d2404d809a00ac102865d067e0c8c19e830f000e0be405b88d301c6029a07dc96703cd03ae0d981be80af0a44403871e80a7014c6b880571cc9038e0718cff195a0a0461b40e3872647da069c2010bd2082c31a404d809a00aa04dc3f9044901ee3bb809a808f0bb414880470745013603d804d016e0dd2057c0af0183016c087409b8dda435c54b404d80f602dc003804c810f384c74682b71c6901ee003858f00f21afc1768291008e02a48a1804c80f31274023829e809b05440ad82ed0d7e0a7a005c3b90759001e7cb802b0016001c05b801c8017002c54180070d8e08e4015864d0d920aa400e80bf0cee06641e382f5236a069437781391da20ed48f68130808701ec0ba400780162a0c1208007015a089c04d8199034a010c03d92dc800f001c363804d00162a0c24e8079004a021c0c584490349021e03e822b013607c40cc80870852039437780bf08be225c45992150eee09cc0b789490405026e1ad8960810f0694326830b040a08e43e784b51152253418480850166264449c86d521b901f610d802a80f3002c541804d203e1b1c8ff832b0055010e03c82f907961bbc2ff807d0b96010a03ec07905f20f2c37780e32055019e0cc81f10dde103c030c199079209a404d4043851a219c3de40359dda1f64778400b801600961de8174801700d40128239009a061c0039141018201f44a681af0d8e034c005808700ce0a74075806106f20c241d7899f01660c0402140eb847201344a686c701a64504003890701d60ebc128408785f2061c11c804d129a148c04381af0d8e01340699141000e0184184817680cf009411c804d030e001c8a080c100fa25340d786c701a6002c0f7852101d6047c030806702ed03ae17c8087810e072c04bc5710de23b9203ec1f701aa0a6c18281ee804b00d4012800b0182450402686c7000e08e4030807d015a193c0c9902d044e07cc0d986130c6a147408f810f00ce4a14059407d860202b2030c2f900fa1bc42068d9c806b02dc0054025801602dc0058097067a0134047805b0682005411c82f9044e070c136874507da3ba2005c025018a036c005806102b9002e06d80c122820134363823905be0b4403089eb080a101c0758315006a193c328834b061203ec115844b001503ee02686c7000e03ea01ac9eb080e0c5418e8239009a03ac8a086c7000e0f74259803501f7034c957403593d6101c1a98405006a002c10d824c806b10a417783e3017e38bc11587eb03e2066401a845f0dde225c45985c10fb23adc71691b301f63c22012c02500c700740154025828a036c0609141009a1b1c003823900c618840f981f5077227ac012806708c208ac0c985e901070ebc0d2406381824504026800704720c14041806302021014094831b01fa06d2080c29b02c622a4005821114f1018e8a086c7000e04040318103049a0b447a981c68107036c0609141009a1b1c003823901060404031806702260a741d7822b032617a2089d141000e0c140894083a282001c060830501b601340418113828607ba041c29b02c60c6c454807b14f209aa030c13d2282001c06081a501b6055c041830503960134363823900c203ac972829b02f225343f588a881d704a494f818480c34504003804d0d8e08e4042805d00c20d2c328839d07ba06ac17e408381b60134363823903e60ee44f5808500ba0184041846106960ebc7ac822a819b15cc2b2823081831f3c0d240b184ee0a0c11540a3889205d202ac81510263db47c9842f048500d602a80b70069027615081c080ab365c17c8035806a363402a809d016236b416c80a7014600d46c68055016236b416c809d1b2e03046d787531b521ad414f80c586ea00aa058c09d0162365a04ec09d02b636a204ec0351b1a015416a8dad05a21d2c3aa8daf013a36aa058c74d0eae36bc0608daa8147015401a8d8d05a60b6c16b8d971b5a029c04e874d1b5d015601a8d8d00aa365c37182c7014501560588d5d00aa00d46c68153138e36a46d7874b073e36b2058c0351b1a0b241678d750147195c6d640559b5600d46c680a3138e01546d740a39b2e0b1c4208dac80ab054c3a78da8806b0a3c01a866500aa0abc15a8d971aea054c2ca819f1b5236ac3a78dae806b00d40518d97018236ac05380b105c61d5c6d640b1806a028c0608171051e028c01a80c1014e07bc3608709016236c411c86df075603140668d6b069e082418c9166819b0d6410480c78efe0662062c0b1006a368c1f48175070a459a058c0a3006a030405380b11b5a1af401a8709014603041718fe51aba35ac050903d10263e4c0b8837f0dbe359c11f80c7118502c601a80a30182365c147871d052217b47f2833306b635ac6d1817107d205841bf8d670566459c436837110ee0c32051c035014636ac88980b1018a36b2051c0b11b5a0a3c3aa8da902a6078c0518fe5018b)) (q (ReplayFast.packedGroup 6 0xf640364039857e002a018c01902ca002c01c803105f20e0a018c0390062059400582e3000e0b5c2dc86bb0496014417c833302ca3b3c1a385391dd500e601880dd02ca002c01c82e3000e0b5c2dc824b00a2116417c8eeb0fb23b9a01cc0310dce002c06280c905220be438e8209228205942808cfb1cda3b3c76f87650d6608ec01c885911ee215442b8f490b5e3ee4131848b08ae190c2f78ed9026e250a064c1650016140416d8e8305f239b47738edf0fb208ec01c88591dd6215c35b8fb920f2122c2cf8316818b00c4104914102ca002c294851d0d720eec17c8cfb018a3b3a018c6e702ca002c0b5871d0d6a006408682092282032438f817305f233ec6fc8ecf0eca00c447b8f49020e3b7c293851b018b05340628ec706d244d476c83730f1a115c3b381c4820f059476785010d6608ec42c885510ae16bc7dc82630916115c32185ef1db2013c4a140c984121c740b2800b0a020b6400385b9048a1b0c028845906b200f406482f91c9237e475687651dbe3bac2d280a111fe1abc1498107050a147c2fe8610821b00640b5816500160ccc0b6817305b2001c2dc91fd03161b0c02a8051023e0844116865d0c9e24840af8675025204320b9c16500160be4736416d82ca002c17c834282d7059400c814482cf0a0c1a441658cee00aa0b1c3e307c105761ae817482a70d940ba414d903e05d2055c0ab02e904de09b8174828f059c0ba4129a05a05d2092c27902e90456094817482070c1c0ba407380e605d207cc8a902e900860108174803f007c0ba40f78c5e05d206fc93102e900a61f18028816b02d40ba40db87c644ea062c20702e902f67178174813743740ba4093877205d2045cfbf02e901f61d6817480ef07dc0ba40678f9e05d2032c1f302e90156202817480a3101c0ba404f87e205d201ec31502e9009618d8174803302dc00540178032020c483400b818a002c20680bf004a002c0c0803d002e002c06d850102f606cc16a86f11d0e3af4706803104f6028420d840f00a900f60058017004a00f406d80bf0de205ec0d9850103023c747068e870e42000c20d8031031900f6206800a804b009400580db007a14cc35c83c0807b009400586b5078100de8198006804b00ac2798147002e036c327801d0aee14c435f815502861dcc31c863d000e0b548a580bf0fd6014420782150452008e7be8174802f069403e80db0016005c0cf802302ba00941528145088611841d787cf21ba00dc07b803d0b720b64202403d8e3e0f3446980a720ce27841c4906e806f0a940a2844308c20ebc86e8007079a0dfc469402381b6067c00b80230e3e001c2dc86c3080a0092011c19f00460a6c012402381b6002c00b819f028a110c38e82a508c20ebc32b8023027a19d400e864f0cc205343e790dd007a20140c290670dba04b40278065008200dc0c582c501ed019606d82a500160d2c0c580f702ee09f44a6404f8c9e165c7ac8ab1121e0efc0e683b9060a341201ec00b01b613cc0f6814702fa14c424c80728047039437891cb0091005e3f587e500160664376866101b600ac327803d004613cc3cb85310bb212bc35f801720f21c7c05e8006807b07bc34581448047002c06d802300ca157403b40238056007432787e90016198406d80230e3e001c0c5853109ee00f433a803f074100f606d815d0cea0aaa011c4430056007432787e90fca198406d82a50016195c011818b0a6205cc4d9921b006e00f40ae8675011500f690d803700561fa43308675074100de01e804f22ba103410a812c8047002c06d851b002e165c1a5804123060572005c0db033e0494152814508c2110c081800b000e0cec1dd83390a4e146c015865d003a008c0d28123002e16740498197020a03e41b68036804700ac10d819f024a002c00383bb020606dc011826d04ea026c0728edc804700ac00e800b067612043e7806702e9005e10389b2801700ac00580db03161b0c08181b7033e04940a2844308c20a94280865d0c9e007414185310436020c27b8177022a0574044831101ca25342f483bf02ca05ac6828017004604a432b905b042a041200bc7ed0c5e097a005c0db03161b0c081819f024a05142218461054a058c0e083d5010a023407281bb22be0eac0da83490bc6177c015864f0a62086c31884f7129a002c0ba8029002e0c7c0a9400b864e1dd4005816d0cae04b41b18228802f0a94011801701bd06ee1bb81b5850600aa081c19f01b600ac32782830206062c298863109e60c0c0c28376820700ac141801d033e036c09281450902001c19d83bb0672040c4028745030a419c1ed812d010a0854114806703630f0c0ba410381b6067c09281450a360ce4003802b0506193c89b844308c20a941a08289020604f431b80b307721b4c1e741ad843e01220d5c387046d04960aa80db0056197414181250a66062c0e083451f8617944ec4125805606ac0db812504da06640cf80bf003a080c1e2821b01b606cc177848106760ce40338175243603ec10a845f020a225c3bb8286824b00ac141801d0356036c0cf81b3036206b49028f951f8a06d4240831300ce45840ba8125042a486c0d241b58a6619c41a241b3800e0a520d8c0b307b63604184825c835f0a740ba41ad86160cec29983450dae3f0a0d5c02b033e036c1418143068206140e083db000e) (ReplayFast.packedGroup 6 0x148e14045800a4742021c005225d01060028a4a807f00143964039800a2eca018c005027500b60028222803f00145da4019800a2c6200bc56d001d004e01e80f6802300141fb400f800a09fa005cef907ca3c42002c017033e004c0b2800b000a0be405b8157028a0a942218461001e15c41f681b7036a451c04a80cd0cc6103c327820f010617a41d982c3003e043a007c165000a002c05b82f91dd2003c31c8e25017e09b400880ca801f002c05b816505f2001400c800f036d00660cf8165002e002c05b814508c20a9422182f9000a3ba40419147017e09b4207808a8023103c06f400f8026059404b800a800b00ac00c864f226e003c018800b000a15c401f8017033e001c00886df016e004c4694005800a00c4009816503820cec01640058062004c0b281610062003c00c824f0d22193c89b800b0ae200fc02584990f1a067c89b864f001e00c40058571007e001c0058571002e004c0b2819106da066400286ed020200e201fc017033e004c0b2800b0a661b0c298836703fa18c408d811902c608d400282d500a100c600c8017002605940058031007e010400886dd05f206640b380b7169500c600c8745226e005c0098165001600c42cb86010fce241c021833b0a660ddc402404381ea010a018c019049e10dc3a29137002e067c0098165001600c4299818b08c220141d786dd02ce010e0ee8675027100c60078019049e10dc3a2864f226e005c0cf800703260d2c008832d0db6288c3f180430062005c0b2800b05f202dc1c640438402034c27b8408801f006412786910c9e005c0b2800b228e085c34c80430182016c04884f70a620cec3c6800e8087002c00c8699002e451c17c8211041e093c3a2819f0086001c0c9802d0022165c36e82fc8087005c0cf801302ca14cc11a818905aa010a016c019049e005c0cf8007005a0042021c165002602f41f3809c805b004c0b2819307bd003e00b800b228e085c06080af00b60ba4007871f0cb2041200cc019005a0594327801709e614c40cf857700821a24240871d00160d042b8817d0122074c0cc82f900f6400a016c02d0c9e059400b84f30a62067c003800b016e0f5a016c64f002e15dc00c868902ca13cc2988041033e00b42a48007226e004c02287eb04aa116c0748042808b193c0b2801709e614c40cf8577088601040c9868908c2002c12b8083008a05c401088c50c5600c60ee8030808b0674085402d833e1184221913702ca07b43b9801f0fd601ca00cc019033e059400b864f09e614c40038013008a234a00bc19f002605940058019002e0be40168235000e0eec4699067008b27848a5402d80160be400c801302ca025c015864f002e067c0098165050600b400382e305d616e41bb9055060500b60158283002e00640cf80d501ba004c0b2800b005a019409a854902ce02ec18980830089019600c8017005a00ac141864f0cba004c0b2834114461d143a187e30fce1b7c36e8377008614740698030808b197c075873f1f3d005e02281650032004c0bc852b033e002c17c823502ae4504230844301ba019433a8017011d0196056800a808b00ac0b28019002605e4295800b05f208d410b863b24fe0fb40658e24808704b40ed88d28073004c0b2800b0ae21bb47184031844e002a009c031001600e40d2840d042a00ac14187ab044e06e422680131f86468c36b8624802700e401882150016089c0d280ab1f2a006420b8043000e004a021c043007200c4015816506a208540d2800b044e02ac00c818704960a4406d90b4808700c40d28039042a002c206802b044e11340dc864f0f560a0c8a081650402084c73c89d90c62468c1cd852e8073010c01c800b05f200c41d486e702ca10340cc827703aa00ac13283fd00c209a42409215068a244414481f9012a03cc097404383b600c201cc039042e00aa01cc00b016e0594018800b045a075420683fd20b6077c0cc865d03b6074417c841b04120f440f5811d0efa12046848039030e157a01cce9b1b42342413392851ce900c61de800b006215c42b2816500ea002c01c80450086059403680650b5a27d400380b70775019603b800b00ca042c0068045226e010c01885710ae61fac024828302b901b60d280670fd60152022c0310086002c2b88165036e0fb48a380bd0349010e01c800b006215c42b2857302ca140411e81af02e2010c0368045036e0fb408780c1228e003418481130506085c1a286b90676020c08289730811011601c8043008a01b60b2800705b214ca022c6d30086002c05b8fc305d9010e01c8171035e08f400580310ae2059406e82d305b60b5c17c80450da61d04633902306820a2407580430fce444c92780b10bd1010e01c800b006215c40b280430211011600582f90ae215942b981650a0206dc038813107da044c08791470cba0a0c184821701fa0922021c043028e05a40ca403980620114036803901520e7c00583d9005d01b6022839f001615c40b28533067644ac15f800b05e60594176817f023e049c278812a808b002c2b88165008a01b415f81ee808b002c0b280c5057e0a44022851901c20484052865a818b0594005857100db16d40db841d012900c60b2800b00620bcc01c8cfd19f601b446780ef01b20114296865502a6196a036c031007205941cf81ff015200c400581650072))) (q (q (ReplayFast.packedGroup 6 0x1b9c00080150752466419586010c9a3d1c24086b9000e01340b7835500ea01ec10e8079052225247e080b901da22d419b80810a2900160018001002a107439282f102f600bc77a835f00560cac13440038006000401b82210002005400282bd01ca00d2002c2bd0002000c002805f006e00ac00a8e8d1e4e352c358834d0412004c6e282671d4600341c4838f00160042006c65d04b247dc12d800d0d0a064a009c13f0296021a008c04d002a00f40d2836d00ce0ec4051804b0042095c07c80130046040c073913320cd001601b80b70009000e0018015000206643be86ef00be3c9a001c01503d646640154001817e011c001855500021b040218077000e0b7c32b806d004a1c7400a81990efe08241a986ef05ee3b847578ec90eca00ac0d283e911f2466410283b1116643440484003800201dc16f806d000e0b8c0128015033200ac3be877b0dde46641e4879100063b92000c07700221cdc00b80e50d7e00fc387804d057a01b401280150002015c03c8e6f1dca02c41a68081035a09b4104840f1e8e0ec410a4001802e1afc01f870f00ee0044386804d057a01b40128065008a02dc00c8001069a007a000ce651bc200040a18e18803f02dc39b86b1003e009c6e7854f05c9009e09f8fa91ac2099c6f3401f856e01640508771027e3ea4029401980ee005c05b80450d7e00fc387804d057a01b40128e871d7a383401386b1003d005e015802500da00548cc80170aaa018c01c85670ab2059c1448218802f02fc17b8677002e0af4036802500ee005477282d5008a006200bc2bd004a1c7400a800f008e005c32382f900921d92008c025018e00ec35f80430022011403b82d500da00940cc877b00aa005c3778ec51d1e007c70a405580ee1afc021804d0dde3c7a01dc01105de009400a803b001e011c2b690750c8e012201dc03b017d006600c8e87018600c201dc06d00b600ec00785670ab215a402a82c080b7056c008403ba45a0044022807705aa0094199803b00863c647458ec11c221abc00f403b866601dc02282d500da1a8c01882a302aa0702018cebd1c1a3a1c00fc0a100b10046036802500ee1c7400a801105b6025435186bf018e0824018803b057a016c00182f71dc9000e034801f05ee37ec0018ee080d30bdc6fd85091dc1016e016805b0c8e38343ae8e871a7e3c546a180590faa23ec282809f0c3100ee0238269233242bc0564031802a0194012806d002201dc16d80950d461afc01d800f0062238c47d82f920e900c60078647008e1554018404991fe3e04018403b8aaa031c03b82db0e3a0af43ae88f511fe22e47c0804905ee018c01d40499bf63bbc73789bb056e389a01dc555005a0f248cc8049225219bc19a85bf154607e200cc41b069a00b46f08e870a123a12008c71f00da02fc008801900760bdc11a403b808e052200cc04702a1004638f8077017e011c06880d701161c74240804d0d7e201c00880b1007e0c2c385840f003200ea00fc56f003e466401c80638efa066202dc5670ad2020402ac0ab009100ee00782c10c8e01fa018c19904d219a48cc8048804b003c03680e5002a01dc1d48025006208240d28199042a4854377890b1de2247416a80510146008a018c3330451009601280770e3a00541d481990076485437789111de223ec16f87650282159c046402580ca0054034802b0cba009430481990dde35440d281a904b5009603b819904520854377838f07123bc47898efb05aa0f940114019810a02344a68093022a015401281aa802b1ddc1d480150dce06642e0890b123a069402883a90eee005401d86b71ef20ec4015801d0429005600a8777075200ec03140158eee0ea40cc86ef0b82242c48e8229042a0d5c015801500320e3c02881a50762008c0098673055a419a00cc695034a01440514015802a066410a822906c2038c1ab877707521bbc2e089130a3e244447d890b123a069400c88d305de014405183b1074e1cdc0d085e50ec61fd42aa802d00621cbc05940518f8e103c016872309d900660cc86ef042a08a48a0835701c60e441c7806b0c5618b468983991a5d005600c801503b6038c10a403b85f202d200cc3a903c208a410a835700de1ddc0cc86ef0b82244448988650a3e00ac300828300a206943398ffd003100568a0801503b60854114835700de1ddc1d481990dde1704485891112262474432851f034a006439186470fb600ec3e386bd0146016a01dcd4b1df2241c1f581b1011202640ac8a2480331bbc016803105ee17fc1458253022200640d181c8802b076c04b803b011e005404e40b58332003c37785c10e4615b481b40978b8602dc04b4033808e02fa001c0170a1200cc2438f83000502ae1448166808f06641e386ef015600ac17d8017008e488444b8899116623ec94d87650eee1dfc3be872304123d1c01c40b18d7e1c3402181a6815f1df40f540ab802e080c0cc839500bf1c8c0074047808e017c10a8227081e02ac0d2405f808e00ac10b81db03aa106c07d805f0411011e01582fb016e46d2002c005008d01e600280788153001413040a5800a127204ec0052285025e00282a6812b001414f4091800a0ac2045c00503350206002808080f700143524077800a4b1a03ac005087901ce00280b480e3001494c406d800a47b2032c00523c9016e00291bc80a3) (ReplayFast.packedGroup 4 0xcc05f800503ce00ac00e82030836068c104800b086207ec3e08bcd0f3a0662005c0bf000a079c20780010762066407d82470702063a004c0bf006600fc387869b00ca00ac00281e7003a080c20d840f041201f401e8247033203949084005817e00ac023821a8007003c2b3856d0aaa1a5c27c822f022e010c07680ce80030004002802d0e4600a4104800300160bbc37380f1034a06641d8877f243e1cdc48888fb0ebd00169168001817e103c05f80470016000c237840d040a0a0c90281a5000a4504000801500ce00340088013048a0d4c00482d1250a061c02e8114802710347ca80470026075410a820d076206c43698743011203fa009c36d003a0492008cf95240a069435c80070152020c7bc804103c6026c027836c801b002c2378005002a46647a3800700220852005c02b011600140018001002a1974005800d0b2e466419586010c9a1ae4003804d009601d4052829100f604cc0d28fc101da0cdc20781af00e6019c091400d80be0664000801501ca02bc77a400b8332000400a802d0e46002c104877f01ca3bd2005c199001a002c0d2400d8666000401687230c8e066400280030dce00541d483c904d201842f885c112163d2448e85ab00a21f6c13187c311123db443b823b23823a4c1a98efc801700b439180050006)) (q (ReplayFast.packedGroup 3 0x2fc001802b000a15b42b382830ab210740048007072e0b02004c001012a1ad40534003801e00ac002856d003a00042ac8149029e002427f80a70d6a01c400182c0801302fc17b800f017e00ac002856d0ace00041418559083a1c8c6cf8ed303060f14003839704650016000800f017e0014391802b2366117486c80b7003a1b2a002c0bf00ca00ac0028043100a1af435f86b50012011c1b54009805646640f580ab001e130c0cc4005817e00ac00286a30d821af435f86b5233200040ca81eb02de002420d800b07ea029a005c0bf008e107416a82e1057a00c2004c0bf001e011c1b5820503d20b02002c00903ca) (q (ReplayFast.packedGroup 2 0x142b680010aaa107400e80030012002c176800704060f1400d400b801e00ac002856d0ace15642aa815502860b0407f82970d720b9c37b4009801e00ac002856d0ace15642aa800902aa0b0405880fe8013003c00285670ada15540158009027a002c058838b234602aa005c00f000a15641604009801e) (ReplayFast.packedGroup 0 0x780bf0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28914 : (runProg 6 (evenMask 217) (s28914,get4 s28914 0) p28914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h23 h30 h56 h62 h64 h78 h80 h84 h87 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R (R Z4816 u23 23) u87 87),Z724,Z724⟩,⟨(R Z1514 u94 94),(R Z5714 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2269 107),Z6980,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z163,Z3575,Z163,Z163⟩,⟨(R u20 Z1005 20),Z5004,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1731,Z6130,Z1731,Z1731⟩,⟨(R u49 Z2499 49),Z7451,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z331,Z3833,Z331,Z331⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5172 u78 78),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1943,Z6476,Z1943,Z1943⟩,⟨Z2681,Z7750,Z2681,Z2681⟩⟩,⟨⟨Z483,(R Z4357 u124 124),Z483,Z483⟩,⟨Z1383,(R (R Z5522 u23 23) u87 87),Z1383,Z1383⟩,⟨Z2086,Z6794,Z2086,Z2086⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z821 80),Z4869,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5879,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u109 Z2317 109),Z7104,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1089 u87 87),(R Z5062 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1782,Z6218,Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z7552,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3878,Z360,Z360⟩,⟨Z1292,Z5235,Z1292,Z1292⟩,⟨Z1981,Z6550,Z1981,Z1981⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7835,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z512,(R (R Z4404 u23 23) u87 87),Z512,Z512⟩,⟨Z1409,(R (R Z5542 u23 23) u87 87),Z1409,Z1409⟩,⟨Z2170,Z6827,Z2170,Z2170⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,Z4925,Z883,Z883⟩,⟨Z1604,Z5998,Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z7200,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨(R u30 Z1106 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1856,Z6336,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z7620,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,⟨Z1317,(R (R Z5422 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2018,Z6654,Z2018,Z2018⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z579,Z4552,Z579,Z579⟩,⟨(R u20 Z1428 20),(R (R Z5576 u23 23) u87 87),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u43 Z2213 43),Z6871,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u87 87),(R (R Z4970 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1656,Z6058,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7413,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3760,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1137,(R Z5132 u78 78),Z1137,Z1137⟩,⟨Z1884,Z6406,Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z7668,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,Z5482,Z1348,Z1348⟩,⟨(R u56 Z2057 56),Z6726,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z611,(R Z4753 u78 78),Z611,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),Z5638,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2237 107),Z6941,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z749 u16 16),(R (R (R Z4823 u23 23) u87 87) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1518,Z5761,Z1518,Z1518⟩,⟨(R u107 Z2275 107),Z7016,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z180,Z3601,Z180,Z180⟩,⟨(R u20 Z1009 20),Z5013,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1755,Z6158,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z7475,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z344,Z3858,Z344,Z344⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5208 u23 23) u87 87),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1956,Z6486,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7763,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,(R (R Z4373 u23 23) u87 87),Z489,Z489⟩,⟨Z1388,(R (R Z5526 u23 23) u87 87),Z1388,Z1388⟩,⟨(R Z2096 u120 120),Z6803,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3401,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 (R Z825 u78 78) 80),(R Z4908 u78 78),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1572,Z5956,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z7114,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u87 87),(R Z5089 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1815 107),Z6298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z7568,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z369,Z3883,Z369,Z369⟩,⟨Z1301,Z5252,Z1301,Z1301⟩,⟨Z1987,Z6562,Z1987,Z1987⟩,Z2770⟩,⟨⟨(R u43 Z530 43),Z4448,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1413,(R (R Z5546 u23 23) u87 87),Z1413,Z1413⟩,⟨Z2177,Z6842,Z2177,Z2177⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R (R Z4952 u23 23) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1611,Z6010,Z1611,Z1611⟩,⟨(R u45 Z2338 45),Z7232,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z270,Z3713,Z270,Z270⟩,⟨(R u30 Z1112 30),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1862,Z6354,Z1862,Z1862⟩,⟨Z2575,Z7638,Z2575,Z2575⟩⟩,⟨⟨(R u80 Z390 80),Z4061,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1322,(R (R (R Z5428 u23 23) u87 87) u124 124),Z1322,Z1322⟩,⟨Z2041,Z6666,Z2041,Z2041⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z590 u16 16),Z4600,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1432,Z5587,Z1432,Z1432⟩,⟨(R u43 Z2223 43),Z6876,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z993 20),(R (R Z4978 u23 23) u87 87),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u128 Z1660 128),Z6074,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2457 u16 16),Z7420,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z299 u78 78),Z3764,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1145 u94 94),(R Z5143 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1888,Z6426,Z1888,Z1888⟩,⟨(R u56 Z2633 56),Z7675,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4140 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u94 94),(R Z5507 u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u56 Z2063 56),Z6742,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u45 Z625 45),(R Z4759 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1471 30),Z5655,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2241 107),Z6959,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z758 80),Z4840,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u30 Z1525 30),Z5789,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2301 45),Z7024,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z189,Z3609,Z189,Z189⟩,⟨(R Z1063 u23 23),Z5023,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1770,Z6182,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z7481,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3862,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1278,(R (R Z5222 u23 23) u87 87),Z1278,Z1278⟩,⟨Z1964,Z6510,Z1964,Z1964⟩,⟨(R u113 Z2718 113),Z7808,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z501,(R (R Z4380 u23 23) u87 87),Z501,Z501⟩,⟨Z1394,(R (R Z5532 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2102,Z6812,Z2102,Z2102⟩,(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4913 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1582,Z5972,Z1582,Z1582⟩,⟨(R u109 Z2326 109),Z7158,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,(R Z5096 u78 78),Z1098,Z1098⟩,⟨(R u107 Z1828 107),Z6306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z7574,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3926,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1306,Z5259,Z1306,Z1306⟩,⟨Z1991,Z6614,Z1991,Z1991⟩,(R Z2783 u120 120)⟩,⟨⟨(R u107 Z548 107),Z4480,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u20 Z1418 20),(R (R (R Z5556 u23 23) u87 87) u124 124),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2199,Z6846,Z2199,Z2199⟩,Z3056⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z934,Z4960,Z934,Z934⟩,⟨(R Z1622 u87 87),Z6022,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2360 109),Z7255,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z276,Z3733,Z276,Z276⟩,⟨Z1122,(R Z5118 u78 78),Z1122,Z1122⟩,⟨Z1867,Z6374,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z7647,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z394 80),Z4072,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨Z2047,Z6682,Z2047,Z2047⟩,(R u56 Z2847 56)⟩,⟨⟨(R u80 Z597 80),Z4676,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1442,Z5599,Z1442,Z1442⟩,⟨(R u107 Z2227 107),Z6902,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z146,Z3524,Z146,Z146⟩,⟨(R u20 Z997 20),(R Z4988 u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6090,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7430,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z307,Z3774,Z307,Z307⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5151 u78 78),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u45 Z1905 45),Z6442,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7680,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z460,(R Z4145 u78 78),Z460,Z460⟩,⟨Z1360,(R (R Z5512 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u56 Z2068 56),Z6780,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z659 109),(R (R Z4770 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1503,(R Z5669 u124 124),Z1503,Z1503⟩,⟨(R u43 Z2245 43),Z6967,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z811 80),Z4854,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R Z5808 u124 124),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u45 Z2312 45),Z7077,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3617,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1068 u23 23),(R Z5058 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1775,Z6202,Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z7507,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨Z1284,(R (R Z5227 u23 23) u87 87),Z1284,Z1284⟩,⟨Z1969,Z6526,Z1969,Z1969⟩,⟨(R u113 Z2726 113),Z7820,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4388 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1400,(R (R Z5536 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6822,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4918 u78 78) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1594 u23 23),Z5984,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2330 45),Z7170,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3680,Z247,Z247⟩,⟨Z1102,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1102,Z1102⟩,⟨Z1840,Z6326,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z7612,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z382,(R (R Z3996 u23 23) u87 87),Z382,Z382⟩,⟨Z1311,(R (R Z5418 u23 23) u87 87),Z1311,Z1311⟩,⟨Z1995,Z6634,Z1995,Z1995⟩,(R u56 Z2795 56)⟩,⟨⟨(R u107 Z557 107),Z4512,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1423,(R (R Z5566 u23 23) u87 87),Z1423,Z1423⟩,⟨Z2204,Z6863,Z2204,Z2204⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4966 u23 23) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u30 Z1627 30),Z6046,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7401,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z286,Z3739,Z286,Z286⟩,⟨Z1128,(R (R Z5124 u78 78) u124 124),Z1128,Z1128⟩,⟨Z1876,Z6390,Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z7661,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z4088,Z398,Z398⟩,⟨Z1341,(R Z5451 u124 124),Z1341,Z1341⟩,⟨(R u56 Z2052 56),Z6713,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u56 Z2856 56)⟩,⟨⟨Z607,Z4736,Z607,Z607⟩,⟨(R (R Z1461 u84 84) u124 124),Z5609,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2232 107),Z6933,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3559,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1001 20),Z4996,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6114,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2491 49),Z7442,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3828,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z5162 u78 78) u124 124),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u109 Z1930 109),Z6466,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7723,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z475,(R Z4188 u78 78),Z475,Z475⟩,⟨Z1365,(R (R Z5516 u23 23) u87 87),Z1365,Z1365⟩,⟨Z2079,Z6788,Z2079,Z2079⟩,(R u62 Z2952 62)⟩,⟨⟨(R Z665 u78 78),Z4812,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1507,Z5708,Z1507,Z1507⟩,⟨(R u43 Z2249 43),Z6976,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),(R (R Z4817 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1515 u94 94),Z5717,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2270 107),Z6994,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z172,Z3578,Z172,Z172⟩,⟨(R u20 Z1006 20),Z5006,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1742,Z6132,Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z7468,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3842,Z333,Z333⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5173 u78 78),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1949,Z6478,Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z7754,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z484,(R Z4359 u124 124),Z484,Z484⟩,⟨Z1384,(R (R Z5523 u23 23) u87 87),Z1384,Z1384⟩,⟨Z2088,Z6796,Z2088,Z2088⟩,(R u62 Z2963 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3394,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z822 80),Z4870,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u62 (R u30 Z1538 30) 62),Z5907,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u109 Z2319 109),Z7108,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1090 u87 87),(R Z5063 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1784,Z6222,Z1784,Z1784⟩,⟨Z2522,Z7557,Z2522,Z2522⟩⟩,⟨⟨Z363,Z3880,Z363,Z363⟩,⟨Z1293,(R Z5244 u124 124),Z1293,Z1293⟩,⟨Z1982,Z6552,Z1982,Z1982⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7837,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4412 u23 23) u87 87) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R (R Z5543 u23 23) u87 87),Z1410,Z1410⟩,⟨Z2173,Z6829,Z2173,Z2173⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z4926,Z908,Z908⟩,⟨Z1605,Z6002,Z1605,Z1605⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7203,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z267,Z3708,Z267,Z267⟩,⟨Z1107,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1107,Z1107⟩,⟨Z1858,Z6338,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z7623,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u80 Z387 80),Z4020,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u30 Z1318 30),(R (R Z5423 u23 23) u87 87),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2020,Z6655,Z2020,Z2020⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R Z586 u16 16),Z4556,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1429,(R (R (R Z5578 u23 23) u87 87) u124 124),Z1429,Z1429⟩,⟨(R u43 Z2214 43),Z6872,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z990 20),(R (R Z4973 u23 23) u87 87),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u80 Z1657 80),Z6062,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7417,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z296,Z3761,Z296,Z296⟩,⟨Z1140,(R Z5138 u78 78),Z1140,Z1140⟩,⟨Z1885,Z6410,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7669,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,(R Z4130 u78 78),Z429,Z429⟩,⟨Z1349,(R Z5485 u124 124),Z1349,Z1349⟩,⟨Z2058,Z6727,Z2058,Z2058⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z615,(R (R (R Z4754 u23 23) u78 78) u87 87),Z615,Z615⟩,⟨Z1466,(R Z5644 u124 124),Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z6942,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z751 80),(R (R Z4825 u23 23) u87 87),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u30 Z1521 30),Z5763,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2277 107),Z7018,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z182,Z3602,Z182,Z182⟩,⟨(R u20 Z1014 20),Z5014,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1756,Z6162,Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z7476,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3859,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨Z1959,Z6494,Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7797,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z495,(R (R Z4376 u23 23) u87 87),Z495,Z495⟩,⟨Z1389,(R (R Z5527 u23 23) u87 87),Z1389,Z1389⟩,⟨(R Z2098 u120 120),Z6806,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 (R Z826 u78 78) 80),(R Z4909 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1576,Z5958,Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z7131,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R Z5090 u78 78),Z1095,Z1095⟩,⟨(R u107 Z1818 107),Z6300,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z7571,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z372,Z3884,Z372,Z372⟩,⟨Z1302,Z5253,Z1302,Z1302⟩,⟨Z1988,Z6602,Z1988,Z1988⟩,Z2779⟩,⟨⟨(R u43 Z531 43),Z4452,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1414,(R (R (R Z5548 u23 23) u87 87) u124 124),Z1414,Z1414⟩,⟨Z2178,Z6843,Z2178,Z2178⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),Z4953,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1614,Z6012,Z1614,Z1614⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7233,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z271,Z3715,Z271,Z271⟩,⟨(R u30 Z1113 30),(R Z5115 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1863,Z6358,Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z7640,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z391,Z4062,Z391,Z391⟩,⟨(R u30 Z1324 30),(R (R Z5430 u23 23) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2043,Z6674,Z2043,Z2043⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z591 u16 16),Z4620,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1433 20),Z5593,(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u43 Z2224 43),Z6889,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z994 20),Z4981,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6078,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7424,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨(R Z1146 u94 94),(R (R Z5145 u78 78) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1889,Z6430,Z1889,Z1889⟩,⟨(R u56 Z2639 56),Z7676,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4142 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1356 u94 94),(R (R Z5509 u23 23) u87 87),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2064,Z6754,Z2064,Z2064⟩,(R u49 Z2911 49)⟩,⟨⟨(R u45 Z627 45),(R Z4760 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1473 30),Z5657,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨Z2242,Z6964,Z2242,Z2242⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,Z4849,Z776,Z776⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5790,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 Z2309 45),Z7027,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3613,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1064 u23 23),Z5042,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1771,Z6186,Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z7484,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3863,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1279,(R (R Z5223 u23 23) u87 87),Z1279,Z1279⟩,⟨Z1965,Z6514,Z1965,Z1965⟩,⟨(R u113 Z2719 113),Z7810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,(R (R Z4382 u23 23) u87 87),Z505,Z505⟩,⟨Z1395,(R (R Z5533 u23 23) u87 87),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6813,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,Z5974,Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z7160,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,(R (R Z5099 u78 78) u124 124),Z1099,Z1099⟩,⟨(R u107 Z1830 107),Z6310,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),Z7575,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3976,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1307,(R Z5265 u124 124),Z1307,Z1307⟩,⟨Z1992,Z6618,Z1992,Z1992⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u107 Z551 107),Z4484,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,(R (R Z5560 u23 23) u87 87),Z1419,Z1419⟩,⟨Z2201,Z6856,Z2201,Z2201⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z4961,Z936,Z936⟩,⟨(R Z1623 u87 87),Z6034,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2381 u78 78) u126 126),Z7276,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨Z1124,(R Z5119 u78 78),Z1124,Z1124⟩,⟨Z1873,Z6378,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z7648,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z395,Z4076,Z395,Z395⟩,⟨Z1335,(R Z5440 u124 124),Z1335,Z1335⟩,⟨Z2048,Z6690,Z2048,Z2048⟩,(R u56 Z2850 56)⟩,⟨⟨(R u80 Z602 80),(R Z4684 u124 124),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1445,Z5600,Z1445,Z1445⟩,⟨(R u107 Z2228 107),Z6904,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z150,Z3525,Z150,Z150⟩,⟨(R u20 Z998 20),Z4992,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6094,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u128 Z2478 128),Z7431,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z309,Z3823,Z309,Z309⟩,⟨(R u56 Z1217 56),(R (R Z5154 u78 78) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z1918 109),Z6450,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u20 Z2648 20),Z7682,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z466,(R Z4148 u78 78),Z466,Z466⟩,⟨Z1361,(R (R Z5513 u23 23) u87 87),Z1361,Z1361⟩,⟨(R u56 Z2069 56),Z6781,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z660 109),Z4773,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1504,(R Z5677 u124 124),Z1504,Z1504⟩,⟨(R u43 Z2246 43),Z6969,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z812 80),(R Z4856 u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5818,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2314 109),Z7095,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3620,Z194,Z194⟩,⟨Z1076,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1076,Z1076⟩,⟨Z1777,Z6206,Z1777,Z1777⟩,⟨(R u113 Z2517 113),Z7510,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z356,Z3873,Z356,Z356⟩,⟨Z1286,(R (R Z5229 u23 23) u87 87),Z1286,Z1286⟩,⟨Z1975,Z6538,Z1975,Z1975⟩,⟨Z2731,Z7825,Z2731,Z2731⟩⟩,⟨⟨Z509,(R (R Z4392 u23 23) u87 87),Z509,Z509⟩,⟨Z1401,(R (R Z5537 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6823,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3002 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1599,Z5986,Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z7190,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z258,Z3683,Z258,Z258⟩,⟨(R u30 Z1103 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1849,Z6330,Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z7613,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z383,Z4000,Z383,Z383⟩,⟨(R u30 Z1312 30),(R (R Z5419 u23 23) u87 87),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2006,Z6638,Z2006,Z2006⟩,Z2827⟩,⟨⟨(R u107 Z558 107),Z4516,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1425,(R (R (R Z5569 u23 23) u87 87) u124 124),Z1425,Z1425⟩,⟨Z2205,Z6867,Z2205,Z2205⟩,Z3076⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4967 u23 23) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1630,Z6050,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7406,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1131,(R Z5127 u78 78),Z1131,Z1131⟩,⟨Z1877,Z6394,Z1877,Z1877⟩,⟨(R u113 Z2612 113),Z7662,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z399 80),Z4092,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1342,Z5459,Z1342,Z1342⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,(R u56 Z2859 56)⟩,⟨⟨(R u80 Z608 80),(R (R Z4737 u23 23) u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1462 u124 124),Z5611,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2233 107),Z6934,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨⟨Z159,Z3560,Z159,Z159⟩,⟨(R u20 Z1002 20),(R Z4999 u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6118,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),Z7448,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3829,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u56 Z1221 56),(R Z5165 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z1931 109),Z6470,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7725,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z477,(R (R Z4200 u23 23) u87 87),Z477,Z477⟩,⟨Z1371,(R (R (R Z5518 u23 23) u87 87) u124 124),Z1371,Z1371⟩,⟨Z2080,Z6789,Z2080,Z2080⟩,(R u62 Z2957 62)⟩,⟨⟨(R u30 Z677 30),(R (R Z4813 u23 23) u87 87),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1509,Z5709,Z1509,Z1509⟩,⟨(R u43 Z2250 43),Z6977,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3322,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),(R (R Z4820 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1516 u94 94),Z5725,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),Z6995,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z174,Z3581,Z174,Z174⟩,⟨(R u20 Z1007 20),Z5007,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1746,Z6150,Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z7469,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3847,Z335,Z335⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5184 u78 78) u124 124),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1950,Z6480,Z1950,Z1950⟩,⟨(R u49 Z2693 49),Z7755,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z485,(R (R Z4370 u23 23) u87 87),Z485,Z485⟩,⟨Z1385,(R (R Z5524 u23 23) u87 87),Z1385,Z1385⟩,⟨Z2090,Z6800,Z2090,Z2090⟩,(R u62 Z2965 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 Z823 80),Z4876,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5911,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u109 Z2320 109),Z7112,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1091 u87 87),(R (R Z5070 u78 78) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1789 43),Z6226,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z7558,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,Z3881,Z365,Z365⟩,⟨Z1296,Z5246,Z1296,Z1296⟩,⟨Z1985,Z6554,Z1985,Z1985⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7843,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4420 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1411,(R (R Z5544 u23 23) u87 87),Z1411,Z1411⟩,⟨Z2175,Z6833,Z2175,Z2175⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z4934 u124 124),Z926,Z926⟩,⟨Z1608,Z6006,Z1608,Z1608⟩,⟨(R u45 Z2336 45),Z7215,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z268,Z3710,Z268,Z268⟩,⟨(R u30 Z1109 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1859,Z6342,Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z7624,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 Z388 80),Z4048,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u30 Z1319 30),(R (R Z5425 u23 23) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2021,Z6658,Z2021,Z2021⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R Z587 u16 16),Z4568,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u20 Z1430 20),(R (R Z5580 u23 23) u87 87),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u43 Z2216 43),Z6874,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z991 20),(R (R Z4974 u23 23) u87 87),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u128 Z1658 128),Z6070,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2435,Z7418,Z2435,Z2435⟩⟩,⟨⟨(R Z297 u78 78),Z3762,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1142 u94 94),(R Z5140 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1886,Z6418,Z1886,Z1886⟩,⟨Z2626,Z7673,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5494,Z1353,Z1353⟩,⟨(R u56 Z2059 56),Z6736,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z618,(R Z4755 u78 78),Z618,Z618⟩,⟨(R u30 Z1467 30),Z5653,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2239 107),Z6944,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z752 80),Z4833,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u30 Z1522 30),Z5769,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2299 45),Z7022,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z185,Z3603,Z185,Z185⟩,⟨(R u20 Z1015 20),(R Z5018 u124 124),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1768,Z6174,Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z7479,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z348,Z3860,Z348,Z348⟩,⟨Z1275,(R Z5219 u124 124),Z1275,Z1275⟩,⟨Z1961,Z6502,Z1961,Z1961⟩,⟨(R u113 Z2713 113),Z7798,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4377 u23 23) u87 87),Z499,Z499⟩,⟨Z1390,(R (R (R Z5529 u23 23) u87 87) u124 124),Z1390,Z1390⟩,⟨(R Z2100 u120 120),Z6808,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 (R Z827 u78 78) 80),(R Z4910 u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1578,Z5962,Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z7133,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3654,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1096,(R Z5093 u78 78),Z1096,Z1096⟩,⟨(R u107 Z1819 107),Z6302,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z7572,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3885,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1304,(R Z5255 u124 124),Z1304,Z1304⟩,⟨Z1989,Z6606,Z1989,Z1989⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u107 Z542 107),(R Z4460 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1416,(R (R Z5550 u23 23) u87 87),Z1416,Z1416⟩,⟨Z2195,Z6844,Z2195,Z2195⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),Z4954,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1617,Z6014,Z1617,Z1617⟩,⟨(R u109 Z2356 109),Z7234,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z272,Z3716,Z272,Z272⟩,⟨Z1114,(R Z5116 u78 78),Z1114,Z1114⟩,⟨Z1864,Z6362,Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z7644,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z392,Z4063,Z392,Z392⟩,⟨(R u30 Z1325 30),Z5432,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2044,Z6676,Z2044,Z2044⟩,(R u56 Z2844 56)⟩,⟨⟨Z593,Z4628,Z593,Z593⟩,⟨Z1436,(R Z5595 u124 124),Z1436,Z1436⟩,⟨(R u43 Z2225 43),Z6895,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,⟨(R u20 Z995 20),Z4983,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u80 Z1668 80),Z6082,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7428,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z302,Z3769,Z302,Z302⟩,⟨(R Z1147 u94 94),(R Z5149 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1890,Z6434,Z1890,Z1890⟩,⟨(R u56 Z2645 56),Z7678,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z455,(R Z4143 u78 78),Z455,Z455⟩,⟨(R Z1358 u94 94),(R (R Z5510 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u56 Z2065 56),Z6758,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2916⟩,⟨⟨(R u45 Z634 45),(R Z4763 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1474 30),Z5658,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2243 43),Z6965,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z809 80),Z4850,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u30 Z1527 30),Z5791,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2310 45),Z7028,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3614,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1065 u23 23),(R Z5044 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1772,Z6190,Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z7496,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3864,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1281,(R (R Z5224 u23 23) u87 87),Z1281,Z1281⟩,⟨Z1966,Z6518,Z1966,Z1966⟩,⟨(R u113 Z2720 113),Z7818,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4384 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R (R Z5534 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6814,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1588,Z5978,Z1588,Z1588⟩,⟨(R u109 Z2328 109),Z7163,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3674,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1100 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1833,Z6318,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z7576,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,(R Z3978 u78 78),Z380,Z380⟩,⟨(R u30 Z1308 30),(R Z5282 u124 124),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z1993,Z6622,Z1993,Z1993⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u107 Z554 107),Z4492,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u20 Z1421 20),(R (R Z5561 u23 23) u87 87),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2202,Z6857,Z2202,Z2202⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z962 u23 23),(R Z4963 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1625,Z6042,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7398,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z283,Z3737,Z283,Z283⟩,⟨Z1125,(R Z5121 u78 78),Z1125,Z1125⟩,⟨Z1874,Z6382,Z1874,Z1874⟩,⟨(R u113 Z2603 113),Z7649,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z396 80),Z4080,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1336,Z5443,Z1336,Z1336⟩,⟨Z2049,Z6694,Z2049,Z2049⟩,(R u56 Z2852 56)⟩,⟨⟨(R u80 Z603 80),Z4692,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1451,Z5602,Z1451,Z1451⟩,⟨(R u107 Z2229 107),Z6905,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨⟨Z152,Z3553,Z152,Z152⟩,⟨(R u20 Z999 20),Z4993,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1678,Z6102,Z1678,Z1678⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7432,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,⟨(R u20 Z1218 20),(R Z5158 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z1924 109),Z6454,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7683,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z471,(R Z4152 u78 78),Z471,Z471⟩,⟨Z1362,(R (R Z5514 u23 23) u87 87),Z1362,Z1362⟩,⟨Z2076,Z6783,Z2076,Z2076⟩,Z2942⟩,⟨⟨(R u109 Z663 109),(R (R Z4799 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1505,(R Z5690 u124 124),Z1505,Z1505⟩,⟨(R u43 Z2247 43),Z6972,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3388,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z813 80),Z4860,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z5825 u124 124),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 Z2315 109),Z7101,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,(R Z5060 u78 78),Z1077,Z1077⟩,⟨Z1780,Z6210,Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z7526,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z357,Z3874,Z357,Z357⟩,⟨Z1287,(R (R Z5230 u23 23) u87 87),Z1287,Z1287⟩,⟨Z1976,Z6542,Z1976,Z1976⟩,⟨Z2734,Z7833,Z2734,Z2734⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4396 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1407,(R (R (R Z5539 u23 23) u87 87) u124 124),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6824,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4923 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1601,Z5990,Z1601,Z1601⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7191,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z261,Z3684,Z261,Z261⟩,⟨(R u30 Z1104 30),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1850,Z6332,Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z7618,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u80 Z384 80),Z4004,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u30 Z1313 30),(R (R Z5420 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2012,Z6646,Z2012,Z2012⟩,Z2830⟩,⟨⟨Z559,Z4532,Z559,Z559⟩,⟨Z1426,(R (R Z5572 u23 23) u87 87),Z1426,Z1426⟩,⟨Z2206,Z6869,Z2206,Z2206⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4968 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u30 Z1636 30),Z6054,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7408,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z292,Z3758,Z292,Z292⟩,⟨Z1133,(R Z5129 u78 78),Z1133,Z1133⟩,⟨Z1879,Z6402,Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z7664,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,Z4100,Z402,Z402⟩,⟨Z1343,(R Z5461 u124 124),Z1343,Z1343⟩,⟨(R u56 Z2055 56),Z6721,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u80 Z609 80),Z4740,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5614 u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2234 107),Z6936,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3561,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1003 20),Z5002,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6122,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),Z7449,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z328,Z3830,Z328,Z328⟩,⟨Z1241,(R Z5166 u78 78),Z1241,Z1241⟩,⟨(R u109 Z1936 109),Z6472,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7728,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z478,(R (R Z4313 u23 23) u87 87),Z478,Z478⟩,⟨Z1381,(R (R Z5520 u23 23) u87 87),Z1381,Z1381⟩,⟨Z2082,Z6790,Z2082,Z2082⟩,(R u62 Z2958 62)⟩,⟨⟨(R u30 Z688 30),(R (R Z4814 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1510,Z5710,Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z6978,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),(R (R Z4821 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5744 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),Z6997,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z176,Z3598,Z176,Z176⟩,⟨(R u20 Z1008 20),(R Z5009 u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1754,Z6154,Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z7474,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z341,Z3854,Z341,Z341⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z5191 u78 78) u124 124),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z1955,Z6482,Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z7756,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z488,(R (R Z4372 u23 23) u87 87),Z488,Z488⟩,⟨Z1387,(R (R Z5525 u23 23) u87 87),Z1387,Z1387⟩,⟨Z2093,Z6801,Z2093,Z2093⟩,Z2970⟩⟩,⟨⟨⟨Z35,Z3399,Z35,Z35⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R u30 Z1540 30),Z5954,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2321 109),Z7113,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1093,Z1093⟩,⟨Z1807,Z6294,Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z7559,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z3882,Z366,Z366⟩,⟨Z1299,Z5251,Z1299,Z1299⟩,⟨Z1986,Z6558,Z1986,Z1986⟩,⟨(R u62 Z2754 62),Z7844,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u43 Z525 43),Z4424,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1412,(R (R Z5545 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2176,Z6841,Z2176,Z2176⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z4936,Z927,Z927⟩,⟨Z1610,Z6008,Z1610,Z1610⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7228,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z269,Z3712,Z269,Z269⟩,⟨(R u30 Z1110 30),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1861,Z6350,Z1861,Z1861⟩,⟨(R u113 Z2558 113),Z7637,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,(R Z4052 u78 78),Z389,Z389⟩,⟨(R u30 Z1320 30),(R (R Z5426 u23 23) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2032,Z6662,Z2032,Z2032⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R Z588 u16 16),Z4588,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1431 20),(R (R (R Z5585 u23 23) u87 87) u124 124),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2222 43),Z6875,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z992 20),(R (R (R Z4976 u23 23) u87 87) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u80 Z1659 80),Z6072,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R Z2456 u64 64),Z7419,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3763,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1143 u94 94),(R Z5142 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,Z6422,Z1887,Z1887⟩,⟨Z2628,Z7674,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u94 94),(R Z5500 u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u56 Z2061 56),Z6738,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2893⟩,⟨⟨(R u45 Z622 45),(R Z4757 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1468 30),Z5654,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2240 107),Z6954,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z755 80),Z4838,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z5776 u124 124),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 Z2300 45),Z7023,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3606,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,Z5022,Z1042,Z1042⟩,⟨Z1769,Z6178,Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z7480,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3861,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1276,Z5221,Z1276,Z1276⟩,⟨Z1962,Z6506,Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z7803,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z500,(R (R Z4378 u23 23) u87 87),Z500,Z500⟩,⟨Z1391,(R (R Z5531 u23 23) u87 87),Z1391,Z1391⟩,⟨(R Z2101 u120 120),Z6811,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u80 (R Z829 u78 78) 80),(R Z4911 u78 78),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1579,Z5970,Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z7152,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1097 30),(R Z5094 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u107 Z1827 107),Z6304,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z7573,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3886,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1305,Z5258,Z1305,Z1305⟩,⟨Z1990,Z6610,Z1990,Z1990⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u107 Z547 107),Z4476,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1417,(R (R Z5553 u23 23) u87 87),Z1417,Z1417⟩,⟨Z2197,Z6845,Z2197,Z2197⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨Z87,Z3467,Z87,Z87⟩,⟨(R Z933 u84 84),Z4955,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1619 u87 87),Z6018,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2357 109),Z7238,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z273,Z3719,Z273,Z273⟩,⟨(R u30 Z1115 30),(R Z5117 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1866,Z6370,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z7646,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4068 u23 23) u87 87),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u30 Z1326 30),Z5433,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2046,Z6678,Z2046,Z2046⟩,(R u56 Z2846 56)⟩,⟨⟨(R u80 Z596 80),Z4648,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1440,Z5598,Z1440,Z1440⟩,⟨(R u107 Z2226 107),Z6896,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨(R u20 Z996 20),Z4986,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u128 Z1669 128),Z6086,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7429,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z305,Z3773,Z305,Z305⟩,⟨Z1201,(R Z5150 u78 78),Z1201,Z1201⟩,⟨(R u45 Z1892 45),Z6438,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 (R u20 Z2646 20) 56),Z7679,(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩⟩,⟨⟨Z459,(R Z4144 u78 78),Z459,Z459⟩,⟨(R Z1359 u94 94),(R (R Z5511 u23 23) u87 87),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u56 Z2066 56),Z6779,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z657 109),(R (R Z4765 u78 78) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1475 30),Z5664,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2244 43),Z6966,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z810 80),Z4851,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z5797,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u45 Z2311 45),Z7032,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3616,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1067,(R Z5048 u124 124),Z1067,Z1067⟩,⟨Z1774,Z6194,Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z7502,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨Z1283,(R (R Z5225 u23 23) u87 87),Z1283,Z1283⟩,⟨Z1967,Z6522,Z1967,Z1967⟩,⟨(R u113 Z2725 113),Z7819,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4385 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1399,(R (R Z5535 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6819,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3436,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4916 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,Z5982,Z1591,Z1591⟩,⟨Z2329,Z7165,Z2329,Z2329⟩⟩,⟨⟨Z244,Z3675,Z244,Z244⟩,⟨Z1101,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1101,Z1101⟩,⟨Z1837,Z6322,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z7593,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u80 Z381 80),(R Z3979 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1310,(R Z5311 u124 124),Z1310,Z1310⟩,⟨Z1994,Z6630,Z1994,Z1994⟩,Z2787⟩,⟨⟨(R u107 Z556 107),Z4496,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u20 Z1422 20),(R (R (R Z5563 u23 23) u87 87) u124 124),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2203,Z6858,Z2203,Z2203⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z982,Z4965,Z982,Z982⟩,⟨(R u30 Z1626 30),Z6044,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7399,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z285,Z3738,Z285,Z285⟩,⟨Z1127,(R Z5122 u78 78),Z1127,Z1127⟩,⟨Z1875,Z6386,Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z7650,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 Z397 80),Z4084,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1337,Z5449,Z1337,Z1337⟩,⟨Z2050,Z6702,Z2050,Z2050⟩,(R u56 Z2853 56)⟩,⟨⟨Z605,(R Z4733 u78 78),Z605,Z605⟩,⟨(R Z1460 u84 84),Z5603,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u107 Z2230 107),Z6913,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨⟨Z156,Z3557,Z156,Z156⟩,⟨(R u20 Z1000 20),Z4994,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6110,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7434,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z318,Z3827,Z318,Z318⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5159 u78 78),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u109 Z1925 109),Z6456,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7695,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z472,(R Z4168 u78 78),Z472,Z472⟩,⟨Z1364,(R (R Z5515 u23 23) u87 87),Z1364,Z1364⟩,⟨Z2077,Z6787,Z2077,Z2077⟩,Z2946⟩,⟨⟨(R u109 Z664 109),(R Z4810 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R Z5695 u124 124),Z1506,Z1506⟩,⟨(R u43 Z2248 43),Z6975,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3392,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z820 80),Z4868,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z5854 u124 124),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 Z2316 109),Z7102,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z199 1),Z3635,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1078,(R Z5061 u78 78),Z1078,Z1078⟩,⟨Z1781,Z6214,Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z7528,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1290,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1290,Z1290⟩,⟨Z1979,Z6546,Z1979,Z1979⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7834,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4400 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1408,(R (R Z5541 u23 23) u87 87),Z1408,Z1408⟩,⟨Z2155,Z6825,Z2155,Z2155⟩,(R u43 Z3007 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1602,Z5992,Z1602,Z1602⟩,⟨(R u45 Z2333 45),Z7192,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z262,Z3688,Z262,Z262⟩,⟨Z1105,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1105,Z1105⟩,⟨Z1853,Z6334,Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z7619,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z385,Z4012,Z385,Z385⟩,⟨(R u30 Z1314 30),(R (R Z5421 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2017,Z6653,Z2017,Z2017⟩,(R Z2834 u120 120)⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u20 Z1427 20),(R (R (R Z5574 u23 23) u87 87) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u43 Z2212 43),Z6870,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u84 84),(R (R Z4969 u23 23) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6056,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7411,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3759,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,(R Z5130 u78 78),Z1134,Z1134⟩,⟨Z1882,Z6404,Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z7667,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨Z1347,Z5475,Z1347,Z1347⟩,⟨Z2056,Z6725,Z2056,Z2056⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u80 Z610 80),Z4745,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5622 u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2235 107),Z6940,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3572,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1004 20),Z5003,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6126,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z7450,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z330,Z3831,Z330,Z330⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5167 u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1939,Z6474,Z1939,Z1939⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7748,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z480,(R (R Z4315 u23 23) u87 87),Z480,Z480⟩,⟨Z1382,(R (R Z5521 u23 23) u87 87),Z1382,Z1382⟩,⟨Z2084,Z6793,Z2084,Z2084⟩,(R u62 Z2959 62)⟩,⟨⟨(R Z693 u16 16),(R (R Z4815 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1513 u94 94),Z5711,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2252 43),Z6979,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28914 ok28914)
