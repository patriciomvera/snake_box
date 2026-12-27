import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s13889 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 11953940565910645915652) (lf 14020088509751603462204) (lf 123157516910646)) (node (lf 106505) (lf 1744981) (lf 3228003) (lf 91268994875406)) (node (lf 8191210140627843072142) (lf 6510321693) (lf 11543969816) (lf 8191210140627843072142)) (node (lf 64325255864341) (lf 16040943787) (lf 16107421726) (lf 64325255864341))) (node (node (lf 4630683653) (lf 99135754527527676485877768) (lf 1148553160883421374) (lf 16107765832)) (node (lf 117110136316053) (lf 974871) (lf 3359103) (lf 104463537258516)) (node (lf 1315106069256880132) (lf 2089183) (lf 1135012669415194648) (lf 1315106069256880132)) (node (lf 105015642841255) (lf 140203907735787) (lf 1573032) (lf 105015642841255))) (node (node (lf 4899151881) (lf 1062970472298791052) (lf 3359007) (lf 17047617662)) (node (lf 12282224791) (lf 794713) (lf 123158389948512) (lf 765703199876530214)) (node (lf 1044928033423917192) (lf 1925349) (lf 13422362652) (lf 1044928033423917192)) (node (lf 106115557138605) (lf 68727329415253) (lf 1144014372453990454) (lf 106115557138605))) (node (node (lf 11610988683) (lf 5436465225) (lf 3457359) (lf 78074452492296)) (node (lf 2080612379) (lf 1007699) (lf 17047249022) (lf 13959594064)) (node (lf 1466419) (lf 6912794663) (lf 900814494077878302) (lf 1466419)) (node (lf 140200551833759) (lf 1693418338862694456) (lf 12886376500) (lf 140200551833759)))) (node (node (node (lf 1335429) (lf 14295801989) (lf 1139548160517701820) (lf 927847088569040950)) (node (lf 1220629) (lf 102762974726248130400632852) (lf 3285391) (lf 114358739402766)) (node (lf 123708011454623) (lf 15101305045) (lf 9297969744653746339864) (lf 123708011454623)) (node (lf 99517816152213) (lf 16175177963) (lf 954868684722700318) (lf 99517816152213))) (node (node (lf 10000375941) (lf 7969930299079227113608) (lf 3285391) (lf 123159127523406)) (node (lf 954862087250813074) (lf 1777815) (lf 3473791) (lf 11007164452)) (node (lf 125906229502117) (lf 12986944728738600517712) (lf 138549740404764) (lf 125906229502117)) (node (lf 135802505322663) (lf 1080995317913796814) (lf 16912810108) (lf 135802505322663))) (node (node (lf 110512261243017) (lf 100948774286038799349235726) (lf 3490079) (lf 1135020368680943694)) (node (lf 10330428896601853558792) (lf 729113) (lf 1572899) (lf 801734195918815274)) (node (lf 128654337392778) (lf 1892547) (lf 1966108) (lf 128654337392778)) (node (lf 105565801316524) (lf 68727329169461) (lf 14228488276) (lf 105565801316524))) (node (node (lf 5301854223) (lf 15101206735) (lf 3424597) (lf 114358336749576)) (node (lf 10478164980977407000588) (lf 1007643) (lf 10200776728) (lf 10478164980977407000588)) (node (lf 1089970077883973778) (lf 15638257831) (lf 98966650126366) (lf 1089970077883973778)) (node (lf 106115624304800) (lf 8389615731) (lf 123157382692916) (lf 106115624304800)))) (node (node (node (lf 1597575) (lf 13893181639) (lf 14093884496544902529118) (lf 13825998926)) (node (lf 46731190542357) (lf 972894631594852500) (lf 3424633) (lf 87970863284244)) (node (lf 123158188531870) (lf 16980353237) (lf 12886147096) (lf 123158188531870)) (node (lf 103366241058964) (lf 16980517101) (lf 1135039058096914462) (lf 103366241058964))) (node (node (lf 13221798021) (lf 1695947) (lf 3408153) (lf 123159530176596)) (node (lf 2080579607) (lf 2023575) (lf 1597468) (lf 1310776)) (node (lf 1368103) (lf 123709622460577) (lf 139649520484380) (lf 1368103)) (node (lf 1107986125593821334) (lf 132507124990184) (lf 1144052855092527228) (lf 1107986125593821334))) (node (node (lf 900812294652502148) (lf 114912858267791) (lf 3359031) (lf 1144030866470584404)) (node (lf 10330573028832560971784) (lf 15101272265) (lf 13423370312) (lf 11945836594)) (node (lf 1062944631225090188) (lf 7315726437) (lf 113262583201820) (lf 1062944631225090188)) (node (lf 1564735) (lf 8523800631) (lf 17047060606) (lf 1564735))) (node (node (lf 113810124955783) (lf 132506252353743) (lf 3424599) (lf 10738565132)) (node (lf 1302559) (lf 1810587) (lf 756691609017630744) (lf 1302559)) (node (lf 31339638579221) (lf 15503777959) (lf 9371756724247253647390) (lf 31339638579221)) (node (lf 12953567392) (lf 16980599027) (lf 954868686199095348) (lf 12953567392)))) (node (node (node (lf 1335443) (lf 1646665) (lf 140204578824383) (lf 16913006716)) (node (lf 83418980840614172431630340) (lf 729111) (lf 3391869) (lf 81371645542420)) (node (lf 1351843) (lf 1040479) (lf 16107372568) (lf 1351843)) (node (lf 34638307680279) (lf 1957999) (lf 105565197238324) (lf 34638307680279))) (node (node (lf 13355835527) (lf 14027366541) (lf 3391773) (lf 16107962464)) (node (lf 10671562903) (lf 5973385289) (lf 1409059) (lf 97867541135396)) (node (lf 92919941079177) (lf 1013431976714698912) (lf 12214255644) (lf 92919941079177)) (node (lf 3825655833) (lf 7852679219) (lf 1008905284121002036) (lf 3825655833))) (node (node (lf 13624254603) (lf 8191291231262545068174) (lf 3408201) (lf 9298086864632337252424)) (node (lf 972861642219094152) (lf 1007709) (lf 15033983072) (lf 12751192120)) (node (lf 352271) (lf 7315693605) (lf 1144006674933071902) (lf 352271)) (node (lf 8523341855) (lf 1144050111280365750) (lf 1144037462198173792) (lf 8523341855))) (node (node (lf 113260302033034) (lf 132506252353737) (lf 3490145) (lf 97865930522636)) (node (lf 10551960982613777367054) (lf 2056347) (lf 105564391800856) (lf 10551960982613777367054)) (node (lf 64324987412501) (lf 132506789388457) (lf 109961766567966) (lf 64324987412501)) (node (lf 1614019) (lf 2072701) (lf 12886392886) (lf 1614019))))) (node (node (node (node (lf 1106053) (lf 14295834821) (lf 139105000063196) (lf 16107618358)) (node (lf 663565) (lf 64327135043605) (lf 3260771) (lf 765690005736996878)) (node (lf 8191210140077751713934) (lf 8389369941) (lf 1008900884732313624) (lf 8191210140077751713934)) (node (lf 64324987297813) (lf 16846250155) (lf 138549069316126) (lf 64324987297813))) (node (node (lf 9463472261) (lf 99135754527527676485861384) (lf 9408965512754617893054) (lf 138551887888456)) (node (lf 117110136283269) (lf 103367511432038938879508502) (lf 3383707) (lf 9933062164)) (node (lf 99517413531813) (lf 1826975) (lf 9298113859841822457880) (lf 99517413531813)) (node (lf 105015642841239) (lf 140203907735783) (lf 13825802318) (lf 105015642841239))) (node (node (lf 92919001325703) (lf 1062970472298741900) (lf 3408159) (lf 139654889193596)) (node (lf 12282159239) (lf 6510288921) (lf 13087703092) (lf 93469628776486)) (node (lf 127554691580040) (lf 1990885) (lf 13825064988) (lf 127554691580040)) (node (lf 139101174472885) (lf 8389566549) (lf 1573036) (lf 139101174472885))) (node (node (lf 94567463469188) (lf 6510223439) (lf 3539279) (lf 936836692550746120)) (node (lf 10671579283) (lf 679963) (lf 1135020366734786638) (lf 10671579283)) (node (lf 11289920812058490978322) (lf 16040927463) (lf 1008900885134966814) (lf 11289920812058490978322)) (node (lf 139650863194294) (lf 1693418338057388088) (lf 109963242962996) (lf 139650863194294)))) (node (node (node (lf 1597573) (lf 8412670170696942895236) (lf 1139548160517701820) (lf 1008911881861857334)) (node (lf 15944596496403) (lf 990910679573217476) (lf 3482023) (lf 9530408974)) (node (lf 123708011454617) (lf 1843421) (lf 100065759117336) (lf 123708011454617)) (node (lf 103915996881045) (lf 139104396091621) (lf 1008911880251244574) (lf 103915996881045))) (node (node (lf 13221601413) (lf 8560262142083443769480) (lf 3547567) (lf 16107814990)) (node (lf 954862087049461892) (lf 2023635) (lf 3506559) (lf 11141382182)) (node (lf 6641602578041397330052) (lf 1585320401457348696) (lf 98967589650460) (lf 6641602578041397330052)) (node (lf 855784546461073558) (lf 1144045712696983758) (lf 17047027838) (lf 855784546461073558))) (node (node (lf 756688309476966532) (lf 100949364644900102929465358) (lf 3522847) (lf 1144027567935701070)) (node (lf 10330573011789929414664) (lf 15101272277) (lf 1573027) (lf 11408965674)) (node (lf 103915460059301) (lf 1925315) (lf 16912449564) (lf 103915460059301)) (node (lf 138551351550132) (lf 2023543) (lf 15033794656) (lf 138551351550132))) (node (node (lf 647183) (lf 16174948559) (lf 3490133) (lf 9127755784)) (node (lf 10478164998020038606868) (lf 1827037) (lf 105563317043224) (lf 10478164998020038606868)) (node (lf 1089971177395601554) (lf 16040911047) (lf 7822230222052832739358) (lf 1089971177395601554)) (node (lf 12953567420) (lf 8389615723) (lf 16107601972) (lf 12953567420)))) (node (node (node (lf 1204363) (lf 15503843527) (lf 14093884496544902398014) (lf 14228652116)) (node (lf 46732801155093) (lf 990909030104334484) (lf 3449251) (lf 10738630676)) (node (lf 123158188531864) (lf 2072797) (lf 109961363914776) (lf 123158188531864)) (node (lf 1499191) (lf 139104396091565) (lf 1144046257351671838) (lf 1499191))) (node (node (lf 9597689991) (lf 1925323) (lf 3424537) (lf 16107864148)) (node (lf 3691192343) (lf 9076798002143725928598) (lf 94568940027934) (lf 12617777212)) (node (lf 127005875314855) (lf 1013431976714764496) (lf 12080021532) (lf 127005875314855)) (node (lf 1107989974220062870) (lf 132507124990160) (lf 819754099771097140) (lf 1107989974220062870))) (node (node (lf 9597722763) (lf 131405666967695) (lf 3424567) (lf 1144037463540351072)) (node (lf 88520954912905) (lf 15101272217) (lf 13826023502) (lf 104465550524466)) (node (lf 1062952877763625100) (lf 7852597349) (lf 810740302507048990) (lf 1062952877763625100)) (node (lf 4228309023) (lf 17114783987) (lf 1008916279237279816) (lf 4228309023))) (node (node (lf 86871016292486) (lf 15101206729) (lf 3375457) (lf 90169349013516)) (node (lf 10551960965571011592206) (lf 1728715) (lf 86871619387416) (lf 10551960965571011592206)) (node (lf 64325255864371) (lf 1908841) (lf 100066161770526) (lf 64325255864371)) (node (lf 12953551008) (lf 16980599019) (lf 1008911881727639604) (lf 12953551008)))) (node (node (node (lf 1597587) (lf 57729259986953) (lf 1148555360443678942) (lf 17047224446)) (node (lf 117108257235091) (lf 778263) (lf 3416479) (lf 9932570644)) (node (lf 1368227) (lf 778271) (lf 138548666662936) (lf 1368227)) (node (lf 93696104730989123407855638) (lf 69826438291535) (lf 1144013272673927220) (lf 93696104730989123407855638))) (node (node (lf 13356032135) (lf 1062970472298791108) (lf 3440925) (lf 138553498501216)) (node (lf 12282175639) (lf 729173) (lf 1409187) (lf 11006312484)) (node (lf 128104447402149) (lf 1013431976446263456) (lf 105565330522140) (lf 128104447402149)) (node (lf 3825639449) (lf 16577880243) (lf 1144013272942362676) (lf 3825639449))) (node (node (lf 10403045515) (lf 8781650092016033906830) (lf 3424585) (lf 1144046260170244168)) (node (lf 972865490711134344) (lf 761883) (lf 1966115) (lf 13153894456)) (node (lf 516135) (lf 15638241477) (lf 810742501530304542) (lf 516135)) (node (lf 106115691372703) (lf 7986815033) (lf 139654084264062) (lf 106115691372703))) (node (node (lf 113260302033030) (lf 696403) (lf 3514795) (lf 9395699724)) (node (lf 105014166282383) (lf 9224371956932425629850) (lf 1134999475275661336) (lf 105014166282383)) (node (lf 64325524332597) (lf 132506789159081) (lf 113260301500446) (lf 64325524332597)) (node (lf 1630403) (lf 14020088513050675347516) (lf 109963377180726) (lf 1630403))))) (node (node (node (node (lf 1138821) (lf 15369576645) (lf 139105000063164) (lf 138550679928886)) (node (lf 10403094675) (lf 102762974726248130400632900) (lf 3178861) (lf 9529917454)) (node (lf 106113677910169) (lf 6241820701) (lf 131952939302936) (lf 106113677910169)) (node (lf 103915996995749) (lf 200118431989860) (lf 139648580960286) (lf 103915996995749))) (node (node (lf 10000343173) (lf 128107132035269) (lf 3227907) (lf 139651399532616)) (node (lf 810731505810817156) (lf 1777863) (lf 3408255) (lf 882795697656070180)) (node (lf 95119098552453) (lf 1843297) (lf 10603446300) (lf 95119098552453)) (node (lf 135802505322675) (lf 132507192058063) (lf 15033761888) (lf 135802505322675))) (node (node (lf 92919001325701) (lf 1695823) (lf 3440927) (lf 1135017070146060360)) (node (lf 1253401) (lf 729161) (lf 12215148598) (lf 11140530214)) (node (lf 127554691563656) (lf 1876163) (lf 14227767324) (lf 127554691563656)) (node (lf 139101174472877) (lf 8389566517) (lf 13423181896) (lf 139101174472877))) (node (node (lf 1171471) (lf 6510223433) (lf 3375445) (lf 10738532360)) (node (lf 10671579275) (lf 1007691) (lf 92369177509912) (lf 10671579275)) (node (lf 819754100241744018) (lf 16577798375) (lf 131952939352094) (lf 819754100241744018)) (node (lf 139650796011678) (lf 2056315) (lf 113261777895476) (lf 139650796011678)))) (node (node (node (lf 1138823) (lf 5302198343) (lf 139104060407996) (lf 1135012671428460598)) (node (lf 46731190509587) (lf 8117540287063797563540) (lf 3252619) (lf 738678309751390228)) (node (lf 105563922088088) (lf 16980386013) (lf 864791194214252568) (lf 105563922088088)) (node (lf 103366241173668) (lf 16175177957) (lf 131954281529374) (lf 103366241173668))) (node (node (lf 11074183301) (lf 1663051) (lf 3277077) (lf 138552290541646)) (node (lf 954862087250813060) (lf 2023623) (lf 3539327) (lf 11409817642)) (node (lf 8412526037914533249156) (lf 1585320401457348688) (lf 1409052) (lf 8412526037914533249156)) (node (lf 1107989974220161190) (lf 132507192107217) (lf 1135020367070330958) (lf 1107989974220161190))) (node (node (lf 900803497552822404) (lf 100949364644900102929432590) (lf 3227941) (lf 131955623985236)) (node (lf 10330573028832560988180) (lf 14564368585) (lf 1572931) (lf 104465013653546)) (node (lf 103915460010125) (lf 1990851) (lf 17046683676) (lf 103915460010125)) (node (lf 138551351550124) (lf 1040503) (lf 1966252) (lf 138551351550124))) (node (node (lf 5301854223) (lf 123709085573321) (lf 3539285) (lf 81373255860236)) (node (lf 10478164998020038606860) (lf 1810635) (lf 1134990677302804504) (lf 10478164998020038606860)) (node (lf 1482805) (lf 16040911015) (lf 1080962877219045406) (lf 1482805)) (node (lf 106115624304800) (lf 8523833451) (lf 138550545711156) (lf 106115624304800)))) (node (node (node (lf 1335435) (lf 13893165191) (lf 14093884494345342271550) (lf 15033958496)) (node (lf 46731190509573) (lf 729159) (lf 3506553) (lf 90169885884436)) (node (lf 303139) (lf 794719) (lf 116558433779736) (lf 303139)) (node (lf 31339772796951) (lf 16175177901) (lf 9372080983420424912926) (lf 31339772796951))) (node (node (lf 11208302727) (lf 14027415749) (lf 3522841) (lf 138552693194836)) (node (lf 3691241495) (lf 1777753) (lf 107213927727134) (lf 15570567272)) (node (lf 1035920284480454790) (lf 8302034753247350751392) (lf 1135006070465789980) (lf 1035920284480454790)) (node (lf 31339772813337) (lf 132507124957392) (lf 12081004596) (lf 31339772813337))) (node (node (lf 10403029131) (lf 131405532684431) (lf 3547567) (lf 138554572800124)) (node (lf 720660063086346376) (lf 14564270233) (lf 14228414548) (lf 11946328114)) (node (lf 352295) (lf 7852630117) (lf 11275583518) (lf 352295)) (node (lf 8523341879) (lf 17114783975) (lf 1144024268058640456) (lf 8523341879))) (node (node (lf 927828394254614662) (lf 16174948553) (lf 3408225) (lf 91268860657676)) (node (lf 10551960982613777399830) (lf 2056395) (lf 864778000074522648) (lf 10551960982613777399830)) (node (lf 64325524299827) (lf 132506789404841) (lf 864791194616905758) (lf 64325524299827)) (node (lf 565315) (lf 17114816755) (lf 1135012671294242868) (lf 565315)))) (node (node (node (lf 7158066364012550996100) (lf 57729259970569) (lf 1148555360443547838) (lf 116561655005256)) (node (lf 99516071190661) (lf 974919) (lf 3441021) (lf 846758101591228436)) (node (lf 1400995) (lf 1843423) (lf 139648178307096) (lf 1400995)) (node (lf 93696104703966975552176150) (lf 8523735143) (lf 12215189558) (lf 93696104703966975552176150))) (node (node (lf 7305658333200028598407) (lf 990906280788394124) (lf 3490077) (lf 139653010145376)) (node (lf 10671546515) (lf 5973385241) (lf 1409091) (lf 104464611000356)) (node (lf 92919873962120) (lf 106994141370981130044981282) (lf 1144014369366392860) (lf 92919873962120)) (node (lf 1548349) (lf 16846315699) (lf 12215222326) (lf 1548349))) (node (node (lf 1155085) (lf 1712209) (lf 3359055) (lf 1135039061318139982)) (node (lf 972865490711117960) (lf 778267) (lf 1966275) (lf 950328)) (node (lf 516111) (lf 15906676933) (lf 819749700785061918) (lf 516111)) (node (lf 140200686117047) (lf 7852597305) (lf 100067638165556) (lf 140200686117047))) (node (node (lf 1006739465) (lf 1745107) (lf 3539297) (lf 9396191244)) (node (lf 8191075032088930599054) (lf 6510321749) (lf 1144006674530418712) (lf 8191075032088930599054)) (node (lf 31339638464533) (lf 1080992019110461640) (lf 116558836432926) (lf 31339638464533)) (node (lf 1663171) (lf 14020088513050675216444) (lf 113261912113206) (lf 1663171))))) (node (node (node (node (lf 1204357) (lf 15369674949) (lf 139104999932092) (lf 139650191573046)) (node (lf 12013707411) (lf 102762089264516544363790356) (lf 3244397) (lf 103363622961166)) (node (lf 123705863954585) (lf 8389369885) (lf 98966247473176) (lf 123705863954585)) (node (lf 103915996995733) (lf 139104396091627) (lf 927847086958428190) (lf 103915996995733))) (node (node (lf 11074084997) (lf 8560262142083443769540) (lf 3252619) (lf 116562057658446)) (node (lf 954846693886673028) (lf 2023641) (lf 3441023) (lf 90170691846180)) (node (lf 125905692598437) (lf 12986944728738600517712) (lf 1376284) (lf 125905692598437)) (node (lf 105015642742935) (lf 140203907735759) (lf 1966248) (lf 105015642742935))) (node (node (lf 110511187370117) (lf 100949364644900102929465414) (lf 3473695) (lf 1008919579114340430)) (node (lf 31337759301641) (lf 5973286937) (lf 13087719478) (lf 104464745218086)) (node (lf 128654404575394) (lf 1990887) (lf 15033171996) (lf 128654404575394)) (node (lf 139100905971885) (lf 7852433461) (lf 13825835086) (lf 139100905971885))) (node (node (lf 253967) (lf 14027448521) (lf 3391829) (lf 9127264264)) (node (lf 10478020865789331144716) (lf 614427) (lf 94568200765464) (lf 10478020865789331144716)) (node (lf 1089971177462849698) (lf 15638257863) (lf 1144008873956327454) (lf 1089971177462849698)) (node (lf 106115691421857) (lf 8523849851) (lf 116560312827956) (lf 106115691421857)))) (node (node (node (lf 1204359) (lf 6912794631) (lf 2089087) (lf 13423345736)) (node (lf 29139004497941) (lf 990910679573217428) (lf 3408249) (lf 87970862792724)) (node (lf 123156108132504) (lf 1810645) (lf 9297978751853001097240) (lf 123156108132504)) (node (lf 103366241173652) (lf 132507057823917) (lf 1135012669817847838) (lf 103366241173652))) (node (node (lf 13221666949) (lf 7181295691) (lf 3375385) (lf 139651802185806)) (node (lf 1237015) (lf 1630359) (lf 13087473688) (lf 97867272749106)) (node (lf 8412526040113556504708) (lf 1585320401457315920) (lf 116559775957020) (lf 8412526040113556504708)) (node (lf 1107989974220161174) (lf 132507192074449) (lf 1135030262674980960) (lf 1107989974220161174))) (node (node (lf 900812294652502150) (lf 100949364644899552838074382) (lf 3277107) (lf 1135023667215827028)) (node (lf 10330573028832560988168) (lf 14564368537) (lf 1597632) (lf 11409457194)) (node (lf 1062952877763674276) (lf 8929278100447367282850) (lf 109964048269340) (lf 1062952877763674276)) (node (lf 138551150149804) (lf 974903) (lf 16912842876) (lf 138551150149804))) (node (node (lf 113810124955787) (lf 132505178595529) (lf 3359063) (lf 936836692819181580)) (node (lf 10478164998020038557708) (lf 2056413) (lf 1143997876691763224) (lf 10478164998020038557708)) (node (lf 31339638579237) (lf 16577781927) (lf 9297969747952281223198) (lf 31339638579237)) (node (lf 106115624304800) (lf 17114833147) (lf 139650057355316) (lf 106115624304800)))) (node (node (node (lf 1597579) (lf 8486430125394151096454) (lf 115457101795695841518534718) (lf 1966272)) (node (lf 46732801187861) (lf 974937) (lf 3187075) (lf 93468420816916)) (node (lf 417827) (lf 778319) (lf 123155503644696) (lf 417827)) (node (lf 34638307680295) (lf 16980484269) (lf 1409192) (lf 34638307680295))) (node (node (lf 11208351879) (lf 15906513093) (lf 3375389) (lf 139652204838996)) (node (lf 3691175943) (lf 6510288981) (lf 13087522846) (lf 1310836)) (node (lf 1035927981061849222) (lf 1013431976714764448) (lf 1144013269854748700) (lf 1035927981061849222)) (node (lf 3825655861) (lf 132506990739664) (lf 954862088592457780) (lf 3825655861))) (node (node (lf 11476770955) (lf 8781650092566125297862) (lf 3260741) (lf 1144052856703139964)) (node (lf 972865490711134356) (lf 761931) (lf 14228676692) (lf 12616958008)) (node (lf 516139) (lf 7315693637) (lf 1134999475678314526) (lf 516139)) (node (lf 69823216672799) (lf 17114783927) (lf 1144027566593523790) (lf 69823216672799))) (node (node (lf 113259295359110) (lf 16175079633) (lf 3440993) (lf 93467883945996)) (node (lf 10551960982613777399822) (lf 1663131) (lf 11275534360) (lf 10551960982613777399822)) (node (lf 64324987412517) (lf 132506789388489) (lf 12886196254) (lf 64324987412517)) (node (lf 581699) (lf 17114816747) (lf 1144019870549000244) (lf 581699)))) (node (node (node (lf 2483134469) (lf 99135164195684672269221896) (lf 1148555359906676926) (lf 123158724870216)) (node (lf 117108257235077) (lf 581655) (lf 3506557) (lf 103364025614356)) (node (lf 1466531) (lf 1827023) (lf 1008911879848591384) (lf 1466531)) (node (lf 93696104730989123407757334) (lf 8523735119) (lf 1135007172930797622) (lf 93696104730989123407757334))) (node (node (lf 1122313) (lf 1062963874826322060) (lf 3522845) (lf 16913399932)) (node (lf 12282159251) (lf 6510288969) (lf 123156846370912) (lf 11006804004)) (node (lf 127554691580068) (lf 1892581) (lf 1572892) (lf 127554691580068)) (node (lf 68723570810909) (lf 8389566579) (lf 1008906383632629814) (lf 68723570810909))) (node (node (lf 1946263563) (lf 53331750412361) (lf 3440975) (lf 1728672)) (node (lf 1269787) (lf 680011) (lf 16913031292) (lf 12617416764)) (node (lf 909375) (lf 15369543845) (lf 11544018974) (lf 909375)) (node (lf 140200686117023) (lf 1693418338862825560) (lf 9297978767246163886132) (lf 140200686117023))) (node (node (lf 122893) (lf 1728707) (lf 3162467) (lf 10738581518)) (node (lf 8191210140627843104918) (lf 8389402717) (lf 819749700382408728) (lf 8191210140627843104918)) (node (lf 64325255864357) (lf 7449976939) (lf 123155906297886) (lf 64325255864357)) (node (lf 1613893) (lf 14020088513050138345532) (lf 116560447045686) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p13889 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11c62498490885b12242164425892e109219ec4830679109623f833c854711c41514001884a0002373c0b501eb0c6c07a46e385860ca618a832885170b34187828a882b0c6420a4481879e1b8a072c32301c9059608f81648677046c2404339823e1b9a097c119025d04b608c812c841707e4105412b823204aa09bc11b026d0cde18e833886670c7419b431f863a0cca09ac11b02690a4e13e8292851b09f4146429184fa0a4212cc31f04b1085e18e833a829307ec10b411d823a05220a3c11d028d095e18f825684b70c7c12d44238642108a20dc3210835107e190841e82d3047c0b4416b823e05aa0b3c11f02cd0406191810081fb0c8c07e40ff864603fa20ec32108391086190842084e70b44139478183ba1e02375c2d10dd5040e19181028f7703cc173824880b30b0c18a80cf0ea201623dcc23104811ede059819e8f6b0fbc3824387870e1dc2206c38b08191ece18f821105651ec60ea87348e5303040d7433587921ca2139c31d061609cc19a47af87921eba3a7c0e10e9d1ca613d8307037e1ca23bdc45d093d1d8618e87608e530ff404b87288e5b0c5439644a385920c1c3bd44418946110423547af860e06fc38d432b862a0caa3d6c0e108d51eae3a180c88f53076422441ad879a0f9c18381bf078a06b41fe47a7863602c407a47a581121d1a1f8c3f307e20d3a22dc49308b51e8e3a880c888ab0fbc3c7443f88aa10fa3d0c1bd080d1e7e18684a88e2b0c7438a479d87221012250c4a105320a5e14b84488f370f3c1f1428f859e0a3a382c32303c21c12143c27b050d1e6610682208e37025c38d4179812e03aa0bac17902ea03aa3cbc30101c211f618d847c8ecb02c4066447b811203aa090c31b03ae0482235c31b0ec9117623d846a81a3128c22e40c981a20a640644795861a1c7618e81070e391e4e17482d901d51e4613d82bb012e0f1c1828288851709f4145437184fa0dc23c7c3130722100a3c6c313080510d613e831108691da615e8768851f09f4188828e8f170244075449984fa0a3a0d6c3e1035a12623c4c307011e1d7c3a080cc88930c6422447878eea0f823c2c3e70f051dee13d80910ef51e0e0df83c50e311c4e1608327078e1c4a39ac31505fe0f9c39a449b812e0c141e3871a835b126c24741ab83560ac40d6443d887a11ec24f4449889203d23c0c3d70edd1dfe05d877d859e035a3b7c3210edd1dee1e182888ef30c1c16483c30e791dde18e871c84a7094c03c471d85a60cda175c2f105d61c723bac6f5091d1c961e687248e330c5416082ff0e31114625184508ee7123c1f0446f894611bc151477187a60f541a7472f85d21cba254c31d04f20b44199448b8952118624584608edf0fbc20e476d8082033a3b5c311080d1d9e070831b0ecd1da604880cc8e9f0c6c0eb874e8ecf0c041958473094611043b2c1d302411d8e160830106551cd6209873506550a3e050828e8ec30c2c13b83328ebf023c0df80ea8ebb0104065475b8646076c3ac803302011d6619181db0e720394071801c8e9f0f9c3a781208eaf0afc13283288e5b0c04396420184fa080223ec72d016211f407a844b88aa112a3aac2f9080d114e24984528ea70c04161872d019a1d4623b8433892610ca3a7c0dd0e5d1d3619081df01fe0be420e473b8e7611023a5c3f707ea0d3a3a4c27d061e0a3a3a3c27d051d0a2e101828a8e8b09f4145447988f611e20b2c08702c91d0e0758741887210c2384c0e101621c2407a405189560332027c04f0006014239fc31b00ce03e239ec0910e3709ec38d43a187420e8c1a744a18632128239dc4a308e51ce619181db0e3b030407f44a1865611cc251844109421c7239bc47b087a03aa390c2bd04f61c8239ac4730e67128c25040e980fa03a2398c31307221022397c31907a2075c209472d85860caa376c6ed07f91cae24d84988e531274234828888cf11ac23d849f07f91166233849b08b111a624984688e4f09ec15b82890dee0c9a392c31907ce1c2c20987238932126c25247218512033438fc467093610c238ec0f50542104a221c4670936110a38dc28908d2124c21d80ea8e330ff419586ed8dda126238bc0bb01ad10e624d84388e2b0c3419b471387c21c4623c847b09291c3e05d870d87ae06ba385c3e707f91c2607587078882128c21b40e581ca03fa1b8c30f04060a321b7c37106de0aca382c3d708390cc615282a706611c0e1f7840684030c2414741f583ea0802380c313080d00b608c802d031604ba21ac2cd051d10ae2158434880b1014177840c890b00ec1594481806e04d2227c1190e0109562428384807307ec01c825506d6085a214c429089d090e0fc803106be082a11fc24305da08fa226c487091a1132213c42709020cf2380c16502ce001c1a1812e8dff128c220407b86b60df203cc079001a01ea335c66707ba19aa198c31d0662106c17a82568dfb0c7413e82cb05651bee18e82690462096237cc2d501b51bde23a86f58936119a379c0e908d2124c21d46f1860203a419486ef88721bb624d847485370a8414d84128dd70c74139830b06651ba6118823a8dcf0ef40b446e5819e12ae22084a3085d112620980dd889211ec25540d581ba0aa406a46e3859206e41f04327862a0adc17e832a824302d407a405985860c9a02ac05500b20bea08ac1150241) (q (ReplayFast.packedGroup 6 0x154412806289370aec24d436d805202aa077c36d1011039e07382db01dd20c61e2851a905f0b04195421184960b5c194407186f60842037c07100de0072416c065015e03f23a8c2c304ca01040b187510f95209e00480a50e8d0dd61358374889302d41e782c103ae1124416832a877710cc1dd47a5888e1184222831b00d2083415182df85be092220ac2c901990eee16487a5019900be16583090e8a00bc3a3416782ce0ef41dd841c805f00bc052412183ae10540904371859a0dc2412c02900560a321dac77108410dd61d38231076a095c1ba8379055a209202cc26500b1208e17a823a902708ec17a878e8e231204388872c817b038c05e80fe8fe70f2424447bd85fa1ef2204c313072e10223f1c0b3092d04760a7805782a6015c08e47dd85761f723d0c393081116ce04985b28ef70bd420f43338ef60ccc3cfc2a705521d323bdc2f105de077c3f9875983be1072259c30b09651c861e186b68def024434946f381c21e9a377c2c900821f2a291c0930a4516ce181872088cf0c0c1e18467051115860ec857286cf074c0ea858480a302c402887a680b3010402c436586ce0d94159455b8ef61c2a206c2c90819148e1818830896b09c419b444985b60b6422444b384ee0cda137c3c7078a148a115c3c30bbd0846108826f04551236160848c88570b04409442586020cbc377880c881b0bfc1e28823065501f603e85c8880f06d43c443b1811e20ba03ec07d0a0103a61c88424815302d4413407d8b8602a4084852d060a024415e85cd00fa0c343cf84070f0203a42b384b3096a15841e68041072216cc144846508da1ccc21580c90376156c2cb81c3081a07ac20483f103a20f941ba841707320ec22d9c3c70f421012074c0e9078e16d422ac1c30f39101e3cf830d0122042418284070de615742b0804104ee0e443f14407861a042420384550acd101e07483c70eb217042d983ef080d01f62af807d0b9d02a60548500815b1bdc3c840a9907214b42e185cd0f3a070c003884301221a6a003c0ad000e02a2421c1bb0b6921060dc855c907320e4296483181660f24418483f840a0e3411d47bf86d204da074c0b101c20af4048830506be0a24232846d0dfe10fc07480f28f43070c2ad475981c2024418287fb086210e407585d1037a1c0a379c30d0b7a02c40708091060a0f440eb844909260f943d044078386101a221c0f508860a22255c4ab024101f605880e10de6128c3ac807d0f7d20f604781bb092d20ee04781b5092d1c061f787009073172c19384750b9e20de28086f509451d7e048875e906b1104239475f83721d7a419c0e108d61bfc239872c906306d4390471383761c4a417c1b5019920b639784728fef0f143fb482b815e06ba39fc1d90e7d20a61d3825688ff11cc23f441581ba10523d8c3d10f61209e0e9873e904b1d2c20d48238e2212022ebc0690bad208603480f2903f11dc219847308a202cc06680cf011200fc0c7814302c204c40ce481d83ba1d2c20e412181c2048240dc0e101e905260a482b29033025c34f47758eea0f7a34ec3c9012e06fc34e4807900e03ca40bc06701ed205640688138dde0caa029c05300c50f860db83e0902302ec06d480f8422095a3b9c4390e561dca406c0e101d50e2e1d3841a870f0e2c1c3480b8562035a3dec7bd05110d76105835d0481202601b81368dd301ac124442584d61ba212ac42504a91cee39d83288f270f443c94807853e0922402c24d04960a7c17380f28e7b0b2c39e4803806a04fa400c2d104f2085a3ffc2ad04b51ff605880e10fd91fee05981b90ed11fe60f080fe8fef06ec1f047878f0e0a223fac4330e4d1fce15880fe8fe3083403487f10e4d0d7e1af82888fe3116c110421f88b6087a3e8c30301260f241444223858e0a4c0ff82230fa2087a3f7c3d703c2108a3f6c06701e51fae02687e9801e02923f3c3f105f51f960dd80cd05420f823f1c2c90f9610c437a8403050e0bd40ff823a8fc30c3418f47df8052018a38fc71f01911f763c883c70f0d104617284108e5f1bfc399872f02411f6e16481bb03591f661f383cd08211f5e03381d901f2037420947d5804a01323e9c01301491c9e222845f0e4d1f4614f83dd019d1f3e1e684128f9b0e7c20a479b83721e6a3e5c0b30372033a3e4c3cd0e691f1e1068248817f030c05f47bf8f7e1192379c30701221bcc25147c583b21e5a3e1c0b101c203ca3e0c3010656038423987bf8dfe03ca3dec6f508ea0caa3ddc3cd0f270f9c20947738f260ff224ec49d07f91d8e11882568ebf0af41e1830305121c8437a82a10ee5116622c821e8eb70f5c20e421b843611ba3acc2c90122128c1afc71f019506c618482cb063d04be1e683e70f5100c6018835f025d06261f7841a8277062409d81b08eaf10e424146e386021b8a3a9c30b063d1cf61848332817f02fc00e4727862e1eea38dc3050e351c2606087588de303043ad4497862a1d4a249c31b0e111246182873c891b0c54378448985fa1c9a241c3070ebd11fe18a8756865f0c543b140f7863603da0b1c315065d045e08b816284930c5c124428984f60a22142c27b05090cb618a832c88270c6420940f3863603ca07cc31b01f1104618c8410882f0c6420b424f862e093a126c3170499091e18b824684970c5c1254001891a0002151c4930545) (ReplayFast.packedGroup 6 0x1be61e187bc8d170c1c047868a8beb0c142fa449d88d20ba424e46af8ef61ffa353c6ff0fd9088e0848714819709843e340c78446022406480cb07ba031a352c0671095168e0e888168357168c2aa411b823e046c0d5468f81c201a43724203861e080c11d456b8f460caa221c3c703761e1a20dc1c30362209411b840487030f0c1e2856a828f051c1c0841a82f70af405880e1012e105c028817b08851a360ee83d70e1e0ce420e4179860a05e224cc2c30e69122e0ef8105017203bc080874d054e00ca1b7c1c503d50dae16087c8869f02cc0dc80cc843f0e341a7420b857e083410f402186b6082a009c02106de004a03fc67f00fe19c2127c0c1049e0be408142fd858e1db2027c041009d07d60ef802882cb1a3c0b286ae81b7042c3bb409981261c7c1b5401381320bf40fa400f801e004c03b40d981c20b0418080d880b70b043e0403381b6035c019802500b510a61a6800b02d202ac21481ae88c700cc0268221800a01da063c2c7053e031c1104461859e1262223c10b00f9092e06887330495108e04482008707076c0f6436f8d4e1a3414186a482930dbc0a441478706051a20bc08f09250a8618883ef08050a7635186dd02fa1afa127c3d70845092e126824b053a10420b1c263052a11cc39f816281f303e407b829f05420b9c174824f0916105a196c09100a1011e08280bb0df2011c37842d786020caa14ac0d10dfe2012108c4470422118414a824c82c70cb40b182d708c50a1615b8284877706e41dd480984fa202200cc019104d1f9616487e48f4b09843d244078166101a403c3d710390d7e15e835e8fff1ffc21045f188e60a6e0ec86ff0be20a6a231c29908c517c603385f08e7f0b6c196446380d2118c1254457871a0eda14dc7330dfe076414d873e885b11cc19643ff87ce0ffa17ec42d08ad0a1617e8284844f0dec113428d84c601a406886ff05d20b94403420984120a32407c0a90c0d2016034880484cf08c4133880e909f02a4285433d867a11ca426c3d703ba1082108c4470dfe11842398210905308c41358828902b0c0440a421f84be087c15847758eea0a22056c0ad064d1cc61f787308beb024414443d387a610722ccc2fd01260f1c2fa44f989f206ec2cc413b828604ec09e447b88f61d1a41ac2c1106a1582425c1d901ed118e231844b01e51d063a08764825f02c409747a9879a1ea224ac1b90d6111e624a847910911b9605886e501e51ad605880b50a1d0d761ae823c813b011404e80d486631adc35a83dd0d610bb603c867e84af0cc41d3827105da0bbc12b82ad083521261608560908b081c412421f843e11da2b0c2ff065512d6058856080e30124038426d85a209b418f420185960802198c3a704e212d4198831e901b0f5c20d47bb87ce186a1fec3c307f916ce0ec87ba87b31bfc39985b286930d241a683d904fd0d961b2837c8f0f0aec3c343ad875a106a027c04f0cc9177e0dd81b90bbd202e091819082d705ac0c64803810e05a23ebc0b10fad1fe615382a9035d1d6e0ee875a827f0f9c2d54035827e00d40a247d187ae1082345c3c50be911f61e681d908f90fce0ec863c86c30f0c345433d8dfe02a208bc19b033e045c1b0833c829f06e41e78453033605840c74057829e0fcc02b479b8f3605122fdc0410bf509be13785088f970f0c1e285e68f4f07740f5479b90060132327c1dd03d917d6160832b08ee11c421987e487c30f3c1f0413783721d9201ac035026d033e16480cf07c600fc1b9814288fb11f420945f185d203da2ebc003000a01ca2d9c7cf05d21e9a2b3c5d70acd0ace15983c5078617c2159c5f5078e193a13fc1fb04fe0aca214c2a710150cf6214833c86330c64399846f05c21f3a0b3c3d702cd15861e485b2876302cc1d8440f838207aa1b3c561081e0d9a3a5c2c90f351bf616487ca89230c0440640838616020a077c0b901dd0ea606087f886d70af43e843338596124202ac2d300a90946084833280731bf40d8825100720dac13c83a8883f02ec36443d582161cf21e9c3d507a61d2c1d0841e8f5f097c1068246866b1ebc174833488cf0adc233482585960c243a247e7838207ca3e6c1f9059e1d12221c30508851dc61c981c70809110e04b80e108851dbe09181448e270f34389449186120a32200c2bd09210fee1fd82d90801128607084a08e77112c25687cc88fb0b64174847c826b00d409a45a383b216aa250c3e7094111362aa85ab03ae16721acc55500d2168a08ac1d90abd00ee01d803704b1007e1ac801f089a0e1200fc01f02291b26169810b01ad1b06188874484270e9410982568d070c3c118826b071a081c11d44c586261f9a158c2bf04be0ca202dc08500b6007202bc057028d05ae0c8808702d50aae001800f014d059e26284c70ee103be08280fe810709a418f405582161c52014c701108a20940e181c50ede0aac15882a707de0c840778105021600a402a852d0abe172c05a80e105820c0433d807f0106036639d80f280ab06dc2da402986260154031802300520362077c8450386212442287810386059c0e283ef083e1b640ab83810d92065c36080ef02ba1a0a424c1b70372141a3efc0550fbd211e15d871a908b07143c085bc87030e040a34839808a010c00e4825838a070c3c085b50b7a06dc358444181c2203422084369013))) (q (ReplayFast.packedGroup 6 0xfbc0e881dd01df038430282c10dce1bfc23982d6815f02bc12e80ef068a06ec1f7808f092e02c42c140af87de09fc31d825d068a03bc04780af07de21342c1860501c202c40da824d03a204dc21786ff01e6208403286af0c5909761f7861901de09441a280af05220fbc30c872d08ee10cc3c3884d0c0903be1f7851a815f0fbc057851b04ba09fc1f7863b08320be4077839907de0abc14f862c855f0a542c1427f87de186212ec3ef0c3202bc1f782ef01b6146a057c3ef015e18ec30c82510b060d1412cc0b101c2023c06686a7085d093602882c704fd03360dd8414815f0d141a480af07de18b4035824c815f10641f782f9019a02bc05881030b05033612c841907de0be417a80cd0206019c2c14259858610641f782f905ea033408187c10b050336161808f055e096412e86e308ee10cc066434980ca0fbc126829f874e18fa126c39907ea0fbc17a82ef0016093412e826504c6197432c84e3107e0e82126c2c3011e0fbc371847308ee18b40688433049a0a7c066c1bb01990d161f785ec864f0b2c3a340398fa2030417c810307ae0fdc01c800686330b3c3a342d18172041c07f42b1860e0bbc21c847a85330304386429187de18ea13fc6eb0c4509e6003881881f703ec0884017878616da008c011002e01ca12fc3c30dc1029e04380a682f70c140bd4137859204da108c2b70421093e164834e847b0af43874227857a17d208bc29f022d053e059814e84130aec3ba4169879a0c620b3c2c90fed0366187820880eb0d340b4406d8b1e0f0c2c4404d861a0cdc3f0804b85a60432005c1670016012c26c80f1044e0434169876109b9012e0058167064a03c408882268017059c269800b09b212c40348263052a03641cc80b5098e2134036400b89ba012c0b380f109a6005c008807500160f5402a810b09ae1c8426f400b89a201a40058011009a12ba113c16701e2134c00b801100ea19fa0b3c16709b21c6c26e41f9878602443514167896e0c8c26981f903fa133c0b380b9020a093c11384d105aa0d2417880df0962035c0448263091a017411e827509b9093e08280b906460f2c1e6827f0f3e1382113c167020a02e42698017002201dc25881010602077c15884e082cf059c25784d1044e1d44263422789a6059c268825f095e12c4371847301a2093c1e68226849f12bc269816709a2097c25886e308e6034418082b1044f089c270424b879e02cc237422983f2002c00d80a50521059e16084d3095e08a412781670496135a108c0910f79059e26f834b068a0b34258872d0e2211cc26387330a5e059c10884e0849f12bc127876509ad093e160824b8f421ef2114c4af0516135c3d084d7064e11dc21983c309be0f1c26181c3095e0b041a784c704961d540ed80c1002e0044114424b83b6030400b801105e208a603b8102844f134c00b801100ee01ac14c824e84230e7c3ec404b85a207e400581fb0022200411382790452042c025404d809a198207bc0e101ed03e6125842c80db1384036839f03b2084407c467f80d219fa3d0c09109611e2e0e8881a8efb01b442547578eae11d23bdc0b101c2208214cc3990e3d0a5618080e104c601a4108829505311d96166831103f21d121a4c3490e83077c077472f873221321a4c73901720d22101c275072a080a127c1e1049d089e0fc81fb05a209e4113471b83f2002c0fe801706161d84375827705960d7411d839500c5198602086608df30b0437c471586121f322edc30503b205ea297c323018209fa15cc2b907921c6a250c1d9094114ae16481bb0e9914163a080e6844302c429740ab8156000c110449581421df2221c1d106d50eb609e87bf028909c6059883a84a7172c0a3c14704a6173c13885c300aa125428042718212170a0a3c1470b79094e2e782530b86173402a877700f9094e2e7825305a61c52129c5cf028e1c54153830d066e12cc12985db0abe180c139872f085e1bbc28242538312094c2b280670cfd051e2e7830d04e217441f783d7028e1c1440683ad066e094c3c543ad8b9e09c42e885cd075a0fbc382878102190eb61eb83ac87b3023c182844284e3173c13883d888470b4c3b043d987b2140220dc0dd0d490f6602a85c284e3173c3d080c50b8609c420d81c300fa07b413981d10abe02c41ec842f0b9214b4048875c84e3170c062827100fa1dec0ec83d9085e210c16484230ec909c639e80c50a5609c23d0c5c302121cf43d0852b0a5a17242da8305079a110a3d0c1c307051e2e35681590cfd1db6084873c8ecf0b043b3427384e61712349c0e101621ea2138c0070d25085e138821688b30c1416384590e1d14ae3b6852a8f131e9415182e310411d76163875c85fb01a4130820d01621fd417e47078616036a297c2c700821fc21d6c30d05a60c7c1f783ad08051216182878a829312140a440f581c2124438380f481d30c4c0744457804a1faa1bbc1dd0fa20e8c403432986ee115a14cc0f308e60a64194432d81c20af4196452b8a5e14aa3c3c2c30761105e18381bf082d1db6047876c8ef704242af477784ee06c23b6c0910b6d1d3607080b10f11014607080508e7f043439e470386221c0a297c093011e14ba006c04d001a018a1ddc0b307751cd60e287a08e3f0834130824c88230f34158c2b1073e11cc068873308221eba387c091050d) (q (ReplayFast.packedGroup 6 0x8742458636843b0b040ea821d0f6218d210ec301062620bc23987330f9e0f9439a85c8832f065c30941b587ca1e3a0cbc6330602065c0da863502e218dc0ee87d107320e9c14a8626836b1e0431b81a98be220ba0cbc5ff0f5a1bfc2398449109218dc31a8731038a17220c9c389043d058e2a286130a2a058c0c98197035218dc396847301a206d431941d785f21c120dac3d703b6135c26a842106ee0e641d3862700d61c7c30e8275065106a631a81a78e5a0666239873302bf1f640af836a832f14542be815d81620b0c3e0815d0f2d064e28a81630326076c1b785c8832b06f401580eb01be1ce20c9c7810c6e1f142be417783b2124a0b8c3010941058e0b881630c26145431a85450bfe20cc2be82c30f6218dc0ef840f0b91033e1e781b9019d054e11c815282e3184c0b184550c65058e2ff85450a2a09c42f3415b89561bf20a4c10705a620443788025083d018e0d381a90291005600480150382018a00bc3c5002d055e161856a825704ac36886b902fe1b52095c1630d7605dc36e4115822a1b1c0ab86c2822b05540ad86cc820702c4113846503d61bfc3c540f587660d8c1db405985ea084c1f8403187e615fa016c0070ded00ae0e281c30b6a0164018810500aa00b40c9802b038a070c08a844f03ce06f436c86d3032a05c42e580f50abd01660188105005a071408185d103ae157a018c031038a01f2018c02d005607140e181150062040c4128299059e0b3409585ef0a3a18f431281b501660c0402c412b8386071408a8299059a0b3c15a8031104a00b401581e70502172c18083d10326113c01881b7105e1b4436d86d908ee06640cb8471107a1b141f1851302560874335428185320b341678031104a141c2f185e901660c041408058853300c4360402d838a070c08a803103ce0a7c01682990d821fe42de4299838a00ac14c83f9028e0ab214fc1c50a5a07141fc81470532070c08a8031053e0ab62e48097078e12242e5429f86220a4a095c027027204aa14ec1810cf500b6016834310050a660e281c30b6904560e281c3022a16d2140c1b90a0e015408285e9089215a213fc1d50bb904560e281150a59097637f86a4822b07140de83f9028e172c1808115020a1404047872d058611d40dd84390ad602040734115838a06f41fc81470b96157c08185d1060209fc248808903ce045412e427f87f2051c21585ca814b034c01280a484bb1b64350817d0d79060e14e818302fe060434a41838d36060c35d402b838a14b2010c02b0041096e0dd808f0592141212ac33d1091091e2f8832e83f700e43ad41f986aa09520f0c487070906b60db81ac82e707541b540ab8aaa16742d2852701c220d2007c00f0155035641c80d4829f10cc0a78089049d058e0b781730d7d029e00380a70319040e0f38028815f038424d409b860e1dca04cc663010219ba032c3f507ee0e841da400380061fa2002c0050fa500e6057816307ca019430b85e10f06185421180650c2e0f940b185e1015e1e0c30a82570c220c5c17784a90c1e083416281bf060e1444047852b037615dc02080990f56032430982e3085e0c9c12585f903c200e2032c163015e019404d8103053e18e2081c09b00ca058c05782ef04a2036c2c0852b0a31026e08180af02c601940df83070136023c16481bb0a5607e42bf81fb080e09fc30041fb813614ac18381bf011e06ec0fc857f03be07ec101c3a708420ab441441fb81360c1c0df808f037614ac0fc857f05ea18a40fd861f04ba180429186310406172a0fdc2e705c60b74164804104c20834064842f01a2092c123872f0c0107e616482ef04a212a412b85790af6010418b8261041a1eac06482e305ce10bc12580d10ae61cbc123409b837e0bbc04d8517058e12a4070851305721ddc28a409b878a06fc18382f905de1d0406d857f01c2026c423863081370be43a082ef01b615fc18c808901361a342208600802307ec0058011074e096a081c06502c60a7c0574065815e058c17c83e505de0194283874101b615a42f480e1065e11cc37f834503f2179c1e181030e3107e617c87410ad20bbc06d85e901c20cbc23986ff068a11d416782b1020706f40f540658bd6058c17c81f90bce1ddc2f4872d08e611dc068828103be0a6415382a9059a108408185e307320e9c032871f0bc90a060b185eb03f2179c3bb85e90e5a11cc37f80c50ad203841a282d683f303140b180af050207e21a2c1d103ba1b9c2ee433988d6177214cc3f505de1d1c1dd88030532177216bc10f03e107e6283800703f2179a163c51704a213ca14fc3e50f050a46044831882c702bc148853f053e14cc27485470a920be43a08525055e14e44268399074e058c2a142af85820f1423c83e0853f14fc14882ef01b613a2148c533052214fc14f82510a8d0a7e1488547015e0a7c2a28525037612d214fc1b104ee1522148c53f052214ca14cc1dd05310a4605783c507ca1c6420681bd0f4e14e213fc84d074e09760ee83d705f203043948103001e0ce2077c1bb01260f1c34c40af87de152c17c80af01de1d0413f40ef87de03bc057861907de0bbc06d863a81df0fbc0778582826f0d6c3a240ef815e0d141fa83ef05de09fc09b80ef07ae02ec0d7880306320b0416b84750dea1e4431a40ef87de18140e983ef01dd0936239832e826f) (ReplayFast.packedGroup 6 0xb2c1dd41798bbe14240db850e81e7038407b80f303a220aa09ec6930b0104ce29a80ef09d9036609e813301b101ee4128145027a08941b4807a82ef02c4070830501221d0c3b44163879e1eda097c187035d041e39180eb86060ff205bc2cb06120eea057c3c3047102ae05882c30f8101ce28f81b90c1501561c3818880a3092c1528082809b02ac294403180ce01ac2c3402d904608fc11d82f30fbd008e30983c30c310036011800c801f1adc00786a88037076439d877c801f05fc3584003801e006c0018031005a03842dc812f028d00b62e5802d028d00c62e180b101c203c42ec85bb028e023c0b18483001210dc21d83090dfe10cc3e1875d0ace09b42ea400380a2003c00d803100aa17a403985ed038a01340014073860e05dc026c089012208040044003818a03c434f8005000601cc02640558bde014600782590035013603386868063003c00d8031009a17cc04781bb03b202c4070849300a20b6414b404d8bc201342ed815a809b0314078873e8063006c00786530bee023c05881bb0132096c20a865700ba10bc18686ff072e06cc3bd864a805b076420b401b805a172c026801b001200b400780af0bd1006e026802d001e145c2f4801b0c7a038418880f100621a942258639095a0aec39a401b8c7a038431d830f0035013630a802d801e00b41fc8147009a071402a80b704f2141a05bc2cb00aa1d8428c404d81e2013430b402d801e00b408381e3001e0f5405b841f0112002418280ea816f002405b80af0bd902de07080b70e9e1772075c0e102f203aa0f1c0dd0a35041e007802d0e0e1472016c5e10c3600b408382d30ec21952083c107056608f20bcc29b086d041e18480e100370c1c1e2801b0632127c0448736805b00b429040b7879205e421e801a805b0764171400f801e00b408380b70bd2003c0168107016e078c2e540b787f2051c0e281ef016e0b2c1118568816f031405b41ef87f2051c0f1c1c503761b5a083c5e1001e18540dd808f0d36031437584570cce0104307402d801e041c01685e9001e041c016863b0fb618f205bc009000e02da016c02d03c615bc2b8830703de0024048821e83df1ddc2b641e3805a02642ca81e300120b2c3b08590805b0424062876d005a00220f1c3cd07b1058e15e8334820f003c2f081070fb61862083c5f70cae02661e2808f0136123c21887e4801f003c04c810702c615fc2e581c5020a07ca0b1c00f01321852083c00f0a2e02661fc8147013201543ca857681fb04240f7409989e614440e282d680370c1c385400f801e006c28b861501ea15fa019c2cf0f9a00ca00dc1630132178400d85688133041c00d85850b060c1c20f8089043e03f200dc10b0176076c04c87150035041e2bb86190c36041c17181d105d61c720b1c5070a2213cc28e851b060e04241e2870b093e11743c8873d0011003e00786010c7a18ec2f4830703aa1e4c252872b078a1c2a007c16303c6003c2c2836705be085c2b742df85be0f541c0421785c6160a007c2f1001e180c10b827f0bda0b7c1e180fc842f0f3410b42f18c0e17bc1e7821785ba03f61ea8008801f02e4169810b01b6085c1ea82f101fa003c36441e38a3a078c28542e3878a0b7a0f1c5071062146c0ea82de82c714442bb81e302c509e613c800885bf0c1c39242dd836e1f7216bc1090d650b460918140858f04443bf42bb87ca1f3a15cc30f10110ad61f2870485630c3c23042ad85de118214fc41b0f9d032e03580ca843f0aec1e1821e847b072c36f4219860a08f204fc2cf013d004e0ff8012818f0b14063401b803610a2027c219009d08861308220826f0a2c31140d9826e0df2051c0a301b1098e122806b05d903e6131839f01f1027e04f80d8853302243a4428985e2037c23d422d845a08ea141c2f10ea908be13186e880e30b54038420f8ad2064c2c1404584c21f1c38f822f0089082e141820a816f024434f40018002109c05b820f054504861e8812085030f942044271872e1012125c2690ec508e61828401093a089a119c0890321087e2ad8288843b071c20441fd867e0de401a41d780721c120d9c2690f7101de0898076802307f4008419b8dda15820cbc0ab0b5d064e04b87f282d3025c28341638e3a0bc4168404d84ee013208bc31705921bbc130820d085e034416f824a81171cb423b843308e211cc3998451079a0b240ea80b303721c443c3874b049e1f3c0cd816907720d4c04583ed022d056e0048612829307140f940f5820a076c0f8405383f607043d3404780a60d7201bc0f5076600841188046801300dc18580db0a8a00dc28a863304ee12cc3a981090dd60ad42be861d008205242ff80090c6a00ac3ce41498372056c347863704ae189a004c0370c6612cc084857d0a8a038404e863700121e9a01bc0370c610376070809d8d4a03742d9401583b607aa004c1e70dd60c2c13b87610e360a9c20e842105ea0fd401c83a30042064c004801506b900861db823b00420902032c06507a502660ed811b029101de0eb83a8808f08cc1d54037806e1512022c39b03f100de0b186130c66065c2be81050172135c26a821d03b6011c39c80e50202187401982a7036600dc03b81050172076c080873900660a9c0d980370e120bdc07280bd04d6084c19d8265008a027406a836d0131087626b84d50bfe)))) (q (q (ReplayFast.packedGroup 6 0x1cb423987330046041c0af860680d3008c034414f802604cc2d581a7029d01a6034851c829f2124239873302be1472022c045027b004c099c1df03d504be30281078e5a0b0c04bc3cf012d033e05980ce812f11dc23881b90e960dcc04b40f3802605aa077c1b902c503b600987a681d700840f940e780421e7206fc0130ed5032e009818e818f004c0e740c580260722057c0130395025e009881e812b004c0a7408b8026202a000c0011015017e009818c809f004c0c84045808a013c28c405780260e5c02b821c809f1cb423b84330046180c02f8751049e1fec027865a80bf1cb423b83d1062a02cc16184730e66075420982e1054607dc26d808a809f022421a8008808b18fc28c80230c060b0c3d88640805b004c11940238026005200fc383002700040e181c70b8500060008619018a00060008012801b03742bf400180020032009c0130003000400f80af0002174400fc01f004615dc0b8853e8047070402781710abd007e00f8001015e174200fc3e7037a007c011801f079a01141f382ff037a144424c81d110921c6423a84770872116c219853f0a2200840de8095022617e417580c101fe0a24166802d0c1d007e022801f020a017a00fc04507ce06f400f84e910921c6423b845b08660a2c187802d0a8101a60b9850a803f07041f382ff037a01a4161872d003e11cc23a87330e560ffc25e84b9077e1f641bf839d03f101a60e08500808b0f9c03481bd012e008c0224097837a002415b83e70786007a022c02102260bfc0de8511099a1324309853f039a0844048872d078211cc23a847701a210e437a872b08660e5424280e704320ffc06f805d03fe08fc13582750c22183c04b882d008903160e085ce80d301a430b40af8382186a011c2c1003e0ac4011408d8516183a00fc2ff0335002e2de852d0f5a157a000c00b0002004e01086148003002c30c800b0a7e06f40058001018e02bc062884908ea1cac37a843908e61bfc17f802102da15dc2fc80e109220f5c05d80ed0112044424a80670046184c079871907f60a14046818507d60d5c00f8012818f212423986ff0aee1ff428840af909211cc37f87ad0aed0006005853f0016000405780c70bf102be00580010a2206f40578613012b1cb423b8433049e022437783710c1d000600581bd000217e41588023056a1c62000c00b037a000202fc0b9092900061e7884908ee11c423a872b0872132426682ff05820c5415880230c261c6424483fb07be09ec17483e907d60254046835101da017c00081e0818f008403b40978082082c3ae400b8382002c2e7852d012e070403e855e812f01a407081c1012e003419784730dfe16f405a86e71042074410185c6812f03c43ad884d074e0ab4033807906c2002203fc2550a7101f60ef810503e1002e005804f838214b2016c04104ca031a006c1c10042172a005c1c10a0207042e78069038206f40578009001a013c00581d103ba077c3cb88410d61002e0e08203001612ec016404f838206f40578009001a0c3c145802103ce043c101800b097617140328751040e16f414983d7018204ba006c28b0382008425f84c10ba6010403e804f0cca0dd4006846300fd01f60e08021098212fc18781e700ca081c3a28293054e0aa40c5812f03fa165a016c30f03820c84032838d040e1d1414982a7005a10841d7833080d307042e64047879e0b72010c02105a61c1c3b0861680430c2c375802100d209a4041833703620a9415381090df601f40f38231083a175c01c81c1008d01f60348021061609a419b81b1001200ac0288399064a06f403e80cb000613b404b84ee819700ac0038009037a03bc09985350a6e025e1f381070fb101f604182a50df60c2c1348337021206c411886eb0382175c023406980d201f40d882770a3101f603480eb00420024065807d0072001c3ad8097078605a4351409782ee14241378179012e1a62065c0eb064a06f4001807d8042002403481c30382146c1e1807d0d6d01a606581e30042032c09e81b104ee0944375858100d21882065c021027a03ac06583f902ef07140a340cb8012024412881bd019602bc0a381c10072001c3ad8691078e05da065c00904a206f40658039000e1d6c07780af02ef15bc2ef8176827b03ac0108325037a04f40e18002827b03ac09e80210366078e0d882770c5506ce00481bd0c5a0244182821f0c5d04f601081e303de01a40d980090e7a04242c9859107ce04f20d9c261008208340de81b30876117c24282e70dd107be0f186eb0c4104ce192813283c70c942598761059604ca0d9c0910592116c21984690f3203241ee8226826706f4065800280d308341308317059202c403482fd04421c9c1ed878881d7152401086eb09661d8413b82cb0a82150c004802b04c2032c003825f0265032e0f3840f00f9008630b80cb06161bac3b0839104ee0b2c0758231004103ae06582770ec20b2c18586eb037a056c29f851107220244075846d087e039c02e860f0c2208fc0ff81af841a0104130845881d70e4410c81ff1025032e07580cb04ae185a065c6170dd609dc0d8815b0c3206bc0de851109461de423282e70c1e184406880ca835f153c27581898aa20104130806b0cd2118c34441878e0a1832075c61704ee18640de81b10a7e1eec0ad80eb093e1174251851082ff) (q (ReplayFast.packedGroup 6 0xb2c051406180420182032c4e90a72148c299406183b603f2014c4e90a9a00a429940598a9614e4157853280ab07542a64049800618ec0df85e8808f0384295809d0b35010e27284fd09e2037427d403d8012001c34e40378dd609dc1ca830b006d00ee11b815280530f3423c8166802306fc04c400b802200ec0058039008e0cbc23986ff0eb600f2008c001061e002c01d8039008e00443ad8029037e0cbc1e28783055e11cc23a809b051a17f40448129071500a607080430499004601d85eb037e00ec0238001061e004418c80890849004607080288017011c00582470c85002e02380e1001600440df80010092147419783c5059e11d414c809a809305c4023400b808e00ec005404780760004187801d0b0615a40df832f0d160f1423a84f30522026a01ec0a90c0900ee01d82b1000100ee01d803d02ba146a01ec03b003a160a01dc013007600f419784730dfe213c3cb81d103d500f6192801d021e004c327803d03d100ee192801d021e0004279803b051615e201dc72d08ee10cc009801d0dde15cc32781e908861612005c00b0bdd00a628c80690bd500463ab872c801705c42f640018016002401d804700760024000802903a20042023c0e1056e0c0419584750dea11cc3c8825d0bdd00ee01d800b8002002c009879c80230adc180832b08e61bfc008403b80120adc180832b08ea1bd43c8801d0ad1002e02380e100120adc180832b08e61bfc000800b0b4600a2008c06701ed002e352864080030024056800100120adc180832b08e61bfc005801101521772008c00b0002002415b8301065611cc14d81fb0bdd002e000803b0011000600580010602002415b832b08e61bfc14d80a90c8603b4302400b8012000402c82b706020cac07080c908e61bfc00e80550016012440b801103a204740324055803a002415b8301065611cc37f800101c2016402a806101da205c37c8089011606aa030c5d1109a0e641d382950b8d016600485cd0df2022404585a680ab0adc18085f10655012619584730dfe0a6c4074001803a160c004801d0abe1be404480010aa9011e00e858080871bfc19c403d83a21e5c28e81710a3500ee00e820e805b128c280402380921dba00ec023005a00ec00e80570996133c30d85e1007200f430883a70fde17e4157861906220154201403d80ae00b40468057007600b400e861b00460cbc23980d1041a00f430c870300fa031201ec0570bc21e0c172822e804700b41588022805b015c01e802d00861ed430985f9008e1782021c02d003a015c32880ad0bed00b601d8013007a1cc4016403d80ae186430986f90112064c2f085c300021682016c0d5003b015c00e802d0516184a016c01d00ae0c0441784750dea132c07984cf0f22178401686110076004c133831301d20e441d2820501bd00ee02b8616805b0c04065401d80ae132c07984cf004600b42d0861701de0b3c188827d01720c8c04f82310d060e4413582130482016426282b900c2038c00e806f0086085401d803c805b015c180882f08ea1bd416080f30c261e442f0861701de184c07481ff048600b414340ef80ae0c0407740f380ae18640cc884881df183c208861081ab015c30d40cb80d603e203ec3930541015e02b807d0045015e06580570046041406a86b1029216d40db85bc81ab032c02b80f3065e11dc2388475087211cc39982c100ae008c08280b9060203bc06a8047036e0f8400481d5059e1f3c06b82e9011205d40b240f586d607440f440f38bde181c157864281df17b413f836a81ab18143c285dc8197008c082801303e5032608f811900bd01de1a380f280eb035403a87f880af03d40114041820a007a011c02300ae01dc0478301037616640ab815b0082023203bc0230a21015e07f8023804601dc0fa803900ae03243ad80ca8193015c011807701921cb40778089025d03be0fa80ef001200e418781290eb104be23b8433049e1772094c2a70e8d03be3968477086608443fd822a8193008c0fd807780ee015c16183010e5a11dc21980c9011e0ec43038713037600240ab828b0bf5033e067813101dd01de03b80c900ae023c0ed83010e5a11d421c819503d5037e1f8840a8193008c03b80c90b6a07141c984048193008c2f5407780ee190c01180570e5a11dc21985ed011e1c4c0dd80090192010409b407780ae008c0d3868b0bdd015e02b81f500ee037c28d82af0a15037e02b802303f5015e28c851d0252142c03b80df065e06dc28d84730e66015c0e881b50f9d015e28580570db104a603b87850a36076c1b7850081ff008c2f040df858206b2065c72d08ee10cc16183b10d16181203bc0230a0d01a639684750872120c31f405783aa1472011c0690046015c28885f90e5a02cc1e781b908e611dc3f1845108e210cc044874b0dfa0dcc01f80cb02c2067409882d10b41015e03b802300ae144439684730e660c9406080690226186c009828301fe074414087ce80af015c06f8077804601da06fc0230c321cb4239873302be186a03bc32500ed01a601185c280af008c288404587de037a011c04500d2048c02b8129008a008c097814e8253076c0b1411d80260d04094838f023901160b480690ee201120b4c0230b51058e2078068829f008c28d41078372167a034c023008a004c3ce85ce8047004c0998069029e) (ReplayFast.packedGroup 6 0x8c0158015002e1ab4016869703021b3a00bc1550272008c0ac81150d021aac003802101f5005601180130d96005c00c8027002a04b419f8155026a1b1200ac139002900de015829d0cd9008e0118004805f00bc30c4003800614fa002c005006e005c01580130256200c1de878c806f060c0154033836e14ea017c1bf0a7d002e00385e08013076414d8473105e0b6c16c829e80031d8400482cb0001002601b8277036200cc0ad830b0952095c0738007001200bc01c86450c9206bc03581ff022e002c0c3403989461844307846500d609840d7820d01a207fc1168248806f1d841698035800e1442019c76105a613a401980350ec20b4c13b830b0952095c0c4854e806b09442924033800e03c43b082d3021a12ca017c31f00960cda016c02101a6044a00bc017000900ae00380130bc100a60038616800300dc0004025829a0002011c14b0001007e0918000803305440004017872e0002002c005015d00460158004801b0e4c000400b85de208a004c3950001001600280c6800f0014000c0090002001c00685cf004a005c35b4007800e172a004c00707f2094a003c52d003a157c2e180190b7a1d9c29640018012008c0038009000216fc00f85030a5a00442b140018a5a000400e87670abd0006296801f003a0cbc23987330b86000400384ff0aba002c022847d0b81002e00585c2803f14b42e180090052173c147801e805314b400483f90b86002c2e5401f8002172a004c52d000e00bc2de8009028e007c41b848e803f051c00483c309021402003c029000e00b42e1801f0abd001e0148007005b003401240078a5a00a40a385c3000e09cc00485d1079a00b4017c2d30ec21732016c3c304f60b1418d83070a0200b4058809106be119410d82088053170c00c85ca804b111c2e140238a5a00742e540098012003600680230eee1592011c76d0b8500362e18021001a1e9c2e8802301c202740a340238b86051c29883e7079a0f543eb84e6801b170c18480db0a5a14042de81d30019002600485c28037007430a4003803a000a00cc0050a5a001400c87810ba2006c18080050352157a00dc00500ae14b200cc005001614b200ac1550d89004607081d3012a11aa002c005038a09c2006c1b9016a206c196844502fe0022003c1dd01510016002800d000e103c0ee80110eee00da008c011000e0014009840f0036003409180230029001e002800d0052003401a8005800e17b4006802500c2001c2c18011001a009400d8019004200bc0f581d102f60014004402f8036001c28d40258036006400680070bda009401081f30212160a012c0210d6a07ac0e8881b088a10cc28d808f0199006e383800c8033001c2a5400d800e02342a540078022003400d8007059600641ea8761004706c409182cb04fa0c7403486eb108a1e6c03d804f06ca030c3ea4019801a001c1ea8011004207ac00d800585961d841658229061200640d8827d0046049c0928201000a02fc18e86eb01060092011c021004600ca012c45706ca018c0a1402386120b2c145845701b20512003c011001a006c003812300421f9c0f5810b002b013c02f80a7034a068c0d080250275001e00d800d004200540f9810b0012001c01e8022800f001c27485330792024c351401b801a006c0178035802206c4091802100762092019c03b066500be006801b0053004409187e70216022c15583ad0dd61f5200dc00d004207cc08481eb03ca003400d8039004207cc08581b1061209f418e8201104a00bc042823505f5006e006802103e6042c0048109003614cc011c5070ad21f2c081401b801200f4032400d8052004c00680150036008c0058029001a0044300863d008600cc28b401b801a04f4014400d8046003401480ed0052006c08787e68037008c00580290022022c0508601079e006a014c023009207ec014403383aa1e4c25384710866114c06740298046002c2f48601078a06dc36e40238a8e00cc01a8029002615340118015021e03d2011c0110a9200a401a80330a9a010401180ad0a4900ce2a38047006a00a400880330a7213a41e880550931011e01a802900de010e08287e6806714f427782c100a100a62a380350086011c02c804303b6030401a80110e72040407282eb017a07a40de8029023600cc004854d07ce01340448466809b046c03a87168087010c01ac053009a004c099803480470dec011404d80a60132028c0971091013604c8532808f041401440438a4a027c2a640358a4a01fc2a3401b80120c0c091800900ee0f0c01a83730172022a008c5a9013601f4084810b0022014c021813f004207ac0e885270aaa1bcc22584ad0f9e16aa008c09b0b4e0044294859f001616bc085810909f6155c07080470b620f440908399003601442d640478aae095c03c8067020e1a12008c59d0b4e026c023810b0212149c026801109ed013612b859d00f213dc1ac81b90d09011e29380c50099004622680470ab2004405140478166206c0238095812a1112062c0570b4902e60448208815b0bfc2a0829b08fd027e0ec809e815300840f640a38f261d3c25380950aa50036005863d001a18ea04fc54d0a8e0dac2a5409b81d601f603e8526809b065c005804c8133151c29c82af0a9501260058048811b002c31d407d80161692037c54d0a8e14e4224852480d3))) (q (ReplayFast.packedGroup 4 0x1d7c033805b088a004401b400b800200e4033800b008a02ac00c400b8072019c070802f079e02d40e987ad00b6111400b804700aa11c422982c90e9a1b943a5819f001600fc00f8373026200b201cc03d00ae00e4388875100a60a2c0104011816e18e2003c0070021015e003858a8037001c00d4055800e01ca018c0070061014e003806c80a3001c163400f800e003a027c0070565013600385868097001c3044049800e191a023c0070a3d0116003850c8087001c2fc4041800e163201ec0070ae900ee00385768073001c27a4037800e1932019c0070c3500be0038618805b050400b402b800e1842013c0070a7d008e00380230c2a000430b4025800200a2011c007003a14fa010c0070c1d00360038110800b00340024019800e182a00ac0070c29000e00186de8027000c3804011803a191a007c02f0bc100162028003802a004400a8021002606f4088800300260054010811103ae0014007802b003600cc33d80810ccd00560078665000a02043384005804a0012007c007003200b400a800f005500660158183002b009400380150046004c33b867b0032055433a81390cfa00dc27c80d30ce1006600a867b0056004c339817d02de19b433c8087014a19c200ac007002a00ac0c1802d001d005600a8017800e168200ac05d000e) (q (ReplayFast.packedGroup 3 0x22437c815a800300cc00580010176001c01280050052003406b82a51051000e00180250002002c05d8005001a1252001c011001e004c0278002802700940098021057e205404480010016001402840138066001c000800b01760b541eb87b3004a0014006865e8023004c019400b8016009400a400b82ba00d2003c02b004a001c00d800c800f098c002c025003500060148001002a00740028245006200341764005805200140058021000e01c400b400780020124003804b0ece0132005c025058a0054021830100460cac23986ff0f5a00ea002c0290002006c00580050051002e017800b0c06146402080b50f5a) (ReplayFast.packedGroup 0 0x9c00080050075000601280150012004401780030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13889 : (runProg 6 (evenMask 217) (s13889,get4 s13889 0) p13889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h60 h64 h72 h78 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u24 (R u23 (R u8 Z1204 8) 23) 24)
  have u20 := (R u24 (R u23 (R u8 Z1207 8) 23) 24)
  have u32 := (R u24 (R u23 (R u8 Z1209 8) 23) 24)
  have u56 := (R u24 (R u23 (R u8 Z1211 8) 23) 24)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s13889 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z1756 u38 38),(R Z3184 u64 64),(R (R Z5658 u29 29) u93 93)⟩,⟨(R u24 (R u8 Z365 8) 24),Z2155,Z3769,(R (R Z7094 u64 64) u128 128)⟩,⟨Z775,(R u45 Z2333 45),(R (R (R Z4955 u22 22) u29 29) u93 93),Z775⟩,⟨Z1323,(R u113 Z2720 113),(R (R (R Z5264 u29 29) u56 56) u93 93),Z1323⟩⟩,⟨⟨(R u1 Z44 1),Z1862,(R Z3262 u128 128),(R (R (R Z5721 u29 29) u56 56) u93 93)⟩,⟨Z501,(R u43 Z2224 43),Z3880,(R (R Z7271 u64 64) u128 128)⟩,⟨(R (R Z906 u20 20) u22 22),(R u109 (R u107 Z2420 107) 109),(R Z5019 u32 32),(R (R Z906 u20 20) u22 22)⟩,⟨Z1397,Z2815,(R (R (R (R Z5363 u20 20) u29 29) u32 32) u93 93),Z1397⟩⟩,⟨⟨(R u8 Z159 8),(R u102 Z1993 102),Z3460,(R (R (R Z5749 u29 29) u56 56) u93 93)⟩,⟨(R u107 Z557 107),(R u60 (R u43 Z2248 43) 60),(R Z4352 u22 22),(R Z7491 u92 92)⟩,⟨(R Z1038 u88 88),(R u113 Z2507 113),(R (R (R Z5139 u29 29) u78 78) u93 93),(R Z1038 u88 88)⟩,⟨Z1556,Z2952,(R Z5453 u22 22),Z1556⟩⟩,⟨⟨(R u102 Z283 102),(R u8 Z2056 8),Z3684,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u45 Z622 45),(R u45 Z2307 45),(R (R Z4552 u29 29) u93 93),(R (R (R Z7842 u64 64) u122 122) u128 128)⟩,⟨Z1254,(R u49 Z2591 49),(R Z5213 u22 22),Z1254⟩,⟨Z1617,(R (R u60 Z3075 60) u64 64),(R (R (R Z5598 u29 29) u32 32) u93 93),Z1617⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u102 Z1775 102),(R Z3208 u128 128),(R Z5665 u32 32)⟩,⟨Z459,Z2178,Z3823,(R (R Z7162 u64 64) u128 128)⟩,⟨Z813,(R u109 Z2356 109),Z4989,Z813⟩,⟨Z1341,(R u102 Z2763 102),(R Z5271 u32 32),Z1341⟩⟩,⟨⟨(R u65 Z66 65),Z1885,Z3324,(R (R Z5733 u29 29) u93 93)⟩,⟨(R Z508 u78 78),(R u107 Z2230 107),Z3884,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨Z927,(R Z2457 u16 16),(R (R Z5086 u20 20) u78 78),Z927⟩,⟨Z1404,(R Z2836 u87 87),(R (R (R Z5371 u20 20) u29 29) u93 93),Z1404⟩⟩,⟨⟨Z187,Z2018,Z3465,(R Z5772 u32 32)⟩,⟨(R Z586 u16 16),(R u60 (R u43 Z2252 43) 60),(R (R (R Z4513 u29 29) u32 32) u93 93),(R Z7578 u92 92)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u113 Z2513 113),(R (R (R (R Z5144 u29 29) u56 56) u78 78) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R Z1566 u78 78) u93 93),Z2965,(R (R (R Z5458 u22 22) u29 29) u93 93),(R (R Z1566 u78 78) u93 93)⟩⟩,⟨⟨(R u8 Z309 8),(R u102 Z2077 102),Z3710,(R (R Z6873 u64 64) u128 128)⟩,⟨(R Z693 u16 16),(R u45 Z2311 45),(R (R (R Z4910 u29 29) u78 78) u93 93),(R Z693 u16 16)⟩,⟨(R Z1305 u93 93),(R u113 Z2605 113),(R (R Z5236 u29 29) u93 93),(R Z1305 u93 93)⟩,⟨(R (R Z1672 u88 88) u92 92),(R u45 Z3111 45),(R (R Z5603 u29 29) u93 93),(R (R Z1672 u88 88) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z1815 107),(R Z3232 u64 64),(R (R (R Z5710 u29 29) u32 32) u93 93)⟩,⟨Z472,(R Z2205 u122 122),Z3860,(R (R Z7186 u16 16) u122 122)⟩,⟨(R (R Z827 u72 72) u78 78),(R u109 Z2361 109),(R (R (R Z5002 u29 29) u32 32) u93 93),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1359 u92 92) u122 122),(R u102 Z2774 102),(R Z5308 u56 56),(R (R Z1359 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z71 65),(R u109 (R u102 Z1918 102) 109),Z3433,(R (R Z5738 u29 29) u93 93)⟩,⟨(R u43 Z519 43),(R u107 Z2240 107),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩,⟨Z936,Z2479,(R (R Z5101 u22 22) u78 78),Z936⟩,⟨(R Z1410 u92 92),(R (R Z2888 u88 88) u128 128),(R Z5417 u20 20),(R Z1410 u92 92)⟩⟩,⟨⟨(R Z193 u72 72),Z2029,Z3572,(R Z5778 u32 32)⟩,⟨(R Z591 u16 16),(R u107 Z2273 107),(R (R Z4520 u29 29) u93 93),(R (R (R Z7696 u64 64) u92 92) u128 128)⟩,⟨(R Z1144 u88 88),(R u49 Z2523 49),(R (R Z5150 u32 32) u78 78),(R Z1144 u88 88)⟩,⟨Z1572,(R u43 Z3018 43),(R (R (R Z5463 u22 22) u29 29) u93 93),Z1572⟩⟩,⟨⟨Z344,Z2083,Z3719,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨Z724,(R u109 Z2317 109),(R Z4921 u20 20),Z724⟩,⟨Z1310,(R u113 Z2617 113),Z5246,Z1310⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R u109 Z3137 109),(R Z5611 u32 32),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1837,Z3252,(R (R (R Z5715 u29 29) u32 32) u93 93)⟩,⟨Z483,(R u43 Z2214 43),Z3874,(R (R Z7255 u92 92) u122 122)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2394 43) 45),(R (R (R Z5008 u29 29) u56 56) u93 93),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1372,Z2787,(R (R Z5342 u20 20) u32 32),Z1372⟩⟩,⟨⟨(R u65 Z127 65),(R u102 Z1982 102),Z3452,(R (R (R Z5743 u29 29) u56 56) u93 93)⟩,⟨(R u107 Z545 107),(R u43 Z2244 43),(R (R (R Z4325 u22 22) u29 29) u93 93),(R (R Z7443 u64 64) u128 128)⟩,⟨Z1018,(R Z2485 u128 128),(R (R (R Z5127 u29 29) u78 78) u93 93),Z1018⟩,⟨(R u60 Z1423 60),(R u49 Z2902 49),(R Z5438 u22 22),(R u60 Z1423 60)⟩⟩,⟨⟨(R u65 Z227 65),Z2044,Z3653,Z5800⟩,⟨(R Z615 u92 92),(R u45 Z2300 45),(R (R Z4536 u29 29) u93 93),(R (R (R Z7747 u64 64) u92 92) u128 128)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u49 Z2529 49),(R Z5207 u20 20),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u23 Z1592 23),(R Z3047 u124 124),(R Z5502 u22 22),(R u23 Z1592 23)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z2092,Z3762,(R (R Z6991 u64 64) u128 128)⟩,⟨(R Z749 u16 16),(R u109 Z2327 109),(R (R Z4942 u20 20) u32 32),(R Z749 u16 16)⟩,⟨Z1317,Z2667,(R (R Z5259 u29 29) u93 93),Z1317⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3158,(R (R (R Z5653 u29 29) u32 32) u93 93),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u102 Z1768 102),(R (R Z3205 u122 122) u128 128),(R (R (R Z5659 u29 29) u56 56) u93 93)⟩,⟨(R u24 (R u8 Z369 8) 24),Z2175,Z3771,(R Z7097 u92 92)⟩,⟨Z776,(R u45 Z2335 45),(R Z4961 u22 22),Z776⟩,⟨Z1327,(R u113 Z2725 113),(R (R Z5266 u29 29) u93 93),Z1327⟩⟩,⟨⟨(R u65 Z62 65),Z1863,Z3263,(R (R Z5723 u29 29) u93 93)⟩,⟨Z505,(R u43 Z2225 43),Z3881,(R (R (R Z7292 u64 64) u122 122) u128 128)⟩,⟨Z920,(R u109 (R u107 Z2421 107) 109),Z5045,Z920⟩,⟨Z1398,Z2818,(R (R (R Z5366 u20 20) u29 29) u93 93),Z1398⟩⟩,⟨⟨Z175,(R u102 Z1995 102),Z3462,(R (R Z5752 u29 29) u93 93)⟩,⟨(R u107 Z558 107),(R u43 Z2249 43),(R (R Z4428 u29 29) u93 93),(R (R Z7500 u64 64) u128 128)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u113 Z2508 113),(R (R (R Z5141 u29 29) u78 78) u93 93),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1558,(R u60 Z2958 60),(R (R (R (R Z5454 u22 22) u29 29) u32 32) u93 93),Z1558⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R u8 Z2058 8),Z3688,(R Z6773 u16 16)⟩,⟨(R u109 Z657 109),(R u45 Z2308 45),Z4666,(R u109 Z657 109)⟩,⟨(R Z1279 u29 29),(R u113 Z2602 113),(R Z5217 u22 22),(R Z1279 u29 29)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R u60 Z3077 60) u64 64),(R (R Z5599 u29 29) u93 93),(R (R Z1620 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1781,(R Z3209 u122 122),(R Z5667 u32 32)⟩,⟨Z460,(R Z2202 u122 122),Z3830,(R (R (R Z7172 u64 64) u122 122) u128 128)⟩,⟨Z822,(R u109 (R u102 Z2357 102) 109),(R (R Z4991 u29 29) u93 93),Z822⟩,⟨Z1350,Z2771,(R Z5272 u32 32),Z1350⟩⟩,⟨⟨(R u65 Z68 65),Z1888,Z3339,(R (R (R Z5734 u29 29) u56 56) u93 93)⟩,⟨(R Z510 u78 78),(R u107 Z2233 107),Z3885,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨Z930,(R (R Z2458 u16 16) u64 64),(R (R Z5089 u22 22) u78 78),Z930⟩,⟨(R Z1407 u92 92),(R Z2839 u87 87),(R (R (R Z5372 u20 20) u29 29) u93 93),(R Z1407 u92 92)⟩⟩,⟨⟨(R Z188 u72 72),Z2020,Z3467,(R Z5773 u32 32)⟩,⟨(R Z587 u16 16),(R u107 Z2269 107),(R (R (R Z4514 u29 29) u32 32) u93 93),(R (R (R Z7596 u64 64) u92 92) u128 128)⟩,⟨Z1126,(R u113 Z2516 113),(R (R (R Z5146 u29 29) u78 78) u93 93),Z1126⟩,⟨(R (R Z1568 u78 78) u93 93),Z2999,(R (R (R Z5459 u22 22) u29 29) u93 93),(R (R Z1568 u78 78) u93 93)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R u102 Z2078 102),Z3713,(R (R (R Z6883 u64 64) u122 122) u128 128)⟩,⟨(R Z694 u16 16),(R u109 Z2313 109),(R (R Z4911 u32 32) u78 78),(R Z694 u16 16)⟩,⟨(R Z1306 u93 93),(R u113 Z2613 113),Z5241,(R Z1306 u93 93)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R u45 Z3113 45),(R (R (R Z5604 u29 29) u56 56) u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z1827 107),(R Z3234 u64 64),(R (R (R Z5711 u29 29) u32 32) u93 93)⟩,⟨Z475,(R Z2206 u122 122),Z3861,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨(R (R Z829 u72 72) u78 78),(R u109 (R u102 Z2363 102) 109),(R (R Z5003 u29 29) u93 93),(R (R Z829 u72 72) u78 78)⟩,⟨Z1360,Z2775,(R Z5309 u56 56),Z1360⟩⟩,⟨⟨(R u65 Z115 65),(R u109 (R u102 Z1924 102) 109),Z3434,(R (R (R Z5739 u29 29) u56 56) u93 93)⟩,⟨(R u43 Z522 43),(R u107 Z2241 107),(R Z4194 u22 22),(R (R (R Z7369 u16 16) u64 64) u128 128)⟩,⟨Z971,(R Z2482 u128 128),(R (R (R Z5116 u29 29) u78 78) u93 93),Z971⟩,⟨(R Z1411 u92 92),(R (R Z2890 u88 88) u128 128),(R Z5431 u22 22),(R Z1411 u92 92)⟩⟩,⟨⟨(R u65 Z221 65),Z2032,Z3575,(R Z5782 u32 32)⟩,⟨Z602,(R u107 Z2275 107),(R (R Z4528 u29 29) u93 93),(R (R Z7711 u64 64) u128 128)⟩,⟨(R Z1147 u88 88),(R u49 Z2524 49),(R Z5195 u20 20),(R Z1147 u88 88)⟩,⟨(R u23 Z1589 23),(R u107 Z3037 107),(R Z5476 u22 22),(R u23 Z1589 23)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R u102 Z2086 102),Z3758,(R (R Z6945 u64 64) u128 128)⟩,⟨(R Z746 u16 16),(R u109 Z2322 109),(R (R Z4926 u29 29) u93 93),(R Z746 u16 16)⟩,⟨Z1311,Z2628,(R (R Z5247 u29 29) u93 93),Z1311⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R u109 Z3139 109),(R Z5612 u32 32),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1847,(R Z3258 u128 128),(R (R (R Z5716 u29 29) u32 32) u93 93)⟩,⟨Z489,(R u43 Z2221 43),Z3875,(R (R (R Z7256 u64 64) u92 92) u128 128)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 (R u43 Z2395 43) 45),(R (R Z5010 u29 29) u93 93),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1383,Z2804,(R Z5351 u20 20),Z1383⟩⟩,⟨⟨(R u65 Z130 65),(R u102 Z1990 102),Z3454,(R (R Z5745 u29 29) u93 93)⟩,⟨(R u107 Z548 107),(R u60 (R u43 Z2245 43) 60),(R (R (R Z4326 u22 22) u29 29) u93 93),(R (R (R Z7452 u64 64) u92 92) u128 128)⟩,⟨Z1019,(R Z2486 u128 128),(R (R Z5128 u32 32) u78 78),Z1019⟩,⟨(R u60 Z1429 60),(R u113 Z2934 113),(R Z5442 u22 22),(R u60 Z1429 60)⟩⟩,⟨⟨(R u65 Z231 65),Z2048,Z3654,(R Z5813 u56 56)⟩,⟨(R Z616 u92 92),(R u45 Z2301 45),(R (R (R Z4537 u29 29) u56 56) u93 93),(R (R (R Z7753 u64 64) u92 92) u128 128)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R u113 Z2551 113),(R Z5209 u22 22),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z1604,(R u60 Z3061 60),(R (R Z5505 u22 22) u56 56),Z1604⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R u45 (R u43 Z2103 43) 45),Z3763,(R (R (R Z7000 u64 64) u92 92) u128 128)⟩,⟨Z758,(R u109 Z2328 109),(R Z4950 u20 20),Z758⟩,⟨Z1320,Z2673,(R (R Z5261 u29 29) u93 93),Z1320⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z3180 u64 64),(R (R Z5654 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u102 Z1769 102),(R (R Z3206 u122 122) u128 128),(R (R Z5661 u29 29) u93 93)⟩,⟨(R u65 Z437 65),Z2176,Z3810,(R (R (R Z7136 u64 64) u92 92) u128 128)⟩,⟨Z809,(R u45 Z2336 45),(R (R Z4962 u22 22) u56 56),Z809⟩,⟨Z1338,(R (R (R Z2757 u22 22) u38 38) u56 56),(R (R Z5267 u29 29) u93 93),Z1338⟩⟩,⟨⟨(R u65 Z63 65),Z1875,Z3321,(R (R Z5724 u29 29) u93 93)⟩,⟨(R Z506 u78 78),(R u107 Z2228 107),Z3882,(R Z7300 u16 16)⟩,⟨Z921,Z2435,(R (R (R Z5062 u29 29) u78 78) u93 93),Z921⟩,⟨Z1399,Z2819,(R (R (R Z5368 u20 20) u29 29) u93 93),Z1399⟩⟩,⟨⟨Z181,Z1996,Z3463,(R Z5759 u32 32)⟩,⟨Z565,(R u60 (R u43 Z2250 43) 60),(R (R Z4470 u29 29) u93 93),(R (R (R Z7530 u64 64) u92 92) u128 128)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u113 Z2509 113),(R (R (R Z5142 u29 29) u78 78) u93 93),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1560,(R u60 Z2959 60),(R (R (R Z5455 u22 22) u29 29) u93 93),Z1560⟩⟩,⟨⟨Z300,(R u8 Z2067 8),Z3707,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R u109 Z659 109),(R u45 Z2309 45),(R (R Z4905 u20 20) u78 78),(R u109 Z659 109)⟩,⟨(R Z1301 u93 93),(R u113 Z2603 113),(R (R Z5218 u22 22) u56 56),(R Z1301 u93 93)⟩,⟨(R (R Z1624 u87 87) u93 93),Z3105,(R (R Z5601 u29 29) u93 93),(R (R Z1624 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u43 Z1789 43),(R (R Z3210 u122 122) u128 128),(R Z5670 u32 32)⟩,⟨Z466,Z2203,Z3854,(R Z7173 u16 16)⟩,⟨(R (R Z824 u72 72) u78 78),(R u109 Z2358 109),(R Z4992 u32 32),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R Z1355 u92 92) u122 122),(R u102 Z2772 102),(R (R Z5273 u32 32) u56 56),(R (R Z1355 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z69 65),Z1890,Z3417,(R (R Z5736 u29 29) u93 93)⟩,⟨(R Z511 u78 78),(R u107 Z2238 107),Z3886,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z933,(R (R Z2459 u16 16) u64 64),(R (R (R (R Z5091 u22 22) u29 29) u78 78) u93 93),Z933⟩,⟨(R Z1408 u92 92),Z2869,(R Z5401 u20 20),(R Z1408 u92 92)⟩⟩,⟨⟨(R Z189 u72 72),Z2021,Z3491,(R (R Z5775 u32 32) u56 56)⟩,⟨(R Z588 u16 16),(R u107 Z2270 107),(R (R (R Z4515 u29 29) u32 32) u93 93),(R (R Z7611 u64 64) u128 128)⟩,⟨Z1138,(R u113 Z2518 113),(R (R (R Z5147 u29 29) u78 78) u93 93),Z1138⟩,⟨(R (R Z1569 u78 78) u93 93),(R u60 (R u43 Z3005 43) 60),(R (R (R (R Z5460 u22 22) u29 29) u56 56) u93 93),(R (R Z1569 u78 78) u93 93)⟩⟩,⟨⟨(R u23 Z320 23),Z2080,Z3715,(R (R Z6916 u64 64) u128 128)⟩,⟨(R Z695 u16 16),(R u109 Z2315 109),(R Z4919 u78 78),(R Z695 u16 16)⟩,⟨Z1307,(R u113 Z2614 113),(R Z5243 u56 56),Z1307⟩,⟨(R (R Z1674 u92 92) u128 128),(R u45 Z3119 45),(R (R Z5606 u29 29) u93 93),(R (R Z1674 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z1828 107),(R Z3236 u64 64),(R (R (R Z5712 u29 29) u32 32) u93 93)⟩,⟨Z477,(R u43 Z2212 43),Z3863,(R (R Z7201 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 (R u43 Z2383 43) 45),(R (R Z5006 u29 29) u93 93),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1363,(R u102 Z2776 102),Z5312,Z1363⟩⟩,⟨⟨(R u65 Z117 65),(R u102 Z1970 102),Z3439,(R (R Z5741 u29 29) u93 93)⟩,⟨(R u43 Z531 43),Z2242,(R Z4196 u22 22),(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨(R Z985 u87 87),Z2483,(R Z5125 u78 78),(R Z985 u87 87)⟩,⟨Z1416,(R (R Z2891 u88 88) u128 128),(R (R (R Z5432 u22 22) u29 29) u93 93),Z1416⟩⟩,⟨⟨(R u65 Z225 65),Z2041,Z3620,(R (R Z5784 u32 32) u56 56)⟩,⟨(R Z612 u92 92),(R u107 Z2277 107),(R (R Z4530 u29 29) u93 93),(R (R (R Z7732 u64 64) u122 122) u128 128)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R u49 Z2527 49),(R (R (R Z5197 u20 20) u29 29) u93 93),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u23 Z1590 23),(R u107 Z3042 107),(R Z5480 u22 22),(R u23 Z1590 23)⟩⟩,⟨⟨(R Z348 u72 72),(R u102 Z2087 102),Z3759,(R (R Z6958 u64 64) u128 128)⟩,⟨(R Z747 u16 16),(R u109 Z2325 109),(R Z4927 u32 32),(R Z747 u16 16)⟩,⟨Z1314,Z2661,(R Z5248 u32 32),Z1314⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u109 Z3143 109),(R Z5615 u32 32),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1853,(R Z3260 u128 128),(R (R Z5719 u29 29) u93 93)⟩,⟨Z499,(R u43 Z2222 43),Z3876,(R Z7263 u122 122)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u107 Z2409 107) 109),(R (R Z5011 u29 29) u93 93),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1384,(R u23 Z2805 23),(R (R (R Z5352 u20 20) u29 29) u93 93),Z1384⟩⟩,⟨⟨Z139,(R u102 Z1991 102),Z3456,(R (R Z5746 u29 29) u93 93)⟩,⟨(R u107 Z551 107),(R u43 Z2246 43),(R (R (R Z4327 u22 22) u29 29) u93 93),(R (R Z7467 u64 64) u128 128)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u49 Z2505 49),(R Z5137 u78 78),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1519,(R u113 Z2937 113),(R (R (R Z5443 u22 22) u29 29) u93 93),Z1519⟩⟩,⟨⟨Z247,Z2049,Z3680,(R Z5848 u56 56)⟩,⟨(R Z617 u92 92),(R u45 Z2305 45),(R (R (R Z4540 u29 29) u56 56) u93 93),(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R u113 Z2554 113),(R Z5210 u22 22),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z1605,(R u60 Z3067 60),(R (R Z5587 u29 29) u93 93),Z1605⟩⟩,⟨⟨(R u8 Z354 8),(R u109 (R u107 Z2129 107) 109),Z3764,(R (R (R Z7036 u64 64) u122 122) u128 128)⟩,⟨Z772,(R u45 Z2330 45),(R Z4951 u20 20),Z772⟩,⟨Z1321,(R Z2675 u124 124),(R (R Z5262 u29 29) u93 93),Z1321⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z3181 u64 64),(R (R Z5656 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u102 Z1774 102),(R (R Z3207 u122 122) u128 128),(R (R Z5662 u29 29) u93 93)⟩,⟨(R u65 Z440 65),Z2177,Z3813,(R (R Z7144 u64 64) u128 128)⟩,⟨Z810,(R u45 Z2339 45),(R (R Z4980 u29 29) u93 93),Z810⟩,⟨Z1339,Z2762,(R Z5270 u32 32),Z1339⟩⟩,⟨⟨(R u65 Z64 65),Z1884,Z3322,(R (R Z5732 u29 29) u93 93)⟩,⟨(R Z507 u78 78),(R u107 Z2229 107),Z3883,(R (R Z7305 u16 16) u122 122)⟩,⟨Z922,(R Z2456 u64 64),(R (R (R (R Z5077 u20 20) u29 29) u78 78) u93 93),Z922⟩,⟨Z1403,Z2821,(R (R (R (R Z5369 u20 20) u29 29) u56 56) u93 93),Z1403⟩⟩,⟨⟨Z182,Z2017,Z3464,(R Z5769 u32 32)⟩,⟨Z573,(R u43 Z2251 43),(R (R Z4472 u29 29) u93 93),(R (R Z7545 u64 64) u128 128)⟩,⟨(R (R Z1090 u87 87) u93 93),(R u113 Z2512 113),(R (R (R Z5143 u29 29) u78 78) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1563,(R u60 Z2962 60),(R (R (R Z5457 u22 22) u29 29) u93 93),Z1563⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R u102 Z2076 102),Z3708,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩,⟨(R Z692 u16 16),(R u45 Z2310 45),(R (R Z4906 u22 22) u78 78),(R Z692 u16 16)⟩,⟨(R Z1302 u93 93),(R u113 Z2604 113),(R Z5221 u22 22),(R Z1302 u93 93)⟩,⟨Z1654,(R u45 Z3108 45),(R (R Z5602 u29 29) u93 93),Z1654⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u43 Z1804 43),Z3211,(R (R (R Z5708 u29 29) u32 32) u93 93)⟩,⟨Z471,(R Z2204 u122 122),Z3859,(R (R Z7178 u16 16) u92 92)⟩,⟨(R (R Z825 u72 72) u78 78),(R u109 (R u102 Z2360 102) 109),Z5000,(R (R Z825 u72 72) u78 78)⟩,⟨(R (R Z1356 u92 92) u122 122),Z2773,(R Z5275 u32 32),(R (R Z1356 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z70 65),(R u45 Z1904 45),Z3432,(R (R Z5737 u29 29) u93 93)⟩,⟨Z512,(R u107 Z2239 107),(R (R Z4080 u29 29) u93 93),(R (R Z7343 u16 16) u92 92)⟩,⟨Z934,(R (R Z2460 u16 16) u64 64),(R (R Z5096 u22 22) u78 78),Z934⟩,⟨(R Z1409 u92 92),Z2872,(R Z5410 u20 20),(R Z1409 u92 92)⟩⟩,⟨⟨(R Z192 u72 72),Z2022,Z3559,(R Z5777 u32 32)⟩,⟨(R Z590 u16 16),(R u107 Z2272 107),(R (R (R Z4516 u29 29) u32 32) u93 93),(R (R (R Z7632 u64 64) u122 122) u128 128)⟩,⟨(R Z1143 u88 88),(R u113 Z2521 113),(R (R Z5148 u32 32) u78 78),(R Z1143 u88 88)⟩,⟨(R (R Z1570 u78 78) u93 93),(R u60 (R u43 Z3009 43) 60),(R (R (R Z5462 u22 22) u29 29) u93 93),(R (R Z1570 u78 78) u93 93)⟩⟩,⟨⟨Z341,Z2081,Z3716,(R Z6926 u16 16)⟩,⟨(R Z697 u16 16),(R u109 Z2316 109),(R Z4920 u78 78),(R Z697 u16 16)⟩,⟨Z1309,(R u113 Z2616 113),Z5245,Z1309⟩,⟨(R (R Z1675 u88 88) u128 128),(R u109 Z3134 109),(R (R Z5607 u29 29) u93 93),(R (R Z1675 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1833,Z3237,(R (R (R (R Z5713 u29 29) u32 32) u56 56) u93 93)⟩,⟨Z478,(R u43 Z2213 43),Z3866,(R (R Z7226 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 (R u43 Z2393 43) 45),(R (R Z5007 u29 29) u93 93),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1371,(R u102 Z2780 102),(R (R (R (R Z5316 u20 20) u22 22) u29 29) u93 93),Z1371⟩⟩,⟨⟨(R u65 Z126 65),(R u102 Z1981 102),Z3451,(R (R Z5742 u29 29) u93 93)⟩,⟨(R u43 Z532 43),(R u43 Z2243 43),(R (R Z4212 u29 29) u93 93),(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128)⟩,⟨(R Z988 u87 87),(R Z2484 u128 128),(R Z5126 u78 78),(R Z988 u87 87)⟩,⟨(R u60 Z1417 60),(R (R Z2892 u88 88) u128 128),(R Z5437 u22 22),(R u60 Z1417 60)⟩⟩,⟨⟨(R u65 Z226 65),Z2043,Z3637,(R Z5788 u32 32)⟩,⟨(R Z614 u92 92),(R u45 Z2299 45),(R (R Z4532 u29 29) u93 93),(R (R (R Z7740 u64 64) u92 92) u128 128)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R u49 Z2528 49),(R Z5206 u20 20),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z1591,(R u107 Z3044 107),(R Z5493 u22 22),Z1591⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u102 Z2089 102),Z3760,(R (R Z6970 u64 64) u128 128)⟩,⟨(R Z748 u16 16),(R u109 Z2326 109),(R (R (R Z4941 u20 20) u29 29) u93 93),(R Z748 u16 16)⟩,⟨Z1316,Z2666,(R (R (R Z5258 u29 29) u32 32) u93 93),Z1316⟩,⟨(R u49 (R u1 Z1694 1) 49),(R u109 Z3145 109),(R Z5616 u32 32),(R u49 (R u1 Z1694 1) 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1859,(R Z3261 u128 128),(R (R Z5720 u29 29) u93 93)⟩,⟨Z500,(R u43 Z2223 43),Z3878,(R (R Z7264 u64 64) u128 128)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2419 107) 109),(R Z5016 u32 32),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1385,(R u23 Z2807 23),(R Z5361 u20 20),Z1385⟩⟩,⟨⟨Z141,(R u102 Z1992 102),Z3458,(R (R (R Z5748 u29 29) u56 56) u93 93)⟩,⟨(R u107 Z554 107),(R u43 Z2247 43),(R Z4350 u22 22),(R (R (R Z7488 u64 64) u122 122) u128 128)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u113 Z2506 113),(R (R (R (R Z5138 u29 29) u32 32) u78 78) u93 93),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1538,(R u60 Z2947 60),(R Z5449 u22 22),Z1538⟩⟩,⟨⟨(R u8 Z249 8),Z2054,Z3683,(R (R (R Z6290 u16 16) u64 64) u128 128)⟩,⟨Z618,(R u45 Z2306 45),(R (R Z4548 u29 29) u93 93),(R (R (R Z7796 u64 64) u122 122) u128 128)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R u113 Z2558 113),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z1608,(R (R u60 Z3073 60) u64 64),Z5596,Z1608⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R u109 (R u107 Z2139 107) 109),Z3765,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨Z773,(R u45 Z2332 45),(R Z4954 u22 22),Z773⟩,⟨Z1322,(R u49 Z2682 49),(R (R Z5263 u29 29) u93 93),Z1322⟩,⟨Z1731,(R Z3182 u64 64),(R (R Z5657 u29 29) u93 93),Z1731⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13889 ok13889)
