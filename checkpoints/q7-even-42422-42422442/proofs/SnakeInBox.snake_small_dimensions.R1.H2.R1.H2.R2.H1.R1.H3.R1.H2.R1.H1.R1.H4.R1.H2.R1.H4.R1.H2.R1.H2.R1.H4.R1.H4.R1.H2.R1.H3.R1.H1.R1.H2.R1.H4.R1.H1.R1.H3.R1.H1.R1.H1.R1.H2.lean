import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s17262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791188308672558) (lf 57349) (lf 57349)) (node (lf 34638307680295) (lf 140753863868476) (lf 34638307680295) (lf 34638307680295)) (lf 15369543845) (lf 3440993)) (node (node (lf 1207006482449645572) (lf 8560036922513145774088) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 4362592311) (lf 110620845065368920025317422) (lf 12482797626)) (node (node (lf 1400995) (lf 140748226936846) (lf 1400995) (lf 1400995)) (lf 119311039013061) (lf 991351) (lf 7379562404179991855128)) (node (node (lf 26941189349415) (lf 747687702123823140) (lf 26941189349415) (lf 26941189349415)) (lf 1777815) (lf 3277077) (lf 113262583201856))) (node (node (node (lf 1089541) (lf 900825485033406528) (lf 1089541) (lf 1089541)) (lf 9076653869361651925142) (lf 62129453998121) (lf 3195245)) (node (node (lf 5436219401) (lf 7674674271766769500168) (lf 5436219401) (lf 5436219401)) (lf 1441187619047702584) (lf 13577312605488510795824) (lf 107215269298240)) (node (node (lf 100066766635142) (lf 1044925284241702948) (lf 100066766635142) (lf 100066766635142)) (lf 59928820162629) (lf 136905775554793) (lf 688168)) (node (node (lf 61027123585063) (lf 140748628918310) (lf 61027123585063) (lf 61027123585063)) (lf 16711884953) (lf 3162411) (lf 131955220676686))) (node (node (node (lf 2617319431) (lf 17180549180) (lf 2617319431) (lf 2617319431)) (lf 12416639129) (lf 1117024664621449416) (lf 3506547)) (node (node (lf 1220741) (lf 9002947931467330224136) (lf 1220741) (lf 1220741)) (lf 565315) (lf 141303419347153) (lf 13087244372)) (node (node (lf 26940786647049) (lf 855780696961564720) (lf 26940786647049) (lf 26940786647049)) (lf 53331750412365) (lf 68727732084797) (lf 1409148)) (node (node (lf 16107577516) (lf 7674701315354766327856) (lf 16107577516) (lf 16107577516)) (lf 106994141370981130044981282) (lf 3195197) (lf 11543412776))) (node (node (node (lf 110511187370117) (lf 855771899257929736) (lf 110511187370117) (lf 110511187370117)) (lf 34638576050203) (lf 13429788193594314408036) (lf 3506557)) (node (node (lf 101715631349897) (lf 134151156957196) (lf 101715631349897) (lf 101715631349897)) (lf 6912811079) (lf 135256306770098) (lf 10201333784)) (node (node (lf 129205167038635) (lf 1044939577892864062) (lf 129205167038635) (lf 129205167038635)) (lf 16107839688) (lf 3187075) (lf 12214501430)) (node (node (lf 16443187379) (lf 1153052358839484472) (lf 16443187379) (lf 16443187379)) (lf 7047258149) (lf 3408201) (lf 136347495694376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559559241774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015777091751) (lf 1153049061915164752) (lf 105015777091751) (lf 105015777091751)) (lf 7449927751) (lf 3539297)) (node (node (lf 113259295359110) (lf 6789194527430081380360) (lf 113259295359110) (lf 113259295359110)) (lf 4228309039) (lf 1080995317913796814) (lf 13826023502)) (node (node (lf 10773348921001831055364) (lf 140747018305550) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 119310502109321) (lf 974903) (lf 900803494800850968)) (node (node (lf 34637904994343) (lf 8560081973902582349860) (lf 34637904994343) (lf 34637904994343)) (lf 6510288981) (lf 3490073) (lf 136352327729216))) (node (node (node (lf 2483134469) (lf 105561438388288) (lf 2483134469) (lf 2483134469)) (lf 35737953558569) (lf 108807456308923179341512744) (lf 3342701)) (node (node (lf 3422724115) (lf 9002839845076273135624) (lf 3422724115) (lf 3422724115)) (lf 106115691389105) (lf 141303419363565) (lf 107215269625920)) (node (node (lf 1035927981061849222) (lf 828753601639153702) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1695823) (lf 141303956185305) (lf 1015848)) (node (node (lf 35737416622121) (lf 8707664936990316838954) (lf 35737416622121) (lf 35737416622121)) (lf 193520556769360) (lf 3178801) (lf 16107044948))) (node (node (node (lf 11208302727) (lf 140746615259144) (lf 11208302727) (lf 11208302727)) (lf 12953526425) (lf 7449960491) (lf 3277173)) (node (node (lf 12282159251) (lf 1153055654153191432) (lf 12282159251) (lf 12282159251)) (lf 46734412161093) (lf 141303419314353) (lf 1117024662070427760)) (node (node (lf 57727112224777) (lf 855781796473192498) (lf 57727112224777) (lf 57727112224777)) (lf 53331750395977) (lf 1711436586065756220) (lf 13422362670)) (node (node (lf 11289920815357227327522) (lf 1153049059767681072) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1876163) (lf 3350935) (lf 6442827816))) (node (node (node (lf 109961364447366) (lf 140748226887688) (lf 109961364447366) (lf 109961364447366)) (lf 12752216242) (lf 132507057873069) (lf 3408255)) (node (node (lf 7969822190145161576584) (lf 140749299908620) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 57729259987013) (lf 68727329415253) (lf 819738698689347608)) (node (node (lf 1053944578930204834) (lf 140750240350270) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12544308436063486623812) (lf 3285391) (lf 12214829110)) (node (node (lf 12416491669) (lf 140750642249788) (lf 12416491669) (lf 12416491669)) (lf 7852564549) (lf 3391829) (lf 864793394579767354)))) (node (node (node (node (lf 1597573) (lf 131948912312366) (lf 1597573) (lf 1597573)) (node (lf 105015642841255) (lf 1153051262549065832) (lf 105015642841255) (lf 105015642841255)) (lf 15638257863) (lf 3309923)) (node (node (lf 1006739465) (lf 7674638242969750470664) (lf 1006739465) (lf 1006739465)) (lf 12886466746) (lf 62129856946225) (lf 5637472291)) (node (node (lf 1026915284114751620) (lf 1153055654555844622) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8560262142083443769540) (lf 16577880247) (lf 1409064)) (node (node (lf 61027123601455) (lf 1153022670682914852) (lf 61027123601455) (lf 61027123601455)) (lf 6510288969) (lf 3195173) (lf 13422559304))) (node (node (node (lf 4630814725) (lf 1080969471202164800) (lf 4630814725) (lf 4630814725)) (lf 66524279136297) (lf 136905372803301) (lf 3375473)) (node (node (lf 1220629) (lf 140746615652360) (lf 1220629) (lf 1220629)) (lf 141300197744801) (lf 132507192074449) (lf 109964250021960)) (node (node (lf 57727112241189) (lf 801734202898137130) (lf 57727112241189) (lf 57727112241189)) (lf 12322920481182758518798) (lf 9445854497302812229816) (lf 12886310976)) (node (node (lf 7583703087) (lf 7231952435987167510576) (lf 7583703087) (lf 7583703087)) (lf 193520556769360) (lf 3227955) (lf 16643981408))) (node (node (node (lf 11208417415) (lf 1152999579059339272) (lf 11208417415) (lf 11208417415)) (lf 1116998273120780440) (lf 16040943787) (lf 3424633)) (node (node (lf 10330428896601853558792) (lf 91270202834956) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 97926681115941660810297348) (lf 9445818464106941382832) (lf 11543969816)) (node (node (lf 57728185999369) (lf 855785095008075832) (lf 57728185999369) (lf 57728185999369)) (lf 7583965261) (lf 210014909087806) (lf 16107044910)) (node (node (lf 12282388627) (lf 1062947375842558002) (lf 12282388627) (lf 12282388627)) (lf 1990891) (lf 3506497) (lf 1116992771199516712))) (node (node (node (lf 1812045835) (lf 738665109706276872) (lf 1812045835) (lf 1812045835)) (lf 173727132655674) (lf 1080994218402152620) (lf 3539327)) (node (node (lf 12953329817) (lf 140753058463756) (lf 12953329817) (lf 12953329817)) (lf 57729796874249) (lf 13724936103172250681444) (lf 900814493675225112)) (node (node (lf 130304007577771) (lf 1062963872007028816) (lf 130304007577771) (lf 130304007577771)) (lf 974937) (lf 3178765) (lf 113262180548666)) (node (node (lf 134152768077988) (lf 140751447654460) (lf 134152768077988) (lf 134152768077988)) (lf 16443580645) (lf 3424599) (lf 11543412812)))) (node (node (node (node (lf 1204363) (lf 7379562422871689527354) (lf 1204363) (lf 1204363)) (node (lf 135801968418983) (lf 1153055660864077932) (lf 135801968418983) (lf 135801968418983)) (lf 15503777959) (lf 3260777)) (node (node (lf 5436219407) (lf 7674647250169005228040) (lf 5436219407) (lf 5436219407)) (lf 35738356260913) (lf 62129722695761) (lf 107215269134382)) (node (node (lf 88859811084653856798556166) (lf 828752502127525924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8560262142083443753096) (lf 13872496543863466164312) (lf 12885426216)) (node (node (lf 61026049810471) (lf 8560081975002093977638) (lf 61026049810471) (lf 61026049810471)) (lf 5973286937) (lf 3326245) (lf 786508))) (node (node (node (lf 11074183301) (lf 113258019946574) (lf 11074183301) (lf 11074183301)) (lf 66524816023577) (lf 1117024664621465828) (lf 3506545)) (node (node (lf 1243039678253408260) (lf 1153029265873731592) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 869299194036617376) (lf 132507191877809) (lf 13087244364)) (node (node (lf 31338833174537) (lf 140748898172970) (lf 31338833174537) (lf 31338833174537)) (lf 130855844044942) (lf 1024123) (lf 1409108)) (node (node (lf 7583834161) (lf 855780690384879664) (lf 7583834161) (lf 7583834161)) (lf 827427) (lf 3522871) (lf 16644014200))) (node (node (node (lf 2751668233) (lf 747685508200841224) (lf 2751668233) (lf 2751668233)) (lf 34638710399003) (lf 68727060930661) (lf 3219847)) (node (node (lf 10330573028832560971784) (lf 10737909772) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1026930679425286276) (lf 8255332403) (lf 109961363914776)) (node (node (lf 10994736874783047434250) (lf 114359947362364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7584096337) (lf 17249009856) (lf 105565330604086)) (node (node (lf 133603213631667) (lf 1062950674377441336) (lf 133603213631667) (lf 133603213631667)) (lf 1876069) (lf 3227973) (lf 1116998268757737512))) (node (node (node (lf 5033517067) (lf 6494001586253917896712) (lf 5033517067) (lf 5033517067)) (lf 1564735) (lf 7584211051) (lf 1597486)) (node (node (lf 352291) (lf 738678309348737038) (lf 352291) (lf 352291)) (lf 114912455614661) (lf 16712114419) (lf 864774695634190360)) (node (node (lf 1062946280693907620) (lf 140753058922600) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 974871) (lf 3457297) (lf 136351925076026)) (node (node (lf 1499191) (lf 1071986461069115452) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 3473755) (lf 11543740500))))) (node (node (node (node (node (lf 90117) (lf 100062001020974) (lf 90117) (lf 90117)) (node (lf 93696104730989123407757334) (lf 8560226103384309628990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892455) (lf 3473761)) (node (node (lf 1171471) (lf 1153012773199069192) (lf 1171471) (lf 1171471)) (lf 4362592303) (lf 132507192090831) (lf 12886237248)) (node (node (lf 1466531) (lf 1153011674090078222) (lf 1466531) (lf 1466531)) (lf 128107132035269) (lf 8121147447) (lf 864774697781821464)) (node (node (lf 34637904994347) (lf 8560036937906308562980) (lf 34637904994347) (lf 34637904994347)) (lf 2023623) (lf 3375385) (lf 12885590080))) (node (node (node (lf 872488965) (lf 927847081589702720) (lf 872488965) (lf 872488965)) (lf 9076626847213796245654) (lf 66527500509225) (lf 3244397)) (node (node (lf 1225023082331226124) (lf 8560117987306438590472) (lf 1225023082331226124) (lf 1225023082331226124)) (lf 1441187619047702576) (lf 13577312605488242360368) (lf 107215269396544)) (node (node (lf 126456052375714) (lf 1062939682751217700) (lf 126456052375714) (lf 126456052375714)) (lf 44535388872717) (lf 141303956300009) (lf 786472)) (node (node (lf 61026049777679) (lf 1153049059096592422) (lf 61026049777679) (lf 61026049777679)) (lf 136354006106264) (lf 3195179) (lf 136353267253326))) (node (node (node (lf 2617368583) (lf 87970057125896) (lf 2617368583) (lf 2617368583)) (lf 16711622839) (lf 1925227) (lf 3178869)) (node (node (lf 3691192343) (lf 1153035862943596552) (lf 3691192343) (lf 3691192343)) (lf 1614019) (lf 141303419347121) (lf 131954482479200)) (node (node (lf 57727649128485) (lf 936845490254381104) (lf 57727649128485) (lf 57727649128485)) (lf 62127843434573) (lf 68727732019261) (lf 12214255662)) (node (node (lf 131954281685164) (lf 8560145030894435418160) (lf 131954281685164) (lf 131954281685164)) (lf 1892581) (lf 3244349) (lf 11543740456))) (node (node (node (lf 83572078723204) (lf 936836692550746120) (lf 83572078723204) (lf 83572078723204)) (lf 67624193450027) (lf 13429734148749317144652) (lf 3539325)) (node (node (lf 119309428072601) (lf 17181179916) (lf 119309428072601) (lf 119309428072601)) (lf 13893181639) (lf 2007157) (lf 131951596797976)) (node (node (lf 129204227498123) (lf 1062953976402378814) (lf 129204227498123) (lf 129204227498123)) (lf 696403) (lf 3219847) (lf 12214599734)) (node (node (lf 12013838485) (lf 1062953972912341052) (lf 12013838485) (lf 12013838485)) (lf 7852630117) (lf 3424585) (lf 11543347246)))) (node (node (node (node (lf 1106053) (lf 1116998268757737518) (lf 1106053) (lf 1106053)) (node (lf 135802505339063) (lf 1153051260938453072) (lf 135802505339063) (lf 135802505339063)) (lf 7449927719) (lf 3162467)) (node (node (lf 13825597578) (lf 792708305234821128) (lf 13825597578) (lf 13825597578)) (lf 106115691405495) (lf 1974385) (lf 1597536)) (node (node (lf 1315106069256880132) (lf 1153025967741452302) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 128106595131529) (lf 16712130803) (lf 83569326850072)) (node (node (lf 26941189316623) (lf 1153018272636338212) (lf 26941189316623) (lf 26941189316623)) (lf 5973385289) (lf 3522841) (lf 12885917760))) (node (node (node (lf 4630618117) (lf 927847082797678656) (lf 4630618117) (lf 4630618117)) (lf 35737953558553) (lf 108807751456828358694338600) (lf 3162479)) (node (node (lf 1812127763) (lf 1153022668803866632) (lf 1812127763) (lf 1812127763)) (lf 141300197744825) (lf 132507192107217) (lf 109956263641123)) (node (node (lf 26940786663461) (lf 855775199403425830) (lf 26940786663461) (lf 26940786663461)) (lf 12322920481182758551622) (lf 141303956054201) (lf 1409070)) (node (node (lf 3288719401) (lf 1062942977796046890) (lf 3288719401) (lf 3288719401)) (lf 193520556769360) (lf 3211569) (lf 16643981396))) (node (node (node (lf 13355786375) (lf 720654014831771656) (lf 13355786375) (lf 13355786375)) (lf 16711688377) (lf 7181262891) (lf 3252619)) (node (node (lf 12282159239) (lf 87970459795468) (lf 12282159239) (lf 12282159239)) (lf 55531042054213) (lf 132506789224625) (lf 131954482577520)) (node (node (lf 31339370061833) (lf 936846589766008882) (lf 31339370061833) (lf 31339370061833)) (lf 5436448841) (lf 1711436586065690684) (lf 622638)) (node (node (lf 11289920813158002606098) (lf 1153051258790969392) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925351) (lf 3375425) (lf 136347495284776))) (node (node (node (lf 109961364447364) (lf 6125057697579801018376) (lf 109961364447364) (lf 109961364447364)) (lf 12752216234) (lf 132507057823917) (lf 3441023)) (node (node (lf 1270046982567772170) (lf 129749620326412) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 57729259986953) (lf 68727597867093) (lf 864774695634141208)) (node (node (lf 1053936882281627786) (lf 936856485370658884) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 12544182333624451366932) (lf 3350935) (lf 105565599039546)) (node (node (lf 16443187365) (lf 1044949469739221052) (lf 16443187365) (lf 16443187365)) (lf 7852564517) (lf 3424597) (lf 109962706124872)))) (node (node (node (node (lf 1138823) (lf 136347495694382) (lf 1138823) (lf 1138823)) (node (lf 105015642841239) (lf 1153052362060709992) (lf 105015642841239) (lf 105015642841239)) (lf 15638257831) (lf 3178857)) (node (node (lf 3288457229) (lf 8560081958509419560968) (lf 3288457229) (lf 3288457229)) (lf 12886466742) (lf 62129856913489) (lf 136352529055784)) (node (node (lf 30239724216359) (lf 1062930883168141332) (lf 30239724216359) (lf 30239724216359)) (lf 8560226109437932765320) (lf 16577781943) (lf 376872)) (node (node (lf 61026184060943) (lf 1062939679261163556) (lf 61026184060943) (lf 61026184060943)) (lf 8120967257) (lf 3227941) (lf 136352864600136))) (node (node (node (lf 10000343173) (lf 1116998268757999680) (lf 10000343173) (lf 10000343173)) (lf 66524279136281) (lf 132506789388489) (lf 3441009)) (node (node (lf 1243006692703223812) (lf 7674701293364533772296) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 106115288670369) (lf 132507192074417) (lf 13087014988)) (node (node (lf 31339370061863) (lf 93469226270762) (lf 31339370061863) (lf 31339370061863)) (lf 131405666967695) (lf 9187586568371679461560) (lf 13423181896)) (node (node (lf 4362477609) (lf 7674674293757002055728) (lf 4362477609) (lf 4362477609)) (lf 843877) (lf 3359031) (lf 1015904))) (node (node (node (lf 13356032135) (lf 6789068426640514777096) (lf 13356032135) (lf 13356032135)) (lf 1531963) (lf 130857723322538) (lf 3449251)) (node (node (lf 10330573011789929414664) (lf 96767761055756) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 97926681115943859833552900) (lf 9445818463007429755056) (lf 10200924184)) (node (node (lf 1400875) (lf 140749837697080) (lf 1400875) (lf 1400875)) (lf 62128917192777) (lf 210014640652350) (lf 16643981358)) (node (node (lf 16308953267) (lf 8707718984583891894322) (lf 16308953267) (lf 16308953267)) (lf 1925315) (lf 3522881) (lf 1080966172666970152))) (node (node (node (lf 2885787659) (lf 7674584199774221926408) (lf 2885787659) (lf 2885787659)) (lf 1423205656265465914) (lf 131957302050988) (lf 13087473688)) (node (node (lf 12886220952) (lf 140753326931980) (lf 12886220952) (lf 12886220952)) (lf 99135164195684672269221896) (lf 13724918087124272316500) (lf 94568201224216)) (node (node (lf 130303739125925) (lf 1071971071261786192) (lf 130303739125925) (lf 130303739125925)) (lf 729111) (lf 3244301) (lf 12482936890)) (node (node (lf 134152768077972) (lf 1062977062656868412) (lf 134152768077972) (lf 134152768077972)) (lf 15638241477) (lf 3359067) (lf 11543511116)))) (node (node (node (node (lf 1597579) (lf 864793388137316410) (lf 1597579) (lf 1597579)) (lf 105015642742935) (lf 1908841) (lf 3309929)) (node (node (lf 3288440841) (lf 828737102253850632) (lf 3288440841) (lf 3288440841)) (lf 35738356228145) (lf 62129722695729) (lf 131954482479150)) (node (node (lf 88859811120682653817520134) (lf 90170691387428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5302231115) (lf 13872496543863466033208) (lf 13422362664)) (node (node (lf 34637770743823) (lf 1153018272770555942) (lf 34637770743823) (lf 34637770743823)) (lf 8120901657) (lf 3162407) (lf 16107044940))) (node (node (node (lf 13221666949) (lf 136347495694420) (lf 13221666949) (lf 13221666949)) (lf 66524279021593) (lf 1080992019110461640) (lf 3539313)) (node (node (lf 10268876947) (lf 8560226073697495678984) (lf 10268876947) (lf 10268876947)) (lf 1153027620231119024) (lf 141303419347177) (lf 13087014996)) (node (node (lf 57728185999399) (lf 801737501433020464) (lf 57728185999399) (lf 57728185999399)) (lf 1071971074416623758) (lf 8389615731) (lf 1409120)) (node (node (lf 11216124835161333678120) (lf 936845484885508144) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 876647) (lf 3211577) (lf 11543101480))) (node (node (node (lf 4899151881) (lf 792721504474628104) (lf 4899151881) (lf 4899151881)) (lf 33539064487979) (lf 68727060930637) (lf 3375485)) (node (node (lf 88520954929289) (lf 104464342564876) (lf 88520954929289) (lf 88520954929289)) (lf 1026930679425286276) (lf 111830139851395719213236274) (lf 10201169944)) (node (node (lf 10994736881380117200906) (lf 129753110380604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 132505178595529) (lf 17248944320) (lf 109963377180726)) (node (node (lf 8929061901273685835922) (lf 140749836877880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7315726437) (lf 3260741) (lf 105561438289960))) (node (node (node (lf 11476787339) (lf 6789149491433807593480) (lf 11476787339) (lf 11476787339)) (lf 35738356244535) (lf 7584210991) (lf 12214255651)) (node (node (lf 417827) (lf 792721504877281294) (lf 417827) (lf 417827)) (lf 128106595147973) (lf 16712114405) (lf 83569326538776)) (node (node (lf 129754184655018) (lf 140753327358060) (lf 129754184655018) (lf 129754184655018)) (lf 12618104419557378146326) (lf 3522833) (lf 12483264570)) (node (node (lf 34638441930803) (lf 1099008059235991612) (lf 34638441930803) (lf 34638441930803)) (lf 15906676901) (lf 3318163) (lf 131952938975328))))) (node (node (node (node (node (lf 90119) (lf 105558217064494) (lf 90119) (lf 90119)) (node (lf 105015777091763) (lf 1153051259730493502) (lf 105015777091763) (lf 105015777091763)) (lf 7449944167) (lf 3490145)) (node (node (lf 5301985295) (lf 6789167505832317108232) (lf 5301985295) (lf 5301985295)) (lf 4228341815) (lf 1080995317913796814) (lf 13423370312)) (node (node (lf 1315073083908046852) (lf 1153018271159943182) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 114912455598217) (lf 974963) (lf 9150449835259330035736)) (node (node (lf 26941189349391) (lf 1153012775078117412) (lf 26941189349391) (lf 26941189349391)) (lf 2023575) (lf 3408153) (lf 12885688384))) (node (node (node (lf 2483101701) (lf 105559559340096) (lf 2483101701) (lf 2483101701)) (lf 9076653869361651826838) (lf 108807751488355205487820872) (lf 3260781)) (node (node (lf 1225023082331226120) (lf 8707691939896383438856) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 1441187619047669808) (lf 13577312604388730732592) (lf 1080971125838446656)) (node (node (lf 126455045701766) (lf 1071946882005975076) (lf 126455045701766) (lf 126455045701766)) (lf 59928820162573) (lf 141303956299961) (lf 16107044904)) (node (node (lf 61027123585039) (lf 1153052357631524902) (lf 61027123585039) (lf 61027123585039)) (lf 1007691) (lf 3244331) (lf 13825441870))) (node (node (node (lf 9597689991) (lf 828737101985054728) (lf 9597689991) (lf 9597689991)) (lf 136902151184567) (lf 7449976939) (lf 3195253)) (node (node (lf 10268893331) (lf 1153049057083326472) (lf 10268893331) (lf 10268893331)) (lf 1630403) (lf 132507057660081) (lf 136352529055840)) (node (node (lf 31338833158153) (lf 140749300826160) (lf 31338833158153) (lf 31338833158153)) (lf 5436465229) (lf 68727329366077) (lf 12482723886)) (node (node (lf 16107700401) (lf 1153029268558086192) (lf 16107700401) (lf 16107700401)) (lf 1925349) (lf 3277117) (lf 105557411610664))) (node (node (node (lf 900803497552822404) (lf 1062937482117349384) (lf 900803497552822404) (lf 900803497552822404)) (lf 105015911276715) (lf 13429788191944845590604) (lf 3359103)) (node (node (lf 7969822190145161576596) (lf 140748494503948) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 15503794375) (lf 68727597867123) (lf 136349643374616)) (node (node (lf 129205167022219) (lf 1071961175657136190) (lf 129205167022219) (lf 129205167022219)) (lf 942163) (lf 3227907) (lf 131953610063926)) (node (node (lf 16443138213) (lf 140750239547452) (lf 16443138213) (lf 16443138213)) (lf 7315693637) (lf 3359055) (lf 100067101638710)))) (node (node (node (node (lf 1138821) (lf 105561438289966) (lf 1138821) (lf 1138821)) (node (lf 101717107859607) (lf 1153052360450097232) (lf 101717107859607) (lf 101717107859607)) (lf 16040927463) (lf 3195235)) (node (node (lf 13825597574) (lf 7010555456314998652936) (lf 13825597574) (lf 13825597574)) (lf 105565935583414) (lf 62129856946281) (lf 16644595832)) (node (node (lf 11611185285) (lf 1153049057485979662) (lf 11611185285) (lf 11611185285)) (lf 119311039013001) (lf 16712130791) (lf 1116976278525345816)) (node (node (lf 61026184060967) (lf 828752495416639524) (lf 61026184060967) (lf 61026184060967)) (lf 8120901717) (lf 3293467) (lf 13422395464))) (node (node (node (lf 2483200005) (lf 9150512907644345892928) (lf 2483200005) (lf 2483200005)) (lf 66524816023607) (lf 136905372803303) (lf 3211631)) (node (node (lf 12013707411) (lf 936823494652952584) (lf 12013707411) (lf 12013707411)) (lf 106115691323553) (lf 132507192107185) (lf 109964249792584)) (node (node (lf 31338833174565) (lf 936839992696242214) (lf 31338833174565) (lf 31338833174565)) (lf 12322785372643846045710) (lf 9445854497302812360920) (lf 12215222326)) (node (node (lf 4362477615) (lf 140748897353770) (lf 4362477615) (lf 4362477615)) (lf 23623114840) (lf 3244337) (lf 1015892))) (node (node (node (lf 11208351879) (lf 6789041405042750504968) (lf 11208351879) (lf 11208351879)) (lf 16711622809) (lf 16040960235) (lf 3375481)) (node (node (lf 1253401) (lf 140747017928716) (lf 1253401) (lf 1253401)) (lf 55531042086981) (lf 141303419117745) (lf 136352529088632)) (node (node (lf 57728186064937) (lf 140749435043890) (lf 57728186064937) (lf 57728186064937)) (lf 62128917192781) (lf 210014909153390) (lf 688174)) (node (node (lf 11289920815357025861650) (lf 1153052358302613552) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990887) (lf 3408193) (lf 8321876008))) (node (node (node (lf 1138699) (lf 6493992579054663139336) (lf 1138699) (lf 1138699)) (lf 12550815914) (lf 131957302051044) (lf 3473791)) (node (node (lf 1319061) (lf 17180360716) (lf 1319061) (lf 1319061)) (lf 57729796874309) (lf 66528306045013) (lf 83569326489624)) (node (node (lf 1053944578863022218) (lf 140750643003460) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 12544308436063486623764) (lf 3416479) (lf 109963645616186)) (node (node (lf 16443023509) (lf 1062963868517138492) (lf 16443023509) (lf 16443023509)) (lf 6778560549) (lf 3490133) (lf 109962706190408)))) (node (node (node (node (lf 1204359) (lf 864791190456238134) (lf 1204359) (lf 1204359)) (node (lf 135802505322675) (lf 1153055660595642472) (lf 135802505322675) (lf 135802505322675)) (lf 16040911015) (lf 3211625)) (node (node (lf 5435940877) (lf 1153018270757289992) (lf 5435940877) (lf 5435940877)) (lf 1581121) (lf 62129856913457) (lf 11544059980)) (node (node (lf 88858040197222780681601030) (lf 747687708834709540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8560262138234951729288) (lf 2039929) (lf 12214255656)) (node (node (lf 34637770743847) (lf 140748494700580) (lf 34637770743847) (lf 34637770743847)) (lf 6510288921) (lf 3260709) (lf 13422788680))) (node (node (node (lf 11074084997) (lf 105561438552128) (lf 11074084997) (lf 11074084997)) (lf 35737953443865) (lf 136904835899593) (lf 3457393)) (node (node (lf 10182981044251920580612) (lf 1153025967338799112) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 141300197695665) (lf 141303419363537) (lf 131954482479180)) (node (node (lf 26940786663433) (lf 855777398426681386) (lf 26940786663433) (lf 26940786663433)) (lf 130855844044998) (lf 9445854497302006923448) (lf 1409100)) (node (node (lf 62126769446953) (lf 8560118009296671146032) (lf 62126769446953) (lf 62126769446953)) (lf 876645) (lf 3424567) (lf 136355548954736))) (node (node (node (lf 1122313) (lf 7674512142180183867400) (lf 1122313) (lf 1122313)) (lf 34638710399027) (lf 1941613) (lf 3506553)) (node (node (lf 10330573028832560988180) (lf 97867272699916) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 125357748953282) (lf 1990771) (lf 100065759117336)) (node (node (lf 10994520702000933650442) (lf 104464342564924) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 6510223433) (lf 141303956250817) (lf 1015854)) (node (node (lf 12550824083) (lf 1153055656971763762) (lf 12550824083) (lf 12550824083)) (lf 1990851) (lf 3547567) (lf 900825483422728232))) (node (node (node (lf 5033271307) (lf 8560027915313891016712) (lf 5033271307) (lf 5033271307)) (lf 173731159187514) (lf 131957302001836) (lf 1409059)) (node (node (lf 303139) (lf 140753461166092) (lf 303139) (lf 303139)) (lf 99135754527527676485877768) (lf 13724936101522781798484) (lf 94568201322520)) (node (node (lf 130304007577765) (lf 1098992669026058320) (lf 130304007577765) (lf 130304007577765)) (lf 974919) (lf 3293453) (lf 12483035194)) (node (node (lf 134152365310100) (lf 1071984262045827132) (lf 134152365310100) (lf 134152365310100)) (lf 15638241445) (lf 3391835) (lf 11543740492)))) (node (node (node (node (lf 1597587) (lf 864793388674187322) (lf 1597587) (lf 1597587)) (lf 7010591510958326464662) (lf 66528037642313) (lf 3342697)) (node (node (lf 5435924489) (lf 7010591485112017682440) (lf 5435924489) (lf 5435924489)) (lf 35738222010417) (lf 62129722499121) (lf 900827140743299136)) (node (node (lf 88859811120685952352403462) (lf 855774099891798052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928551710789) (lf 13872496543862660726840) (lf 622632)) (node (node (lf 61027123585067) (lf 828753594928267302) (lf 61027123585067) (lf 61027123585067)) (lf 16711885001) (lf 3211559) (lf 16643981388))) (node (node (node (lf 13221798021) (lf 828737103797354504) (lf 13221798021) (lf 13221798021)) (lf 11511308769138242404392) (lf 1117020816129425608) (lf 3359091)) (node (node (lf 1220755) (lf 8707800026287440527368) (lf 1220755) (lf 1220755)) (lf 1153027620231119008) (lf 132507057856721) (lf 131954482479188)) (node (node (lf 57727112241161) (lf 828759099197292592) (lf 57727112241161) (lf 57727112241161)) (lf 130855776862350) (lf 8389615675) (lf 16107536496)) (node (node (lf 132504104607917) (lf 1062946276330930224) (lf 132504104607917) (lf 132504104607917)) (lf 942183) (lf 3277113) (lf 105564659515432))) (node (node (node (lf 4899282953) (lf 828750301493657608) (lf 4899282953) (lf 4899282953)) (lf 33539064422427) (lf 68726792429645) (lf 3391869)) (node (node (lf 101715631349911) (lf 114359947362316) (lf 101715631349911) (lf 101715631349911)) (lf 125357547602052) (lf 16577896691) (lf 113259898847256)) (node (node (lf 90068884532267569981440010) (lf 17181179964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14027440328) (lf 141303889133760) (lf 12214435894)) (node (node (lf 12416606373) (lf 1153049060304551992) (lf 12416606373) (lf 12416606373)) (lf 7852597349) (lf 3293509) (lf 109957605818408))) (node (node (node (lf 11409670283) (lf 747672308961034248) (lf 11409670283) (lf 11409670283)) (lf 35738356244527) (lf 7449960495) (lf 12214362166)) (node (node (lf 1351843) (lf 855771899660582926) (lf 1351843) (lf 1351843)) (lf 114912455614601) (lf 136355885498596) (lf 7084369463003828371480)) (node (node (lf 129753983303844) (lf 140753461575790) (lf 129753983303844) (lf 129753983303844)) (lf 1777863) (lf 3178773) (lf 109964048269376)) (node (node (lf 31339772796967) (lf 140753326932028) (lf 31339772796967) (lf 31339772796967)) (lf 16443547845) (lf 3375457) (lf 11543740512))))) (node (node (node (node (node (lf 155659) (lf 105558753935406) (lf 155659) (lf 155659)) (node (lf 101717107957927) (lf 1153055658179723332) (lf 101717107957927) (lf 101717107957927)) (lf 7047274535) (lf 3514795)) (node (node (lf 9597698182) (lf 7674611221371986198536) (lf 9597698182) (lf 9597698182)) (lf 4228341807) (lf 131957436268774) (lf 1597516)) (node (node (lf 1315106069458231330) (lf 1062927584633257998) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 128107668906181) (lf 974951) (lf 864774699660869656)) (node (node (lf 61026184060971) (lf 6789194542823244169252) (lf 61026184060971) (lf 61026184060971)) (lf 135254427353238) (lf 3424537) (lf 131954281152576))) (node (node (node (lf 1409392645) (lf 1116998268757835840) (lf 1409392645) (lf 1409392645)) (lf 1515577) (lf 108807751488355205487820840) (lf 3309933)) (node (node (lf 1225023082331209736) (lf 8781478916191355863048) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 1441187618913452080) (lf 132507192107241) (lf 1116999922857476160)) (node (node (lf 1035927981061849222) (lf 792724804620124198) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 59928551661581) (lf 141303956283625) (lf 16643981352)) (node (node (lf 1450033) (lf 1153018273038991402) (lf 1450033) (lf 1450033)) (lf 1558312546783019034) (lf 3309867) (lf 786516))) (node (node (node (lf 10134560903) (lf 936823494652559368) (lf 10134560903) (lf 10134560903)) (lf 136901614297241) (lf 7315742763) (lf 3228021)) (node (node (lf 12282175639) (lf 1153051256106614792) (lf 12282175639) (lf 12282175639)) (lf 1613893) (lf 141303419314385) (lf 13087244384)) (node (node (lf 57728185999397) (lf 97867272781874) (lf 57728185999397) (lf 57728185999397)) (lf 6510223439) (lf 1711436586065756268) (lf 12885426222)) (node (node (lf 11289668611578869858322) (lf 1153035865627951152) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1990885) (lf 3326269) (lf 109955994992680))) (node (node (node (lf 109960357789828) (lf 1098966279136378888) (lf 109960357789828) (lf 109960357789828)) (lf 104466155454634) (lf 13429788193594314358860) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 140748628738060) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1646665) (lf 66528306159701) (lf 10201563160)) (node (node (lf 837764100167843978) (lf 1098982773421408318) (lf 837764100167843978) (lf 837764100167843978)) (lf 64327135043605) (lf 3252619) (lf 136351656640566)) (node (node (lf 16443138197) (lf 1062957271447273532) (lf 16443138197) (lf 16443138197)) (lf 7315693605) (lf 3457359) (lf 100067101868086)))) (node (node (node (node (lf 1204357) (lf 6443139118) (lf 1204357) (lf 1204357)) (node (lf 135802102669479) (lf 1153055658985029712) (lf 135802102669479) (lf 135802102669479)) (lf 16577798375) (lf 3228003)) (node (node (lf 113259295359110) (lf 7231916385199915925512) (lf 113259295359110) (lf 113259295359110)) (lf 105565935583414) (lf 62129856946257) (lf 1597564)) (node (node (lf 15369347237) (lf 1153051256509267982) (lf 15369347237) (lf 15369347237)) (lf 128107132035209) (lf 16712130743) (lf 1116976278525444120)) (node (node (lf 34637904994319) (lf 8560118002699601379364) (lf 34637904994319) (lf 34637904994319)) (lf 5973385241) (lf 3178789) (lf 13422461000))) (node (node (node (lf 4630683653) (lf 927847084676726848) (lf 4630683653) (lf 4630683653)) (lf 31339772715033) (lf 136904835915977) (lf 3285391)) (node (node (lf 97866602414227) (lf 1062924286098374664) (lf 97866602414227) (lf 97866602414227)) (lf 141300197744817) (lf 141303419363561) (lf 1117002671837872200)) (node (node (lf 22542605918217) (lf 140748629737510) (lf 22542605918217) (lf 22542605918217)) (lf 12322920481182758551566) (lf 9445854497302812360888) (lf 12483657786)) (node (node (lf 62126769446959) (lf 8707718980185845383210) (lf 62126769446959) (lf 62126769446959)) (lf 23623114832) (lf 3162419) (lf 16107044960))) (node (node (node (lf 13355835527) (lf 7674485120582419595272) (lf 13355835527) (lf 13355835527)) (lf 136902151184537) (lf 15906726059) (lf 3408249)) (node (node (lf 31337759301653) (lf 90170691190796) (lf 31337759301653) (lf 31337759301653)) (lf 97926681079912863791333380) (lf 9445818464107210014896) (lf 10200875032)) (node (node (lf 57727649128457) (lf 101165807665208) (lf 57727649128457) (lf 57727649128457)) (lf 6510223437) (lf 210014909153342) (lf 786478)) (node (node (lf 12550856883) (lf 1153055656837546032) (lf 12550856883) (lf 12550856883)) (lf 1892547) (lf 3440961) (lf 864791188308672552))) (node (node (node (lf 1006739467) (lf 6789140484234552836104) (lf 1006739467) (lf 1006739467)) (lf 68723839311931) (lf 1080994218402152620) (lf 3506559)) (node (node (lf 1310868) (lf 140750239547404) (lf 1310868) (lf 1310868)) (lf 57729259970569) (lf 68727329300565) (lf 1116976278524985368)) (node (node (lf 97318390292645) (lf 1044949473497514064) (lf 97318390292645) (lf 97318390292645)) (lf 729159) (lf 3547567) (lf 12482871354)) (node (node (lf 101167016476820) (lf 1071971067906097212) (lf 101167016476820) (lf 101167016476820)) (lf 15906709733) (lf 3359063) (lf 113261241024588)))) (node (node (node (node (lf 1597575) (lf 9150449851752004452406) (lf 1597575) (lf 1597575)) (node (lf 100617327796375) (lf 1153052362329145452) (lf 100617327796375) (lf 100617327796375)) (lf 16577781927) (lf 3228009)) (node (node (lf 3288457225) (lf 6789203534629336137736) (lf 3288457225) (lf 3288457225)) (lf 35738356260921) (lf 62129856716849) (lf 102259078152238)) (node (node (lf 88859811120685952419553314) (lf 792723705108496420) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 8560262142083443769480) (lf 66528306077753) (lf 12482723880)) (node (node (lf 25841409253391) (lf 1153049058962374692) (lf 25841409253391) (lf 25841409253391)) (lf 8120901705) (lf 3309861) (lf 688204))) (node (node (node (lf 13221568645) (lf 1080973869248512072) (lf 13221568645) (lf 13221568645)) (lf 66524816023593) (lf 136905372803273) (lf 3482023)) (node (node (lf 1243039678052057092) (lf 7674728314962298044424) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 141300197630113) (lf 141303419363505) (lf 136352529055820)) (node (node (lf 57727649128487) (lf 936842191719497770) (lf 57727649128487) (lf 57727649128487)) (lf 114363102445710) (lf 9445854496202495295672) (lf 13825835086)) (node (node (lf 7583703081) (lf 1153022671488221232) (lf 7583703081) (lf 7583703081)) (lf 942181) (lf 3506487) (lf 16107143280))) (node (node (node (lf 2751537159) (lf 738678308946083848) (lf 2751537159) (lf 2751537159)) (lf 34638710399019) (lf 68726792478797) (lf 3187075)) (node (node (lf 10330573028832560988168) (lf 101165807632396) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 109964384813188) (lf 7852679219) (lf 102264782405656)) (node (node (lf 10994736881380318601250) (lf 107762877497404) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7583965257) (lf 17249009904) (lf 102266795671606)) (node (node (lf 16308986035) (lf 855785088431390776) (lf 16308986035) (lf 16308986035)) (lf 8929278100447367282850) (lf 3178821) (lf 105558217064488))) (node (node (node (lf 2885804043) (lf 1153011673687425032) (lf 2885804043) (lf 2885804043)) (lf 173731159212093) (lf 1957999) (lf 1409091)) (node (node (lf 319523) (lf 140753863868428) (lf 319523) (lf 319523)) (lf 99135754527527676485861384) (lf 13724936103172250566740) (lf 94568201551896)) (node (node (lf 96768634470564) (lf 140751448309840) (lf 96768634470564) (lf 96768634470564)) (lf 581655) (lf 3326221) (lf 131953878499386)) (node (node (lf 134152767963284) (lf 140753058463804) (lf 134152767963284) (lf 134152767963284)) (lf 16443613413) (lf 3440987) (lf 11543511124)))) (node (node (node (node (lf 7158066364012550996100) (lf 900825483691229248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076653869361651925158) (lf 66528037642281) (lf 3178861)) (node (node (lf 5436219405) (lf 7231952413996934955016) (lf 5436219405) (lf 5436219405)) (lf 11806208975238779568176) (lf 62129454063665) (lf 107215269232704)) (node (node (lf 127005875298439) (lf 936838893184614436) (lf 127005875298439) (lf 127005875298439)) (lf 59928551710733) (lf 13872496542763149099064) (lf 13825065000)) (node (node (lf 61026049810447) (lf 1062940778772791334) (lf 61026049810447) (lf 61026049810447)) (lf 14564270233) (lf 3227943) (lf 1015884))) (node (node (node (lf 1105927) (lf 936823494854443016) (lf 1105927) (lf 1105927)) (lf 12953526455) (lf 1117024664621465800) (lf 3391859)) (node (node (lf 1253525) (lf 8781587002582412951560) (lf 1253525) (lf 1253525)) (lf 1153027619828400288) (lf 132507057856689) (lf 136352529055828)) (node (node (lf 31339370061861) (lf 96767761154096) (lf 31339370061861) (lf 31339370061861)) (lf 1712209) (lf 1007675) (lf 16644407416)) (node (node (lf 12886352044) (lf 140749300006960) (lf 12886352044) (lf 12886352044)) (lf 942187) (lf 3178813) (lf 11543347240))) (node (node (node (lf 40134926082057) (lf 87970057519112) (lf 40134926082057) (lf 40134926082057)) (lf 34638576115755) (lf 110016824881924623630630988) (lf 3416479)) (node (node (lf 101715094446217) (lf 129753110380556) (lf 101715094446217) (lf 101715094446217)) (lf 1630279) (lf 16443662515) (lf 10201235480)) (node (node (lf 102815948431499) (lf 936853186835775550) (lf 102815948431499) (lf 102815948431499)) (lf 16107839694) (lf 3162371) (lf 113261912113206)) (node (node (lf 12416606357) (lf 1153051259327840312) (lf 12416606357) (lf 12416606357)) (lf 7047258181) (lf 3342661) (lf 131948912312360))) (node (node (node (lf 5167489035) (lf 7674593206973476683784) (lf 5167489035) (lf 5167489035)) (lf 4362592315) (lf 7449731119) (lf 12482723875)) (node (node (lf 1368227) (lf 936836692953399310) (lf 1368227) (lf 1368227)) (lf 128106595147913) (lf 2023543) (lf 9150404799263056248856)) (node (node (lf 129754184655012) (lf 6494001601647080685604) (lf 129754184655012) (lf 129754184655012)) (lf 2023641) (lf 3227925) (lf 12885524544)) (node (node (lf 34638441930791) (lf 140753461166140) (lf 34638441930791) (lf 34638441930791)) (lf 16443547813) (lf 3408225) (lf 837769590141796398))))))
set_option maxRecDepth 524288 in
private def p17262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x228444c829d026629ac2d64a71809a0492536c84702ca2244049884e877b19642d541938c8a059444880fd077a094c538887f14da0494009804d145e213c0c988be94e3059444880fd031a062c537c8bf109e01ec5174a6d82ca224407e83cb082a05b445f807b0326213a535c1f903fa21fc534c1210246004c1e5816c877b1914530884702ca0ffc0b98a5d112203f40f681eb03ca21544508899004e0a7407d80a904e216fc2e085c30ac2158c2b385af0c2a15fc0df81cd016607e40fe83b7077a08bc119887f084e299e0918a65882622ea530c64507fe059444880fd022207b40f581e5001a21544508899053a03ec53182710b7e158453085af10fe07f40df4a6381fa094c0b346458c52221c07c8165112222b432284010b4207ac2b088a10b7e0a741384645910e096c3224629910e05944488181030a18a4026884e8c53221c0b2889101fa06040c38125082a22fa2b5c56b0c5116b62d681ba94bf195c2cd4a5d917a2244245849b144a22ec461840d148f149c21c44a98952230a2d6c5ad022e167e2b3859e947f111c0ab47bf8916121a2afc44d090d11d644388910302060c10888b28803211c0398154838f167432c85a282cb28fc07e816514ae221c0e388b30802044400581210422226423a825b115911d651f816514ae221c0e388b301fa1004088800b024a105445f84490242084444c884700e607e453187bf10aa06fc2d885670b4a056a0e3c16514c6071a200c7bf10aa0ffc4608a3f02ca29041fa83130802291c45088bb0a2e0f641e18a57110e298c45b802f058203f40918125007e0134427807714ba297c4598211113202a426b800909e611d42af4a5d83f21efc42a83ff118228fc0b28a4107ea0c4c2008a47114222ec28b83d914c6071c459821114b9295e07e8a6102220f0c1e28a5694c728fc07e80f901f6221c44c8a6102220f0c1e28123039e05a2530c00b001a04941e5816a94bf095c4564a5d9132135c0df84f30b5e11d632b8642838f1efc42a8a3f148222dc0e388c106ce11d43f841c78f7e215451f8a471142079444c88ad015209540fd8297038e296e2d785610b7e09c20b2c165115906fe05481c682cb28fc0b28a5b110e06fc4608a5d147e06fc46083ff01fa00340884a5d81fa059c0f2826894b728fc52388a102ca22cc14b887f01ee065412b8847149f01cc1388155038329442df416590fe03dc3df8855147e291c45081c1117a22b40b2888714b6008401e8847116e01cc1f28327149e020444c8571015207f412d85610b5e071a52dc1bf11820ffc51f87f981fa04420b2c1bf118207041ff887f147e03f408888bd01fa003401e816b108e22dc228832702ca22fa0e0c8c3147e0702322c1e5113106fe43f87bf10aa28fc52388a1037e07fc45986451176290445b83670fe212fc3f74645947e291c45081ff116622b43228545117a230c0e0c2af0381191651f8a471142145c1ee813b080e191421587bf10aa0b9c2008a3f0ff110061b388b705b70b0c01e840105b5191651f8a471142145c1ee87bf10aa18542b1864509ee0d9c45b8a59858600f43fac40105b918661328a2e8383130c0e141bf90fe28fc52388a1148222dc1f487f51176145c450813b080e070424584270c3215a42de823d052a06fa23ac3fb147e230c26184748feb1efc42a8a3f148222dc1b383f50fea11d43f8c847116e22f419387f094a3195c2d047f5915a211c45b84bf117a151419387f48f7f28fc07e80390f7e22f41fd81108f7f211c5288887007228fc5208a3f01fa22dc1938111147e291c45080fd07860f141fa88bb0f7e04ec43f8a57824a004c0b54a5180e629444564a3f947e22dc200810d14a5295623280810c4e15d62fd857494a70b0c16e4a51888e03e40f481e303da228444c88c104b60f8c2a284d702b616842d285610ace16fc32185b104e613c411681c8947f211c0b7888700e605d445e844701f222b41f283270056293c44c825b02b628fc2d04a4f80560b040f181e510aa23041b3808105a629362b98a4b8c96176251fc561147d291e07e8a41116e291c0068021007221540ee81eb1132230445680fb0152135c1b380b70afa15842d781cd04a6096c0b38886949301cc0404a47948222dc07e811103d207740f583c507b20fec42a8899118222b445e80a906ce03ec26b854509ea190c2b085af039a094c12d8169110d290607e803d080204423f7c1c30d2b0ab443141658fc61a540cc81a3110e213c0b2807b02cd059622888bf02ca1f8c5208087009e11fc19a87ee948b188c3258592948701340434a41917e0ce423f87ee947f15c4040460f8ace183c1e04a3d88a205aa239c473078a11d2046c0f90086065c08c408b8116004c04646e9846e08b411c86e88dfb08c411d86fc87e3137c1f884fc919322ac28b88c8888301ec227816c830321fc4488181110d10fe22083c3087d122626681c4860f04dc095887485f70c1c17d838686fb1144244431984ca076c1e8816c86270c641be831294770b0c51cc3fd05b91b7636980850db928de2ff8a358cbe17a2519c65f0bfd28c61bc854e86770b8c19d4a2f88a205b2516c39b0466146a515c493091e27ca514c3890759289e1a783ae944b22fc45e84911121288e1ac8a1e94430d3c50fc3950751287607c819d04ae055a50dc0f50211) (ReplayFast.packedGroup 6 0x170c2948887030a01dc290456382ca081c0818563079a048a2b1c103040e076c00a81208ac3040c1e583d1025200540ed4537917e22cc297c44914390ef62c883bd037506260818013003204a41e681da82cb2244081887f02ca062c0c0818d0312213c45f88b300f618620b2c1650cae163c0c9c03910e6064c0f088c0876f00e44398029108d064e07a83eb020d059643f8891020600e443980f5076e077c0f08855115a230429b8193110e14bc12b88b302ca230a0c9c03910e603d4456802d020a164c325862307d6158c228844f032615822b1c891108e024c427807b02d9158645e88bf144a150622284608a6f00e443980f51122215401681050b26192c2e1887f04a614bc2948886876f16842cd803910e603d40fc83b7040a045420183b30776102c4598001000a22fc08481590b22221c32c84510b5622b414c87bf037514be2d0859b02ae05541dd8005023114a6129826511660a6413845238b26192c2e182708a4303d40aa443b891611b21dbc03910e603d40fc820710fe04ac08b421780e600e4439802901ea163c10b8159076a042a10bc58f007221cc01488b301ea16942b385b1042e21fc0858105076e0fac09688c1114222b412b81e1113208040e442178b1e00e443980291166148c45d85291132049e20980ff007221cc07a810b07b20f9c1f583ed117a230445b84df05860f5c23484390876148417d821700a2049a294c5231176104c07f858f007221cc01480f504be042c1db83eb07da072446088b703f2049c0058a3a8a47163c01c8873005212ee07a83e10215112e01d8a3a887b14bc1bf85368803192c30b43dd909e10540268128877303e42cd85a1023200140ac42ab87a2121a0c9c5451179044604988468173230c20684af090d02d61fd846e8073064c46080b51142044405c803910aa064c460803d116e0d9c4568021001a02d4450810d03ba226407d80a9016e15f42b085af039a096c531888684bb195c2d741cb81ae15bc2c540b99186064c46080b5114202e4088c4d7022102e605a88a1017204460ee8898817322b405c8855016a228407d80a9022215842d781cd0396094c12a81f911660596155828e8223064c46088ad022222f42a283e30172215432184f506ce22dc16187f4822302e442a80b5114222b40c988c101fa0fec088817303ba221c314889901f2096c26b80a9039a10042d8864b0b4902e605a81e9114102d645681931182059444880fd053a211c21e83fb016a0ed41db83b907ba0fa445d88b7007a29040b988870c5201cc0ac85a10b4a15842b3857d0b6202e442a81e31132096c0e488c303f207f425d844b10fd02e642383fb115a23040588a4f04ae22cc4618863017212ec23640b5887a064c46081651122230c12e803d007222dc42a83670a5222ec25d81651122064c460825d0072215401e88b706ce14a445d88ad0582008400888c3087a0fec14e80fd0a4604cc43f844b082610ec21c82e70a2a0b442ec85db016a159c2b488990b861924108827109e622cc26a825707ae113c4434529829a148e08687c084bb22b40c988c1118610f41fd816511220a7407e856302e6221c31480f904ba078c44c84d704b610042d085a50ac2159c2d485b1039207e40fd81fd10c622cc43f82b10a82112c45d814d0f89112e20981270872014402985290a460e1a12ec847087a158c0b9888700e603e431483fb115a064c46088c302ca224414e8a4f04ae0974459844b02b216842b0857d0b52218c05c846d0a83122c25d81bb029a22ea05cc84710aa009c1e980b909ef0d9c16ec2dd116d02e615880b9019a03ca225c8ad0326230427b8541107e112422583a70bea15b4334855089ef10f41fd884702ca2244456829d032623042bf84f70ac605cc0f188870c52215407c807304ee16fc2e185610ace16843238159077e13d41b38a53116d13de21e8165112222b414e81931182008401e8039116e2154160836704ee170c2b385d90c8e0b4427b82e70a2a145c45d88c3097610fa2bfc227032622642bf8563007207ca2bfc0fb087a059444888ad053a05cc44386290afd10f621e803d058616b408782dc88cf18942b485c504ed10f60b28891115a0a740c988c1117a15142d6810f07c6211c45b82c100560c9c2eb885503c6226426b87c3059e0b9c21e85690c4a119c245849b144a22ec206843a887b22dc1608847005622f4193819311820f8c0b28891115a0a742a285ad021e175c42a81e31132135c3e182cf05ce1714324827309e2095428a85171166218c45d88c3087a0ac420987d7026621fa3e1c193118222b445e854507c6059444885d90bb6159c2b486230c92119c278848b0936289428a88bb081a10e2322c62f0c91175e193802b058215141f1836704ee0b4c52585c28b5b064c4608a410ac622dc01c885506ce1fc22bfc25b08020704139456382ca22444568193118203f408883f507f622ec45e814d0a8a1f0a05ac0a909ae03ec2eb85db0ac215a42d785810c92072c27982330169064e456864507fe0594530817314ba211c0c985ad02ca22440f681eb03ca21544508899004e0a7407d80a904e216fc2e085c30ac2158c2b385af0b5615fc0df81bb045e02ca2d6c253032605941ff864514c205cc52e889101fa29b403d8a2f02da22fc1e58a7110fe03dc20581eb03ca)) (q (ReplayFast.packedGroup 6 0x195c2d08079117e14bc4564079805a228401c88730006224409f8111110e060c14d801d0b2219642dd823d0b1e195c2d080f5107e11dc08a88bd088e28fc0ac826104c601e4280854d0cd2059632f85f5074d045620a8003112204444438183005a228414d803910e604fc00e85910cb216ac0dd848b0abd044601688a10006224414d811502ae04444274157803200b4450803910e6000c448813f020601ec2208a2f144a0ef400e41158032000c44881030322063c5374019805a2284001889104a60064459829b115a148c00e407783fe102c2b4401d805a228401c88730006224409f801c8033094c01688a1007221cc0018891027e03d41328887003a163c32b85a1003222fc0c3844902ad006601688a1007221cc0018891110e04fc00e85910cb218542c786570b4201dc22388bd095205dc00c4077800600e44398887020603d40ad815700ee060423a83dc803300b4450803910e6000c448813f08860ed41dd8447117a11bc1e183f707de230445d85170f7e109a001c03910e6211c014819f05f6000c07a801904a60994443810500e6163c32b85a102b6111c22488bd076e22fa00cc19f003a163c32b859b0032221c0b288c28033067c17d8003020600e443980f502ce05a400c807b07a211440ed8319109e22fc0fc887f0346010c08a416585f60abc0cf801d0b1e195c0e184b7117e11240b2887f04220a320e1c2fb055e070a1dbc4ad0fdd067e17d802d114200e4439812d028e21fc0cf88ba85f7000c17d8711005a2284081803910e604b40a38a6710fd0bee0e782fa8387000c0e142fb916622b417d8863056e230a17dc02d11420a5c00181030fd2095c443803910e61ef4096816910fe0f2c17d43b3870a039a17dc16700260492147c1f9051d067e08182110826048a0aac44d02f90476081803910e603d40aa8123002a01341e6841503b6213c45f825300ee11240cf815c801f11240cf807702b1000e0078887000621fc08e804d02aa22b216ec019010d05560aa801d0b1e195c2d08103024a048420a82110a6d085e2098a7082ab00b44508103007221cc0a38a6502490476001887f001e221c427811d0336067c10b88b2823b003c4438077000621fc01c887301ea22b40aa811d003a163c32b85a102b2112410bc8bf082a042a00ec03910e603d400e411d807221cc07a811c82ab00b4450803910e622b4001887f001e221c07a81471176104c085811d9166095c0aa85a10cae085c4234003801e221c01688a100060472093c043032e03d4093811907660eec083854103c1049e07a859b0b3a195c32c858f0b46041c1da81e0823b00e4439812d01ea22cc0ff88ad023a195c2c7801d876e0412001c2dd001e221c00188bf024e230a001c02d114200e4439812d01ea11240cc840b02ca045c32b859d0b1e19642d181590006007216ec69503f20a4a13bc62f0b89078603b819702b105960cc840b0771049e25b82af0389042e08182110245007601688a1007221cc07a810b020a0f8409688bb024e21fa007c02d020600e443980f502e222b445e884707ce00a408585930c96188c2b1816510aa09dc0f081db0032003c00e81f702da28bc1e28443117e0b74231848d09fa230c29388ba85bb0c9c16e4277807221cc07a83e70052042c2ca862f0c92040c1e383d107aa135426f816d118200342a284f709e90786423803910e603d40b888bd07ce00a4016810b0b26192c2b981e1001a006c036808103ee0c9c51c88b683c307e442388ad005a228401c887301ea05c445e83e70052042c2c786570b36164432c85bb020605b451783c507960f4c22188bf03c2151446088c304ee22cc14b82fb028e22ec2648a4685f700b4450823d0a2a13f213bc1f9007221cc01688a101ea084443f812d0816045c08d81a3007e021c42741e1807221cc07a83e7005200b445088ad0216164c32585c30c4609dc2328193052e0c9c45d88b3116e084c10a82fb05a9059601688a1007221cc07a8171117a0f9c4238029115a042c2c786570b36158c2ca862f0c92164c3258623020602b40f388c10a8a159c2b688b3063221fc096816503f2074c0f0816d145e0f4c45f801f081600fc08d41e1805a228401c8873025a03d40b888bd07ce211c014810b0b26192c311858f0cae166c081801b02c6078420183bb080e0f5c23288bb064e0fcc45b4165815a040c0ed84d509e214544618165055e157218cc1030422076c18c83cd002604a22b6c545007221cc07a83e7005200b4450810b0b26192c2e1829704ed15a607a812d0342045a2b3c03910e60f9c006803b116e0c9c232844302d9158e01c887301ea0f9c014802d1142042c2c9864b0b86094c13288b3052e09c20b5c07b02d504762cd85a102390b4e160832705a51506528858e8a5317ec2ee452194be163a103c0f5021504760ca825702ae05541dd800502390786081803910e603d40b6801900f6076c42781f90086046a0c9c48d0a81059601c887307d6064a016c16503be215445681e1118200e443980f507d600b408585930c96188c46182070327122c25b84c30325081e0b288c3056a07120c9c8bf117a15142a0418585820d9c1684165912200e44398165025621fc10381030286299a0b2c89102ca158c10381030242094c01c8873009a213c45681930b1e164c32b864b0b42) (ReplayFast.packedGroup 6 0xbc138845b08b2170c52582ce8a3f147c37983950fed147e1c783890de900fe39c87c3044e08fc28f87110caa1f0403584eb14521f9437a8059007d147e113823f0e22107c28f85d709d61f9a3e1c24b0e7d1f063f386f70ffa030c02c81ca8f7f016426a47bd840e1eee2ef85988dfb0fe416c46f18c1e170a34ac06b0759199e17183348ccb198432fc06b075d0dae1c4834905920daa131c26306d9197602681288847108c2eb456180ba108c2b046598a1218d232bc96f125a04c448f46538ade180a328c41b094a06dc38840d380b6034a325c35b0c9514de17b82f506ce14da2d9c4e30b65193e29c854c83a714440e984e0874b0e942a6460587ae120c19a45bb888a0f6c21484630c1618520e8c5390a0215320e1c2f703860da2064c0c903a1107603d85ba807f192401f860481a70e5420e82f705ea0ddc1ba80d306ce1462326c5010a9d175611985d48c970b8c19b4649818608cc06b46478a020e12320c4270be317c430a4611806e0b5a065c0cb0c2118fe2758a290c7b28dc1b44263946a098a1b5c36b146a17fc1d546378a0218d629c854e8c67116c2504585883614ca0e8c1d1015d062e1c784eb06da062c51a83790b0918be18d832c80730f8450d4003800600e40f8462b89d61812314c5fd0761189618d832a8c47073c10e462188f60a242a9461d8a1e14ca30cc2e30621135611784d48c2f012c1c346118192007a306c0f9149d164e28485928adb0e4c2b6410987da04220f0c10114d1064e1ed819281ef03dc0f042d387ca0b4a183c2370df906fe09a830681f703ec0df41c981f607220e6c0fb0399046607b8118822f03dc08b415981f205620adc0f902b5057607c815c859f0b0416742d185820b42083c0f5020d0db61b1836c86d30d8c1b4410581ea0412004c64b001117c632c85f08b8319642e045918cb21642305c6590c4115e631b857886f7194c1bd45fb8ca619422fbc65f0bed17e633385f88acb199c2b245c98b9218722efc5c90bbd03ae2fd80ea8b7b18bc2de45818c5e16021e0c6570781181e32b862a89b7190426d45f98c7a136a2fbc63f09b50f0630583c08be718441e045f18c1a0f021d3c5f9074d16362fb83a68acb17cc1d3437b8be20dea075c58d01d500262b280088237101c07b811a8c0b140c5164181848e0602007c0f9001d05ae080816a8beb03fc5384441820211022f7c101145d0b5616182d4825303fc094412581fe0492091c0ff0245048607f812085af0b0c16b42d985860b620b6c10102d905a6080816883b7040c0ed421781fe085a2f6c16f14ad17ae17283868bd30b2417944d581860e5406b84d5143d072e1ca8a29039618222f3c57f0a35174e06380e68227044c4d04587851e181430086070ca619542c3839b0476017c21185d28bcb08c4281851a823b047415245e38ca6178a2f0c4d501a1174e2e980d68bbb199c332854e8b63192c2d845db824e14722ecc53f050a14242a745d784621756281851c86d70d8c1b545d386f214722e2c4a50ca2194c31945bb820228f22dcc05901ad16d60a888768b670d8c058836c8af717542bd44858cce17921b9c40d0909036602c805d0de1034606c837301a1164e14485928b5f0c6431845ad8c6e18d22d5c1a905060a922c9c11304050cee1ad833a843f087c32e45698b26146a1c2c5390ad1087e32f864e843b08741c2821e8b4314e42808363071a13ac2d045618ac21462072c0c7048203922d4c11d0545168e0e7824103e516861b685e90bda197c303864f0cd219842cdc5190a9a12342a34593946a193a2c5c3930311162633385b28b0b193c28d457f863219322bec6670bde0dea2b9c5d50ba515be31b85e68adb140c29f82850ad3153c2b3c3b50759158e14582b887530e441a983a88ac30dd417a40e5817e03922afc50f0a6114de1bb80d28a170e441aa83aa89ef194c2da44f581aa135630084a98ca6161a23ac45b143111be286850b07ad047608e866488cb254414e894080d7181c302406980d2002c035445189f213ec1eb4443839e099a20cc53d04de152220bc3a101c90f7623d855083030e840c0418b871e0d8c0c543bd8baa16e21dcc6050c0e17421dbc39d086e14d21dac5fd0633199c33242fb8a120a042a7428f872a0eb2146c54f0cca199c2e582a0831f04540c7865d06e2197c131c5ff0759098632f865c838717a432f85e08377194c2f5419f86c60e241b68a371451063e29c81150a9e197432f866883170db406a85e90cbe16120c4c549075a060e519865c8303031c0724167839e08820abc51b024f18143038654823b199c2e541158a721522084c0310211044629c85508173106420b838680f31144243403f8caa00b6303858880330fbc21c4003805a228401c88730006224409f8079003206040bb87ba803b00fc04340198172213c03c887f003200742c786570b3600b4450803910e6000c448813f020603d4088807b116628bc45f818d0816055c08b8295051d02e603c887f003a163c32b859b005a228401c88730006224409f80f50316049c02188870232102c20388bf1176114405c4079803200742c786570b42040c01c887301ea01e445982110ac2062408a816d109e221c00788bf082a048a08ac04d024101e64568111110e01e40fc801d0b1e195c2d0811c80f30444443801d0b1e))) (q (q (ReplayFast.packedGroup 6 0x15fe280857e88f30e6c23c4471889e11c23f3c1470fe9188628486208c930f843f345e78822179a31fc3890c7d17e61cd864886cb0d942fc44db86ca136a084c53905f503d607a810885a700ac1694a1f8a7e09fc326462b8c0616b425244df83ee07bc26f84fc88cb09bc315429988ca0a5c14c893c9333155415f498386fe088a440c0bf03011f0e05f80ee837f121c19e41798f8626640df8983028222020b4c16902f126663e18893131204bc4cc447182e211c2319c3510c6518661ad8618904320941a58820943b02143d249bb8826048a2e1c3f50b6300d43fc41c98b8616c40e445418a82081a4d9c413009204a24d8c04900c525fe2cc856b08c12036406847f105d119e2338192925b013409048bd850622f2460c44508c522fe1408742917b09fc3a248bb8066019a45bc049024922ce0248120915b148c3fe4855824a005c1eb411f823e088a020c04110a922661e2816c83ff012420a8124822f07fc08b408f80f6023a448c44902b1222e24a8887880a10a2021c0430346215243fc1cf10f31c4c144871490e71c5c435c2870e25218e0de855690ab102c08c484f891615ba425c07b0bdd211e29a8531085a114241fc389075520ee284838907091ff601481048fef0e8429a47f58286052444447f1804a286a0b5c44f02e205aa3f7c3e70fda2914231470b880a0f8438587ed8052286a336c0f101dd175e23f85508adf113423643f387220ec21b7c53f0bad0cae336866f0ade01ac195836f075505a60bf816885b300dc1f9830b05b11fa62d686028f871f0c0a18137029e21aa3e1c7c3029204c443c47c38f8621b23f3c131020d00fe078803e8fcb15ec30447d784be24e23e1c13d12fd176e1c9841f0bb60eb23e0c39307591eee1a683aa89a7134c19984ce8aff14e428d857f0a991c3650d870b88521bde2e485988de714241c246778f760b3a0abc157075919d6199835e8ca30c6c197456989d615a2315c45b0a7a152a2b4c56906d10a161428743050e1d5a142c289050a1d12208c393082117de2a985f3876a0eaa208c38d07361c2a207c411081e0e1a2f3c70d072a20ea2c3c587075513d627a8a208a9f14e42f3854e824f146c09383aa877b0ef433845f185de25b22dfc8cb1096026c47d45b986b20eba122c56b08c5034e122850f01a5161e2ee85fc8b0b13ac28d455f848a157a2c1c47b0aa515b603d801e816b113c05a451f8a7e0a1c2a74479847616e2068c5890b0500fe28f803f01a211e4368873b0e721d0433a86770e7e0d8c275863f0a0214e4514858b070a17f42ff8601063228d413085fb0a9a0db42a3851b0a320f94222823b019e10142b6857d0e5e0ba412a84290bee17c22b6c6f50e6113561ff84fc88f31b4439d80d10a3e00fc39c87410e7e1cb4061856d06c628a42fe85ff0c020c6439f82610bf613ac31f85010a72153408a857d0a361464204827104760f7c17484290802170a1d1c62b024e28a2068c0d10da1059e02e80a481a31cc428f803f01a2059c39d87390e821ccc39e835500b6142c2aa86010bc61bd439783a304f20e141ba865105e50e8e034872b050e22d2165c069035622520b3c73b0e660d5426a40d18e6200fc06882450a1e1cf4069c555076d034628f873b0e821cb42848585070900fe39d86d10e6200fc06883a301a61ce41228a290bfa0c643a0853902ce17ca069c739007e147c1b18a290bfa17fc300831904c2178c25483590e66016c3a086750cee1cb406185d90a7214240e5857d070a153417081fb08f20b2c27484ef0a6e0f0424685bf04e2152a068c51f01a2034c37986f7145213ac2fe85ff0c020c6413085fb0b35034e01f80d30fda11662c3871081a700fc51486010bf6178c254873306b2034a068c03f0a3e1b4422c80d10e711bd61458655839e09a2068c731145217fc3008a350bc612a41ac873f0e660914287805b01a20da4328c2c90e6917ce397872b0baf0a1c1ee45d58bfa0c643a0872d0a7214242a7858585121caa165c36304c228d41b485490bee0b2c378827081a3138c2c28536807f1cc401f851f0e761b442ea839d0e7e1ce41ce8a290bfa0c6406881670a021cbc29f86f481a30344514416787020dfc145816681a31cb4068873e8bab1b4411f845986b2135201fc739007e1d02068c6010bf6175420f8710807f00fc36840a78be614a4167403f8e760344398851f007e28a41ac85fd0bfe18043048603063228d413085fb0af616b422c85d706d20db401780a70e7e166e29c85010b35029e173850f0a6a029c32845d78a3e00fc27184eb0abe1cfa22cc0d10e62147c01f848b0aae1cc415b8a290c0616b4304857b0bfe098451a835905ce175c1b4836d0a7200bc2a380a788b6116416785df0aee1c440db8059014a029c03780808baf143c27185330e2219440db80590a8a222c18789ba81a31cec06887310a3e00fc1738a2906b217f42ff86010c060c642fd85ad0e5a18ac39f86550bad135626a87108cab138c21e86510e22151402c89f1061e22c2068c73b0a3e034432a45d78a7217642eb44d580b213543964655945217f418c85ff05ce14e42eb85d90e590346398851f007e195406846f58a9a11ec39546558e2208bc39640d1945218042548359056e1c440db805913662224068830506ce26c22ebc261146a0da41b685490a8e) (ReplayFast.packedGroup 6 0x552020c449033201020e3c50f0525010602081c702b117ce1c985f303a10ed61da81d08d3313ac40841bf837e19de00d8017010d15a62b486a503621a622b4c1b9035a1a6a05bc4b90ce9009e01380b6806300c433b43e980f6297205ac173016900be1f4802e837f06fc34344f5872a13d21c6c38d0ad1245e50586868cef0fb433b80f4922b245c4b58929122925ae09a8133153524a609f892890db25c4193896a8fe30f9c3f8468f8f161e0c275878887bb0a0c1ee455f8abe1b1a345c5150aad1a1e343868a8ca70cbc53b462586820dc41ba83ab0ca61892344c14d028e21b2343c6890d1e14e41a38687152611fc33c4a9386360cac54a854d0bfa0dc41d5464187be19024d7c227087925e62fe83190211157e27586ba8a6b14041c9853f135d0d261c4834883032554549894881d3155412783a10a1e060407485350abd17c62f88978954f08e4280858484c70e4c1314a4585121bca230c44507ce118452287f0935311ac4d44aa581262422421c0931085193629f864d076a1f02551c2790c8d2a861d683710c692a7e13c86f28b0f0e242c341af835e035a54ec2c9138928ae0d682831455088628881d9044114d606381e7044503a606380e88a1b143421685348b27030c2c94a9b911221ec095886e87170a2c15e436d87160db243ec1c310f92a661ca8a73818629ca53ac35b0ccd1efe1a787be830b181c240402f805e061237ec0370df929360f680ee92a725e428b8952947f06cc53a4917924e245c097885a945729c415249b384de1a522a7c38d09d614042a743318a020cc2131c4eb04c50ebe1d0824d01cd028e05183ae881f17ec2c241af895206ba153c235054d0eee1a089b281ef0fd42074005881611240cc8004811b297c528808d077603da2f0c5e1075927d62f682b891a702c407747ff83621d1a12fc8d30122216a100ca4d0101065612f819504021ffa4f7c2350e2127ae4f78a2b13d612344f649ef93de27d424c89f8942b276c4ca812d1341260651f8a148387051409c898081c70d2c16481c281bb038c06e8386952f037c0198a3a8fdb0f9c3f64a95890a0c6431283750a99287e1ca838487bb14e41ee49b388fe0c6c19585d68c8f0e4c323469587720a8a321c3710d2913ce32184f280a7014c09245678726159c50f48bb8a0208e4146464989f60fbc21e40a78582029a14cc64905320a6c4a7441780920c3c21f80691176105c06389b292672a4c4aa825504be24ca2f5c0c7073e17aa549c25504b624d20adc44702b52a465228206951f02544694a8d928a240404988e29517004c006806295131244460448f891e2302002c119000a0562543c5fd06320dba3ebc9690fae2532542c12f0282266a504c2e506291f9624a849b142d125e19387ee80330f2c00c40a38fca028a249c4971392124c4e34497892e12545044a8381c2018a540c3790b9529fe1c983b0865f121418c832e8b07113c1354531874214c21d2c1430fd9080e284820286630a0c2c1432f86620cbc1ba83a4841308240904a7d80460f6c19382ef059d29ee32f86208bb7176c0f9458b89d6162a523c21d079a144452340ff818e143c12380fe82cf06cc0b34a7987120db22b0c38906d114de1cc8536872f0e5c2b041c38716070a535c07b1485177653586088b9717742e54a778bfa0eba2a5c5390a9529d611482a48b2708bc2c94a7380b229ca337c4370625197e32f866e94e708bc06b4a0b802e006c1628087066d22d604888b48bb713540f745c193e21514505459d8b82167221cc23b0bb5032605e80c8881f103c21c40bb87f2294a057c0bb015d29c61c983b889471fa42514a6f826a010214dc297053624fa324c29912a91796081810104cd16161c6858488470e5c2114521871a13ac2f2411b8c92148408d46438782190a536c4eb083129ae2b982a294d3057c13642a783660a9a1dcc3b90759049e1c9812694cf08dc532c1b3054918be1a0862e90230b2440841b5863606d2408c38d06d11f7e4748895012224122d1c0bf0b4517ae28985ea8b9f06b40d987c8865b031c12080e6836b0d1419641af8b9e0a920d4c1a9102206d43e441a9835206bc3ef44df83ee0fdc26f454989d615221e5c3c3079506fe1e782c507a606fa074c8b701d1298e19e84b5066d29860b8847294bb01140434a5780b621a2527c1210246014405c4a47824a0144110438181fa04040bb437f86fe0e041114a41889e11b21e5c3cb08d928fe2a28a10947b0dfc1c08220947701140314a39878a0f4427e4a378476254a512c17508e508561e38a2484270854109838693c326dc4f0849513b90f1e1e383d108d9194623f80850ca128ce14486d2945f01643904a2d83761632512c3f709f9274e11d87228a3f1dec280851e935f0a1c2c349a988d20f5a42ac77b0a3f147c3aa463d8a72161a28dc7870cda146a18ec39f01c905961308a35071a13ac1b4831d02c90d261a482c90c7a0eaa28dc51b0dc5055e28081568a371ebc3db839b075a18042fd84a90e4a08ec1cd847906f2146c27587a886730ce419e82e306c10c7618e85468cdb02fc33645c580160034043451d8b8a147210fc21f0a8d075606080ee818b03144d789d304b6278a062c0c5135609544d440c584be095c4e840af83aa031405740ff820603fc111416586c605923fac0ff10a9)) (q (ReplayFast.packedGroup 6 0x14a405386270c36117c21484250a0205442728126833701cc037819b1359173604e88b08b8b22c44768361066916a6192832313fa1bf44f44473864a0c9c4f8830513d10df64ff864313410aa615488b0866b02744f842a9813623b2151c8ed013e27c20d4c2e706b9066e0b589088227066c08989bf022b1f543a74113834e044c15481a904f21a2c3a787850546173413087b30b52045419a87b083530a4c154411392ba03c4159865f13b6044c06987230dc208ec3d8411382261b820d2c33306f9066e0cd81a5137e06a441881b110110aa64f285ab0f0906960e2819b8e1e257407882b313b6066c2e28a3b11621c8c09c81511342085c4fb419b92ba0acc0d382a908e62424391874f033606944d689ff02de1ba2376c4fb14a5197e32f806911620164384465f80d21bb432f88b08fbb0ad436c805d0d9d0ad602c82b48fb31e0404287468fab06ac391470980b61f7232fc05d0e11044e391805911621c8c3b1874f1166044a239c4730cbe27f23e9c6db0dbe0b2436c47d18efe116c3c547cf8f0e09fc3bb470f937e1ebc476809f0126026c4f8890911620d8433a830f13fe12544fb46e993b6265450a814503fe22c232fc65f0e811a2e079895c8cbf1fec22d87f284631c6411887588c9b04d44c2461985121962306c8630579181602d80590fa903a62aa80e8857706f42aa82ba8bdf06f44cc45e186822a4a2eec3db0fa116fe14a86e88b7700943874513864e1f3a104c04d04110e961f083a48a2310142dd425f8b7e097c04b8842878f06e41e343838a260e0c28886048907024c428445389060584229423d858a08f22ebc05910b901f6041807c823b0a0408e453f835a14fa2e8c50f048614ca2dec3370d0d0ab622d82ac87c70f8c0f845b3839e110c10e8a3d02c202e43fa411f82c2057c1eb801f0a26047a112c46f108d014e02982248b570a0c3a7454b850622fa298c2810ec5143614185d689e710dc30c44a1846a16aa21cc437073a186220bc05304450fd6164871a83c308ac0f043e38b6607ba029c3870172014a057c1cf015e29a400f43d194d2032a1e6c42105ed0f1e0d68750877302e42fa433589c60cd2156c34d0941034653980d10b250aa615489bf055a2792154c2b105510cd6123850f0a61075e0eb85b881d3093c1d0850d01d10bee04d893c856f140421c42af850e1932154c2b7137109ce1fa83ff0a6508f619e868683c30a041ca83b90541076e5438a2283af06e42ee418f8a7222ec1ca818f075a0e142fe85ff0a0a141c18c82610aa2152c1f1844509e5047617d822b023907064588995029227da0cbc3950bc1060616283350d0d05563ba82870e9d02b6287822480831c4400ac2a9002a0af4020828b015a1c4c391871706b2197c1b740ad837a1c92020c7150e2606f4392872306b229ea00ac041002a0abc1e688730029010600a80ad10d60102056c01510f223640b7891b0ffa16542de82a9129e06f414a8810808305bc15482950082246445688d6808305bc0b88015037a02b446f88cf07ce041c2ca804103f221e2056c01510e6005415782a9015a188c43c40ad82be05bc0b88015055206f40aa887903f21c9452180410b2a1ff449188f9124a0254048848d123e215c20b892080830a542de87d8802b174415781bd052a255400a8253008205c40b78963123a075c46d404184a62554066893504ce073c46d804110c222cc49580ad147623f40cb860c815b00cc077404180e6024404e88fd12be24b433a892b0082259200ac2af11b60abc056896312aa0a5400a817d126a01cc52689670a8a06040774015852a06f415785d1019a02b44b182a912a205bc48e87ed0b1e165452f85bd038217bc0b6896507a21a2c11e81f90fa607840ed892b002a010c47e41c1951601ec47e809110c106064b1895502fa24d40f1818104e607040ad40ad855e0aa40de817502e2247446d87fd0b2a16f413b80ef055e25444aa829504e2060405683c703b620460fc87d98d1608f23e9c1f9129207f449589bb03c225840c0848d0fa5174633686ce8a470d642524415817222da1e6c87f04cd0ad602d871a855711ec15a4257879a0aaa0aac41502a906060c089330ba2095c49842b58b5e18ca154c2a9056a08fc43c896889c3077c07741d78a461fb20a5c1d709c105060a08145029626220a0c9b50282263a332c465069a199237fc31900d62a822d4c1ad050616a431b46e98dde1ba411a82290dfd023e0228333011d1f4624688c08f9f0f9401582ce8b7712342dd46ef8f9e1bac37486ee8f9f1f443e782330fb11f4611586e90fa11f3614187488e1f0f840a48a1a833311240cc81588c8701cc09780408bcf21b446e44118bce10441c4838f0e1d17464998946832b065449741838306151a29fc1b30f990a3629f827f05420a3432185d088c70f9c54884628e1b094c22046a5860a184234dc491088a0c9c23142f187d6081a12ac1390081061e0c3889083f700d454140fb83f6095452d80fa817700dc05d42dd87c204c42038428845b0b9c034420b831a29ba102c405004a0524178870c81cf08dc116871481bb0d541ac8836809f0ab407982ad05260a440e782ad05220a4c02780c701da09b403d83e91486260c073404f855a0a4c1488205041603cc06e826d009e01ec0434015802a0b720aac48700f2) (ReplayFast.packedGroup 6 0x164c2db802d1531091610f82490dcd087e125821f048a1c5411383790ecd0e363e08601081e1d821bcc7c10c0217ec254847906f216143b04245843e0e54122838d148a1f2a1c6c3bd0ea5091612283a30e4109161f687bf0e95087e12486e507260d72093c501072a14e42c584eb043e0e34138857f024e111419083e5048a171a10fc5010a7213ac10f8584877b164c14483bd0cb10fbe51986d487db164c14484f70cd618da0ecc1d9148d0f7e42f88670a8a21921e6c44302be1794086810f019616ca0dbc1b70a450ade36b87790eee0adc38b43a586b21e6a1ccc4a307590df63a982310f450dce0e7828b047e188c22189f507c50d7636a8a450da50d4e29a872a859b0b342768560866b13ec0fb405d80ba0f32118c08504610cce08180fd03e103de21f839f01ed0c7e4a2809b11c508c61a3847f0ca505a61e2810f08d605a2073c0e7046100060988000845f08d4117403187b600c208fc101023d03ee14b80fa8613049410e43078ace1cfa17dc34710450bae32d86ff0cc109ee13d827d1005017e02f8353084214da170c4f903a508061aa834f103d02e605c860504010b6647482d913950b6e241884885b30c9c4e242cf8262220a159c39900b60d2c2f442238a1e031c12382228553244404989ce845f0334183822f102d0a8e4a088db0136218210dc85d05f6235a107c2350bad083612385d28403017438041ff860e1bba0e1c44d06660dca0e0c35b00d100f6106803c83430d141a7882a83370b142de418781e603ba075c035009203ac2f58066830b0b9c1b0414393c6013c4ad412d808e185a08cc1ed0879044e1ce806881eb03d443e899c81eb03d409781c3131903d6438812d113502a60f482b301dd00260548008805f292c01740eb806a26c2070c0cb044502ee04d88ea8173181437540ab81c2256a03cc40d096601e2020c1c505660102000c3e1080e0b74309861514be164408c80011435029e3f487ba807b083c1c34031891a221a002c00513d200f405d8030807b22c447680eb000a27a4053803d00620fe40ba87f8814f23b4458803101d6265447680ab116100c600289e9014e0b9c0188309060a00dc16c8a5913ee27f44f8849911da265405b89a1012a24242fa892d1476031c05c40b782620b7437b87ec806327f400289e911da029c52c8030811b00f45294031916203ac4ca88b105ce17344f8830313ee07040488909016e27fc246870a800b029c01882e7000a03d447689bf028627f40c2830f13ee0f7c19f802b0582044c0cd89ad01f201cc0498909011a27fc24a8449080a061c2d284011496183c445842505a214140a684e7024d066e1fd803502e61fe20c2c2a3137d050e173847307ca144c294809f0402024c31389f100e624240c289ac81eb001401880f513fa0fec0ba85b081eb001401880a705ce23b423980f513e20c3c4fb85130a52189c1f282010bba01bc4ff80b7121103d628985290c4e0f94100848f00e601bc4ff89ad121205bc20e4005806223b405382e7132a0fb40d089fd000a26fc04f89f1061e27dc1d281430b321724049888b121227fc046c4ab0ce9001647680a7006206844fe819b132a0fb41738201064627c4262830f061a27dc53089ad011a27fc0ff8045000a051c09889db134217d4090820d0171001622480f50b1e297c528800502b226840ce85f5125a279410d80b883ff27fc1f688ed005624242a0800e811b02dc0ff8909134204c4046858f01e908060158200834326541f6802b05ce1ef42894185861e023c4fb85dd13fd00c647688b1006203ae04d89be806323b401880eb030a131451240eb806222c4476802b014e0b9c4fe83270a26177c2bb80ea830b0cd445840eb81220204484809d00e627c44ae89ad016e013c2f6816f13fe27944d081a10fc500c645888ed014e0b9c4ca803113fa02ae04e89f1033602ac4fb85bb0b1e29440488909016e05ac4ae89ff135a013c22489e5033a0562055c4c507de11c44d6809106be2424199821706f900c64ca88b1064e00c40e0812f1342024410b8908814f02ac18f80ab014e26fc4768185055203ac47680ab014e26fc167858f0b2e29442ba809f13e212ac4ff809312120b8403f818705b50b8601580931212020403982db87d226b2167c99507da00ac10340eb91da02ac05380eb137e06165528035008a019a075c2a901d623b405380ab00aa044c4ca817f13fa0c9c4df87eb0722122c4f883e506ba024c28583291212180419984d30bc627fc20d84450d360bd43f7861f05c206ac0c242a981d60d844f840eb91da029c04f89be8157029c15489be814f029c07586fd13d2029c47680ab01d613144f885a9097e27dc0cd802b05da0f7c100c201059d03ae055848b014e23b44fe80eb13e2132c25c835d13ee27fc22282eb132a0b6c18fc61113d10bae01a80670096011419e42db91da125c0a389db00d2037e07080df01dd03ae2d4811301bb0d543c640ab814e23b4089836113e216a406e40a791da22c42e280a713fa131419a40a7891622c404e89f1099612e44ff80a706520d72053c44513ee10141ed88b10226210405389e905b626540e087f10fde1184385858f0b2e166418f83f307220bac30385c90bfa180424084270a0214e429a837b0aca02ac03880ea814f111420283db00460c9c1778a7d0d56)))) (q (q (q (ReplayFast.packedGroup 6 0x17fc1308a3509c6106453c80b10e5e073c12083e307fe055439f85db0c8e09e41104155818e16c41d7412785021cb2061c389075a18242b98601095217f418c858905021424061855281f700fc07940d98e7600fc3988711046a0a34137874081ab1cec1c483ad0c0212a401f873113de0352069c7370a1a1caa01fc295007e034a06bc3890305034e074873b0712034c39e8359075617f42ff8a3506e603ea069c0e901ae1ccc069873f0e760e2406c85ff146a0dcc39782af0e5503a62ea80d994521cea06bc0d70e7603641d485fd063203a439540d7824e1cec1c480d90752035c2ff41278e7603641d485fd01f71cac18c836f0e5d03a6310872c81b3036407486d081b3036422c873a81b30b9c39e80e90e7e1554388806901b221a2074c73d0e760e241aa80e90e5a1424093873f0aaa093c07d82bc824f1cec1c48355075603a439686010bf6108c38840fb8e8209e431e40e98e760e241aa83ab0bfe28d41b9873b0e5e03a41a9873e81e3091c1d080c7017e0ebc07884e308321d02078c1f70b86174206bca3506e5030e1ca86f3018608ac0f082030bb20a9406b82750b3a082a071c347072a0cbc31440dd918a04bc4d140d189262734509849f141901ae29c818880bf14e41758546805b23244514015805a017c00a87b90cda1b9c03581bd01a615543ca805b0eaa0b2c394406b80be1ecc0db877b0cda1b9c3db81db0ea9017e035802d00be00543d8874f0aaa19b437080d30f22016c0de82cb0e4501ae10f802d00be06f403580d3057617bc2aa828b01e205a416a806901a20e541d686010bc612a406e82b5112a22ac45c80e30e3a0fd439040e3835605343a587490e9a14dc07140d180d20e94367406b843e00b402f81bd002a1e7429c834f0cda0df43728395144217f42ff8609063228d42bd872700d601641c58279014a15440418477067601a442d82b1012d01ae37287530e4e01641c5806b0ef20a1c44681c1138101ae34681cf03b203ec3d5405f80be06dc3ba87af0f32049c3a7405f80d60e540aa8245075a17f430483190af6017c3a8853904621e840db8777050e154423b872500b206ac05280830671017e1ca83ad0c0616b430084a90bc617fc130802d02ca1d2c3a6853908b6151c27180d10e92017c38940d1873a1744068871282cb06dc1ca83ad0c0616b40ed80cf0edd01ae11d866d0dc61b6c369847b019e18c431c831900d6193c1b887ba82ab005401687b10f6a0d640aa86e51446180c2d68753019e1e720aac7b50f6203c43d58753107e17f418c855706de0de43bc412784960dba07dc3cd07c5005607d87b301f600b400a80f10dce1e7c51085fd0632140437a885481f703ec00a81b701e21b840aa81ca81f7049c07d853d07260eb42ff8647055e05943a6412781f60abc3a540fb802a03c40db8515052a1dbc15b848b07260eb42fe831903a2191c28085390d0219fc30085fb0bfe098451a806b0a2a1dcc09384eb059a098c2c585470a3203ec1388457080a136c378416584c2059412c8548836f1bd40164015805a087c14a8015036e1ecc28d81bd0ac608cc2fe8a270f3d08ce18c851e836f0054016821f052a08cc0db851b037a158c0aa86370cd228d43c887990d321e9a06ec34f01b908ce0168515046609e40db831d0dc2072e28a89d3047d06de28a8aa304650056245821f0a2a06dc2ab80150f8628dc37341b78916087c28a8557002a28dc07780b10b421f0c36f40cf836211ec156402d805a1da401680cf0ec5034620d81b6819f00b40678515043e14e40e58395075a17f418c80d10eca155415d8279070a154427f83750a0e14141db8743072a0eb430085e3019a11f4124867d0cf61d6c1aa805b05ea190417940d18e860e541d686030b5a06c423d86330eb900b6144802d0e9e1e9c0688722851300b411d424b83620aaa016c289049600b2144c24b019e087c37380f10bde1edc1ac85090f5a1d541c482b88497033c284824b072a287c14483ad0c0212a454c87128497087c15f85ef049603c41c486de857f142429c82450cda1b7c1f78586857311ec14485f68497087c54f82ba84931b543ad805b06aa06ac0348895118606f41b04015843e005415f40978fbe0b6c04b809b119908ee33686e08467087c12541cb8cda1b52067c0cf0f62033c3b180cf0cda1b8411982b9047d033e067866d0491033e3368411052a0d740e587690ec219f433d8501070a14e41d6838d06c6098c31f84eb0b1617f42ff823b019e03ec18c857d04c20ba41b281d10a8e09c420483e5088a1bc20e5c0c304660e8c0e587ac87470eb430084a907450d76336841106ba1b9a0e5c1cb00b21ca21d1c3a3145e17e20c1c45b03061eea1bdc2c50d0e19dc53142e9872a0eb42fe831903a2140430085fb0bfe098451a853906c6162c2758a790c7e161412c85470a32033c0b2837b05d214421d2c6d30fa61f740d5888e871706ac3a94145932e27740a288c486f3087c1c542b985121d3a125c60d0571049e3ba86d70ef2049c3b9424988220eb430084a90ece1c9c53986e4848b0d3c1d2412b82560914542864c81a30e3c068412b848a21dc0958882848b2254542898a847f1ec43d9854f0f4d087e11f82450496087c39187b30e9e1ec41f68762848b087c12486e0843f08fc10f8769048a087c016c7550e52) (ReplayFast.packedGroup 6 0x167c08b405791d600bc4f68095120d010605d88ae805f00bc4578225017626f2017c22501b223ac11289bd07d2024c48340098012241c01788eb012a08944f6402f8012241c4de8023812623aa004c02f115e002409a89bc8013009401788af0012085c4cf813913b202a40204009805e22bc01288eb004627cc0e8813d133e17b410481dd1356278c4e88267018a03e4224807303d206740ae86971226015c00485a4805f009405088eb004a00bc075816f135601cc4f6803514760114033899f0332169c2ba80ab03b627cc18589e700560c8c04040eb93da23ac04f89bc805f23ac012803514760114033839f061e0bf44f9802f137a053409b89d9133e00f4496402f804a05bc4d58073005e02862fa80eb125900be012816f1356011401a8067060a279c18789f305ce267c0ed819903d62a5c2d289fb005e244a012c02502d101de2058405043d009611280248083053c0e2402581a6009445783e904450096111899300aa009405089bd025e085c020899f13b203d408289930446163c52f8077028504be4f6847713e627ac1f08204808302844de82231326085c4cf812f029e0102050c0a113d9088e1158222845f00540e2422b82d2089600a848913f9088e48388eb012a27b20a7c4c913f904d609a814f043f267c10b89f282ff05fc10f4221914a227c1938844835f06845098a11092227220d0c7e51396123424d89cc829706bc54082a481f7052c07d40e383422092042c08501c5087e45187e710dd03a612380e8841700543e2420380560f941938a54840303cc43440ad848602b20ffc901012a238a0b2c3a102c907de100882081ff265c4c2813d10ed02be06383af01fe073c0c18223006a0124057415182a21a220f9c0bf09bd0786096806283b7276409d899e83a327cc457815113b1038e23f80e281c30ccc070405d86ae01720bbc015052500fe0bb803e839708d453241c183661c4a0dfc1ad0ea506de0db815e837b07fc2df86ef045e1c120dbc4c301a5066e50e8754823704c408d417d89ba13f2032c04500c902660be80991196027c47d409981322a3a0b2c24d02c9065605e80c100c906261c985170c561eea0c1c1cf048207ba0c0c0c7048e143c1d0805281d3143c074413f827e224a072c0e5127105fe0a0817f0292261a0bfc14f028105f64a188dd012623fa035c39300d505ee25287e9076100fe229803e823f047c01f40af815e00fa0a3c147007d049e093803e82eb05d401f410d821a00fa0b9c173007d05be0b7803e82e305c401f416182c200fa0b1c163007d05de234803e82d305fc01f416788d600fa087c10f007d057e0bb803e8207057c01f40fd820603f405f824d03dd03860a28532802300440704165802208920aac0110705047e008811e815f0044057414780220f420a2c01108dd049e00889a88197004406541018022114207dc01107ad007e008801e81e305140788147029222aa078c5b5132103a61d0853281cb25a40ca894c81470e0401f4065802204042b6401b802a1562008c0110d0e005400d80650d521a9c350869f09d60d2434e81bf01ca29d2032c6790d0e0b0c16280a300ca1b0435c81ad0cee0cf40cd8a630c9612e454e86b080cb019400d8393075a17f418c82830c6d039623b801b0be60d3c00d40a7814e0ab2051c3d3079e121c00d80650726060419f83ab0bfa0c6405183310d95028e0088015003601941c98181067e0eac2fe83190aba0f241e9846d07aa13f42b480a307ba1af2051c39303020cfc1d585fd06320b0c2758a071432028c1ee86b4814708f40418181067e0c9c05140658036004435f86cd0d6e0e2403286c90f7603a42fe40658036004435f83890d6e1b34343834f075a17f430483190af6019411e8a7501061abc0b3869280cb11dc29c82830aa1006e00880150d761b142af86a307aa0f2427e86b3003619e40d680e500ca156434382c3140e0c841648a0f06b61ab2072c011002a0f541e484fd01e203944e740f180221562032c011002a0f541e484fd0ab2286200dc6b300221b142af86c7002a0f541e484fd07a61b0c236855d08e9005e15488f68023005400d8011002e06fc07d806501e2049c0798a570d09049e1bd81be81f71a1c161843881e3006c33940e986320f72073c5390239039626284ad030103660bd803e80370e8434382c300220b1400d8017049a02fc0df8087122e13cc531833d09621fdc03383b2802b005401f40d5903a2064164881a81a705f401f40c389f609cc0fb403f8e72039406c80e9007e1cc439d83890da228a406185fd0bfe18043968319146a17ec3a08539154e1cfc0e7824307c603ec13c85510e56034c23b847b0e7a035405881f309c629d439a83490e65035601f87310e7603943688a290bfa0c643a0853901d20364061872d0c0217ec553873f04860e242ff8a35039e0f8c07d827914620352072c74101d200fc39880e50e7e220409380e50e7e03a439d838911021bcc39640e581d200fc398873b09d61cd41a48733073e039407381270a9d036639780d9007e1cc4183873a81b300fc398873b07120eb42fe85ff0632098439785d901b203c439640d98e5e036436840fb8532110c2f6862281d3055407480fb0e760e241d685ff04c200fc39885a30e5e03c418341558e7600fc398874101f603a40638389075a)) (q (ReplayFast.packedGroup 6 0x266072809902de039404c817112ee25c406a88dd123e00a44ac84b712e6111407a897508c6179c22580ee81eb0f9c2a2897f05e1039606a88dd12b203944a1816b12e205bc48f80f512e611144bb84c912de044c3f687ef01de16642f3856b0896064c2a28974822701ec521865681eb12dc4bb40e5834e000a064c93704b6252a03ec12701a9007e38b807d003e03d40668067032a090c055c0ab0226083a055c0cd0a1e090c107812d03aa018a03ec0f50eea1de400f823914561d1200fc01f0ee9018605880550371007e0ca86d70312074c28783a1025a1b5c0c4876f144e17f424281d30a1e031c07e83a101920e1c16f81df00c207dc08b80e5003e02ac3b881b502c601f20efc1d3144e18042f1834f00aa1dcc074c39106920b2427182f7083603a20e9c7730ef603d402b877883131b5c07a818903a6077c3ab41e1899a08ba0efc773017e28a430085e30bf60cb404d877b06aa1de427583970e2d074e36b83a1032a02fc19641c794b20cd452941bd81aa049c0bf41b9874208320cac0f50eae06263ba81f90ee628a430485730e2e0a1451f414b82960a941b885ca82ff04fc0fb814082fb03740fb806a82c325e4147415f83ee0cda0a8c34d0311052617382d4828b0b9c16b406b862e01aa0a0c31100d504fe1ad806a82730c0c0354133860a01aa095c2f900d5049e21b806a824310cc0354119885e01aa08bc2ff00d5040621a806a81ff0c3c03540fb860201aa030c06100d50396172806a81bb0e7403540d58f52045c3db80d50f5e015c3da40d58f5e045c06a86e30f5228a430485730ea2128439240d58f6e045c3d787a9145217f418c81090eca0e2404783c70eee08ac4d940c181fe03740a482ce8173014c05c8416817b0d1432840bb91de22d448540b982ee073c0a340b59386133450140a3834e088c052409b873e01aa04ac101028a03ea034c5f110d101960bf8151028204fc43a404f84ca07d2024c8bd04f2195200ac31500d5004e0dc8232802305a41fb823c800703bc0018033017e28ec5468099002203bc00980bf000601a45468099061a005401980630092028c0b480d903c6043c0f0804f028a006a027c16104890056325814c8027000c0778033017a07a40af8065002a004c025804702d2113c0ef80df02da09a404a804f038e0e1c2958a8c812b03bc01980bd03d2057c032824300362a3200ac00301de00cc06f80628007000c10d801501de02fc0bb824300360c7c100401584be03bc0f481df02d2057c1348440802313040a64003802a025407782270006097c12980b504ca0654026801102d207b405c809b11b2235446888e1053a07f426b8024817321641ef81330a7e0562008c1730021025642d822701de0304001825f0146005404a8927027202d403d8265127607f438a837f0176006c4a240b581de057c0f1826c812b03bc0268121032a08441364015844e051c001401181de030405f80bd0006097c051815f00f60654026844104ca07c41fb801502fa00440de821a802b057c12f844104ca07c41fb80a3012a05da001c24901b2057c00180b501de078c134801504be0f2c32e814d01c90056077800304be04ac0ca80d902be0f2c0f183088007086c14c80a301de02fc12480d902be09ac0f681e314b2000c125821d147a074c093801b082628244b687d701a9000e0af81ed023219bc00a80b900050926077829904be0654026824903c624540ae411981b2057c26084bd023104ae124829904be013407781e3029a04ac0ae424984be0134134824884971f0c0de4249854608741424245828e0a6410e8223050a23f211fc48b045d08f60b48a4102bd08ee29d84e901ad00160a6800483ef0b8c0354015802a07da119c0150ffd080600a8200837b00540de40b9802a02e20c3c015030d035600a80d4845700543e74225802a1f42111c0150fb1087e00a868e838f00540e34217802a1a0a104c0151045081600a877e83f7005441341dd802a20920edc0151059074600a87808393005441741c5802a20d20cec0151051057600a871882b300543ed4157802a1c1a0a7c0150e05053600a855a828f00541484143802a201209ec015100d04de00a8808826b0054400412f802a1be208fc0150f09045e00a8786820b00543ac40f9802a1e0a07ac0150ed503ce00a874681d700543c540e3802a20ca06dc0151029032e00a8788818b170450740bb8a1e073c12180cb082d02ae08085d081530c4c03540a18cce01aa03bc0151015002622d800880d701ac03b81ad03661f1a04ac1cf04860b840a3811e80d71d24050809500ee01ac36c40a18f2201dc3c78a290c1215cc250871a812b1db43c7807704fe1e441c489b30f29017e22e84ef00bd01de00a877c80d71e443c78a290bfa0c6403b875b00d61e4c047c0bf015d01de084879480d71e443e68a7114ce1c6a033c01501e5015e2758647072601ac14b8156809f00541284041802a038c1a782fa806b0054406402f91e6243c04888c6804b07241384023805200e2004c025137a00240118906801300bc01289bd001227e401a808f008100d601280d8805f03ac012c015001227e40e284b713f9002601789ed001200944758057013e02744de88af12b605bc03b8035008a07ec02789ab1476019c4ec89e3089201cc1cf80db033a05641dc85a5133e) (ReplayFast.packedGroup 6 0xc642428205069e03cc05e861903a2041401b836b00c203a201bc3a1005600da036ca27040900ee37080670006019c0d386db069e026401d802b00d3009c0368001045a01a201dc06701161b7447d8027120100de03e80c902fa091c30e80370dd9007e01d801e81a70d0418d847f0c4a0cac32780ea81a30ed43e040c981ba06f201ec0670065007e01e801e8183122c33a40bb8916061205bc48b06bd02d609080d4812b05fc06a401f812a007a059c0b501a9004624580108153122c11e400589160012047c08f003d027e0c1801e8127059406a409184d2007a01fc0d5007e007a046c48b01ed02260ec801e810f055406a40818916095a03cc583003d0066245801880eb122c1e540738b46007a038c48b042901be135801e80db132c06a4065898a0352029c4c301a9014625b80d4809f12cc06a403d885a035201dc43101a900e60e7801e805f271444a82ef139100b6221801e8043019c04c400f89a200b2006c54b01d5002613780088017122c0a6400180162964007816900da013c01d8139025604cc07d83c30072122c09f802109721334006808b00ca00bc0008125021600f409180510432014a01cca59001e00e2005ca59001e002a036ca59001e0ff4005c00b007308bc0b4403184a6051a010c00f009e00ec09c813314b204fc005808b07b20ff4010803102d213340324031807205a40fa84b9099a041c05f859900ce1724018897c807305a4266802e804305a4006c48b097213344cb89f71302284446284611425000600688e711ea23340d18000801b02dc38589a4801700ec09f848b001e013c09c813314b2294c0b4800b001a008425c84cd011201bc03280390b32172416e806d07c210a42028a1680db0f6c2148031080604944d24065920621dc04888e4801f019401d800f027e08ba032c03b001e04fc1fc8a590479003e01d813306be1314260800e809f00ec09c813314b201b401d8139025604cc07d8a59009e296401d81330272019409580fb007901b60bc81e10181013e11784cd01e200f601e8a4e8077061401d8a590292059c0b4403b830a131401d8a5900da034a01dc185009e133426584c514b2034c081814907fa05140a486a5001600ec1e1812503ea03040e7808710f202ea027c185098a29640a2814901a6003401d83c507fa013c0b6406f91e2243404888c480db05140a4800d113100b606880d4805704fc06a400f8116025a003c093001e21140ba88a502de221422380071152226c2a280730406296444f400f800e024c437809f03e200ac44280c9114a059c25f8845114600a400784ba8057027c245889b000e22a443783eb012605c445288450a8a00a407a8207077e11142ca88a70c8a12cc25b802d09e1001e06c88a5012621140038325114207844554007800e094c0158885012605bc437806d021a16642b585970aea211401480d9114a0204037884d1096229c2ee81ef11560234451400780562214049816f10de226c08685970aea165413b884500520364452827500e20204037800680e322ac049832508b62284013c4cd01a9001e44d80d9114a04342ca827700562214049816f10de01b442982750a8616642b585970aea1604422802907ce138c0d3883d0102001c03a8071004e02cc2c683a7071e06ec2bc80a506d20cfc24782c7015201e4453406d889602c408685990ad6165c29485750b1e09740158885012605bc43788450052036445284e3107a227c110851305a60204036800700ea01c4037884d03ce225c08b8253109605b44538a390bba22ac29388a2822f073426c8a2d06d904360158885012605bc43788450052036445283e7040d00ae06c81530056034a046c52707e100ae06c808d113e0884015408d87fe0232015c0d9114a226c4228073005629242b88a5103ca049c0ad40d98126027c26188aa801f226c422807302a6163c52888ab036e0f2c2b788a7001e14bc0cc889d10f601341088128819322ac4378093108a00a404f848b099a12dc45088a7064a1114231409f845e024e444809301b2229c04f88a101922294248811701a903264448093013e228425e801301a9027e04f888881272224049812c813f027c42240a99142228c44f82ed0151024e45188890192058c06a8495114e21140498675109903260b588a3019222240d988a50936035444d88ab096a229c0c68467080a22941ed849b1136151445481910a2a109430a860b151207b408681c70441064600d88aa831b2294444849b01aa22ac25a88a7088a10140d583db03520ca4240862d114a182c5448a590441032645188a50326222424d80d5115612d44538845012621341058191031a2274064887a832722240c4c1ad0e2505ae0b48889002603540b1c4c1115501e603c80d8824f096c44b40d9911221140b188a501b205ac09388a082d7103425881a5012621320b1c16b02c621320b5c889012621120b1c4a703862224096c845013e2282093c49d01aa12bc4554117898e22aa077c1ad0381003e4268885001e229a064c92d04220134043807b04da051a057c0af003d02760d784cf01a901161a5835503b900ce04c88e301de07fc04e8869006601143e18062813325dc0a68099019206dc4bb40c98132256407781e301920396136801e813302640b88002813302640728113847e05a2072c16f0005))) (q (q (ReplayFast.packedGroup 6 0xc453f86010bf6025427585851402140c01289d500720412004c00901f2047c29e801d09d6022200ec53d01c6087c0444009844e0022007c065044e003c004c53d04de002402980690cb6198c18c8573006e002c1138243003227dc13f8551008e0a7a007c03d0022089c007801d00e6090c40981150f921bec280839b008a00ac02d401d801e007440186fb0a961964126866b0f92203c40985fb0a41007600788030a7203bc08e400f801600f411380ef0096182430185730b5a0a9402b807d04f211dc03b854b0122003c016401183d601dc008400f82e2106c0078001138a05cc4c583e1139a10144748029137e0074026899b0262008c2c785950b2e166452f82770a521724021890500f61c3400889cf04ea02b452e802e815b0b44275842a803b05c420d800f003a01ec04c833d014607da00ec171139a07e40b9898b11d200a400889cf05e2163c52f80ad133604c4021811b003a2412056c17100c629ac45b8096809b02b40268063025102b60b888b3012d0196077804100c902ae2d7805680cb015c2d7806480a30fe402880a0815301dc4db40a783ee0262003c113000d00260048006814b030400340a38176001a04cc0b7000d00460088006812b08ec00340938152001a002c005000d02460d080068027004c003408d82a2001a045c17b000d022606b8006810f029c0034085819e001a041c08d000d017602e800681030e64003407d8a46001a03bc23f000d01d6112800680e3075c003406d8102001a034c665000d01961ee800680330064003406380ea001a030c071000d017e4f0800680b7147400340578c66001a029c465000d01464278006809f0dbc003404b8b72001a024c59b000d011e24a8006808b107c003404188f6001a01ec45b000d00ee21d8006806b0d0c0034031869a001a015c351000d009e1ac8006803f06c4003400b8016001a00bc4a5000f001c07c801f004e0334033801709c6234c0cf4027800e047a00bc007023e001c00b8045003e0334033809900d2000a00bc017000e14e40754017806200f4015803b0082006c003801f072a0eb42fe8319004e14042a6803503a2001c118813d09d6005a020c02b0082037403e800703a2007c00382310ba204d43df820a807b001c102801f019a0d3c01040318062014c032801f019a00f2018c0310056001c0e8802b067e007c1ca8007075a18242bd8231041601640514041800e082411881428063007c1ca8007075a17f418c80470082057c050808308ee013c024834f033a03442a681fb09fe00c2024c1a7003e0e5400383ad0c1215ec06280a500b20562020c007008203140ce80350bc20722023c01f000e033402880a100820082013c007003e01dc04281da800f007c0138395075a18242b980070e5212843aa40278f66001e003801f02c2009a018c0dd0a59009e003801f0b9e039a003c031004e1d9c013801f0e2a016411a80cd008e001c033885f09c209bc0bb8090808f1c5400f80cd045a0374023804900c5011e00f8235019a011c02580670a9605dc4b483870a4a2542024c06703a9009e018801f004e173c02487e1102608d402c85390506052a024c01f019a019c3918243003e03340554027804e09bc01c801f051e18242b980570486012402d81cb0e25016e00f828f0c1215cc30085e30bfe28d42fe8319072a06b415282350e421c7429c83bb0c6a0f8c38f837514b20acc0644057803e0a3c304857300621d4c39384a1003d009e00f80cd004e019c00d895c804f007c0138057051e18242b9805b054e007a02dc05b003e03340338189127d016e00f838f034e012434a40578486007c0668723046a019c4a740278f4e007c066806712ba090c4a782350f2e0d3c04c8001004e255c14d82c10d22063a01bc27b054100c60188036807700ac0454031803e02c401d803100b2007c11c818b0e4100ee058801f04720e6c06680670f66065c1d6805b0bfa1e7c242834f09ea02641bb802b0f4a066c3174031803e08e40588030806f007c06681868063007c018818b0f4d00c60cb801f807600dc00f87b300ae00c404787630a6204243388573147e1c8a018c24d006e09fc137803113ae1c8c11481810ec5015e3d987a70f62015c2d5803680af00dc2a7803f846e1c8a00fc03b00da0224030801f0f2e20ec3ae401f80c20224043806d00ae093407e83a10a2a00dc05f834f144e17f418c80950cf619f43b0838900be0e14088871509fe141428381b3018626cc3a1823108fa1d7c1e0803f0c26024c00f80e10166138c1a48424812b17f418c8089021200da030c06d00c1022603680370f3e1da40068a270c1215cc51f8728810f05dc036c057074202fc06381b9015e00c420a80ac80c3152c01b405780da09e40438061006e0a04044800d00ae1d82044c0bf0482027c039808909a9021e0308393006e0eb42ff826100da09f43aa803714da1d32036c06100da00dc1c983ad0c1215cc533872880db191c030c03700c200dc3ce8a270bfa0c643dc81090c6a1d9c27f8371018e0904036807309c61eac1a4809b017101b601b81bf136501861418752806f047c075806d0c0217ec2ff8a35040a03e401b80cb043e1a642b082c700c20414290815c80c3026c10280f3042e031c03080d303a1018604a802b03ee02d40438386806f01b430085e30bfa) (ReplayFast.packedGroup 4 0x18042f18391059201743944005800a002c00d800f04de002400e824d0046006c007803d02ee152c50280790021008e007801d04de009200ec01b001e09bc0778009007a019c019897b128a0074051817100de0374072821302ed008600d802b0041007e00589c6803b028c053400f8036003c01580f9023e20fc2fe8319009e03ca007c01b00460074047800f003e0712007c0eb01e6003c00d401d803600740ab812f001e053a00ac06b0002005200ec0cd00ce007200fc01b01b604dc00f8619008202aa00ec01b003a1454011c00901d5007606580eb0a72006c0758075023e00c41ca83ab0bfe09842a3801b09c6047c0058033000225b407c82c906ce007402a80ff135e065a00ec00b10d201640ae401b8f3e081400e879900361d7200ec023003a002c0338025817e031c0578073013e01dc08784fd01060184036809c80470814137879900e209f43a5401d840a03bc00580771289006e4bc804a8023192401d400980120074008801b01de02a2008c023003a004403288128047004401f801d823e0046018801114fe18042fd85ff04c217f418c8393009200441c9800f0062006c00480f3007a03bc045841b010e11dc046895313be017c033817503e500463a9800f944e180c2d680848013003c00d8009023e004411380cb01f2)) (q (ReplayFast.packedGroup 3 0x6a001c0051071000600181f7001600040318077001e001407789c9128a019c04d801501be22dc4db899b02761ca2000c01b001e001c005800101de0072001c00b001a01dc001400d801e001c07f80ef001a01dc44a400d80360014007800700ce00640808119067e03fc09c801100fe106c0778077012e0b6404980a508aa05cc07689cd002e269c0dc863b0cba00342b9899b04aa0a9200cc00f0036001c09c80ef0032007603b82d88023003c077800b00ee23a2003c0210036003c002800903ee026c0038141083600ac07780a108ee1ecc3d683890101001e52c800900a2001a004c0050f5a006c00287b30096) (ReplayFast.packedGroup 0 0x480770002000c0098099003d000e0138003006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17262 : (runProg 6 (evenMask 217) (s17262,get4 s17262 0) p17262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h63 h64 h70 h78 h79 h84 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5522 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1371,(R (R Z7796 u64 64) u94 94),Z1371,Z1371⟩,(R u113 Z2558 113),Z3760⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z6801,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u63 Z1579 63),Z2810,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7067 u16 16) u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1874,(R u63 (R u43 Z3005 43) 63),Z5012⟩,⟨⟨Z1149,(R Z7402 u94 94),Z1149,Z1149⟩,(R u107 Z2230 107),Z3417,(R (R Z5270 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,(R Z5756 u112 112),Z35,Z35⟩,Z1409,Z2647,Z3811⟩,⟨⟨(R u8 Z372 8),Z6842,(R u8 Z372 8),(R u8 Z372 8)⟩,(R (R Z1648 u16 16) u64 64),(R Z2864 u64 64),(R Z4568 u106 106)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z7302 u16 16),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z1955,Z3080,(R (R (R (R Z5202 u15 15) u79 79) u84 84) u106 106)⟩,⟨⟨Z1166,(R (R Z7538 u64 64) u94 94),Z1166,Z1166⟩,(R u107 Z2278 107),Z3517,(R (R Z5294 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6597 u64 64) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u90 Z1442 90),(R Z2680 u84 84),Z3840⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z6872,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,(R u49 (R u1 Z1688 1) 49),Z2880,(R (R Z4688 u106 106) u126 126)⟩,⟨⟨Z1001,(R Z7335 u16 16),Z1001,Z1001⟩,Z2051,Z3165,(R (R (R (R Z5220 u15 15) u22 22) u79 79) u126 126)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z7661,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,(R u49 Z2505 49),Z3599,(R (R (R Z5321 u22 22) u84 84) u106 106)⟩⟩,⟨⟨⟨Z182,(R Z6771 u16 16),Z182,Z182⟩,Z1480,(R Z2756 u22 22),Z3878⟩,⟨⟨Z608,(R (R Z6930 u16 16) u70 70),Z608,Z608⟩,(R u43 Z1792 43),(R (R Z2942 u105 105) u125 125),(R (R (R Z4932 u15 15) u79 79) u112 112)⟩,⟨⟨Z1077,(R Z7372 u16 16),Z1077,Z1077⟩,(R (R (R Z2101 u72 72) u102 102) u112 112),Z3318,(R (R (R Z5252 u15 15) u79 79) u106 106)⟩,⟨⟨(R u90 Z1337 90),(R Z7767 u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u49 Z2526 49),Z3653,(R (R Z5409 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5546 u87 87) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1391,(R Z7836 u64 64),Z1391,Z1391⟩,(R u49 Z2587 49),Z3764⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6819,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u63 Z1590 63),(R Z2836 u87 87),(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R Z906 u22 22),(R (R Z7144 u64 64) u94 94),(R Z906 u22 22),(R Z906 u22 22)⟩,Z1878,(R u63 (R u43 Z3018 43) 63),(R Z5024 u112 112)⟩,⟨⟨Z1153,Z7429,Z1153,Z1153⟩,(R u43 Z2243 43),Z3437,(R (R Z5274 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5766 u102 102) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1418,Z2651,Z3817⟩,⟨⟨(R u1 Z414 1),Z6846,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1656,Z2868,(R Z4584 u126 126)⟩,⟨⟨(R Z988 u87 87),(R Z7310 u16 16),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1996,Z3095,(R (R (R (R Z5206 u15 15) u79 79) u84 84) u126 126)⟩,⟨⟨Z1206,Z7584,Z1206,Z1206⟩,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3545,(R (R (R Z5299 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6730 u64 64) u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u90 Z1451 90),(R u49 Z2694 49),Z3847⟩,⟨⟨(R u107 Z554 107),(R Z6883 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1742,Z2884,Z4712⟩,⟨⟨Z1005,(R Z7345 u16 16),Z1005,Z1005⟩,Z2060,(R (R Z3181 u46 46) u64 64),(R (R (R Z5226 u15 15) u79 79) u87 87)⟩,⟨⟨(R Z1276 u26 26),(R Z7681 u64 64),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u113 Z2509 113),Z3613,(R (R (R Z5335 u84 84) u87 87) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z6778 u16 16) u64 64),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R (R (R Z1515 u77 77) u94 94) u125 125),Z2764,Z3882⟩,⟨⟨Z616,(R (R Z6981 u64 64) u70 70),Z616,Z616⟩,Z1840,Z2952,(R Z4940 u84 84)⟩,⟨⟨(R Z1090 u87 87),(R (R Z7376 u16 16) u64 64),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R Z2176 u46 46),Z3324,(R (R (R Z5256 u15 15) u79 79) u126 126)⟩,⟨⟨(R u90 Z1347 90),(R (R Z7781 u64 64) u94 94),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u49 Z2530 49),Z3708,(R Z5454 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5577 u87 87) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1397,(R Z7845 u64 64),Z1397,Z1397⟩,(R u113 Z2604 113),Z3773⟩,⟨⟨(R u8 Z354 8),Z6823,(R u8 Z354 8),(R u8 Z354 8)⟩,(R (R (R Z1622 u79 79) u87 87) u127 127),Z2844,(R (R Z4289 u84 84) u106 106)⟩,⟨⟨(R Z932 u84 84),(R Z7172 u64 64),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1884,(R u107 Z3041 107),(R (R (R (R Z5193 u15 15) u22 22) u79 79) u84 84)⟩,⟨⟨Z1157,(R Z7452 u64 64),Z1157,Z1157⟩,(R u43 Z2247 43),Z3489,(R (R (R Z5280 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5779 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1422,Z2665,Z3826⟩,⟨⟨Z459,(R (R Z6855 u64 64) u94 94),Z459,Z459⟩,Z1661,Z2872,(R Z4616 u126 126)⟩,⟨⟨Z993,(R Z7321 u16 16),Z993,Z993⟩,(R Z2021 u47 47),Z3101,(R (R (R Z5212 u15 15) u22 22) u79 79)⟩,⟨⟨(R u8 Z1211 8),Z7645,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3557,(R (R (R Z5304 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6747 u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1464 u84 84),(R u113 Z2720 113),Z3860⟩,⟨⟨(R Z586 u16 16),(R (R Z6918 u16 16) u70 70),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1755,Z2891,(R (R (R Z4922 u15 15) u22 22) u79 79)⟩,⟨⟨Z1009,(R Z7354 u16 16),Z1009,Z1009⟩,(R u8 Z2065 8),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R (R Z5231 u15 15) u79 79) u87 87)⟩,⟨⟨(R u90 Z1283 90),(R Z7701 u94 94),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u113 Z2515 113),Z3618,(R Z5360 u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6784 u94 94),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z2783 u102 102),Z3886⟩,⟨⟨(R u78 Z815 78),(R (R Z7030 u64 64) u70 70),(R u78 Z815 78),(R u78 Z815 78)⟩,Z1856,(R Z2968 u26 26),(R Z4957 u22 22)⟩,⟨⟨Z1125,(R Z7384 u16 16),Z1125,Z1125⟩,(R u43 Z2213 43),Z3372,(R (R Z5261 u15 15) u79 79)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R (R Z7786 u64 64) u94 94),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u113 Z2550 113),Z3719,(R (R (R Z5482 u22 22) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1401,(R Z7851 u64 64),Z1401,Z1401⟩,(R u113 Z2617 113),Z3797⟩,⟨⟨(R u8 Z363 8),Z6833,(R u8 Z363 8),(R u8 Z363 8)⟩,Z1627,Z2852,(R Z4384 u87 87)⟩,⟨⟨Z959,(R Z7297 u16 16),Z959,Z959⟩,Z1889,(R Z3073 u64 64),(R (R (R Z5198 u15 15) u79 79) u84 84)⟩,⟨⟨Z1161,Z7507,Z1161,Z1161⟩,(R u43 Z2251 43),Z3496,(R (R (R (R Z5287 u15 15) u79 79) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5845 u112 112) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1432,(R Z2676 u84 84),Z3831⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z6868 u64 64),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,(R Z1672 u94 94),Z2876,(R (R Z4644 u102 102) u126 126)⟩,⟨⟨Z997,(R (R Z7331 u16 16) u64 64),Z997,Z997⟩,(R (R Z2046 u101 101) u111 111),(R u63 (R u45 Z3108 45) 63),(R (R (R (R Z5216 u15 15) u22 22) u79 79) u106 106)⟩,⟨⟨(R u8 Z1221 8),(R Z7652 u94 94),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u49 Z2494 49),Z3579,(R (R (R Z5310 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z6765 u16 16),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1469,Z2745,Z3868⟩,⟨⟨(R Z591 u16 16),(R (R (R Z6923 u16 16) u70 70) u94 94),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1780 u102 102),(R u49 Z2911 49),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨(R Z1065 u22 22),(R (R Z7364 u16 16) u94 94),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u8 Z2069 8),(R (R (R Z3313 u112 112) u126 126) u127 127),(R (R Z5248 u15 15) u79 79)⟩,⟨⟨Z1293,(R Z7737 u94 94),Z1293,Z1293⟩,Z2522,Z3635,(R Z5379 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6794,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1572,(R u63 Z2789 63),(R (R (R Z4200 u15 15) u79 79) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7053 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1864,(R u90 Z2976 90),(R Z4969 u87 87)⟩,⟨⟨(R Z1143 u94 94),(R (R Z7391 u16 16) u64 64),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u43 Z2224 43),Z3395,(R (R Z5265 u15 15) u79 79)⟩,⟨⟨Z1360,(R Z7791 u94 94),Z1360,Z1360⟩,(R u113 Z2554 113),Z3738,(R (R (R Z5497 u22 22) u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5527 u87 87) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1385,Z7803,Z1385,Z1385⟩,Z2575,Z3761⟩,⟨⟨Z300,(R Z6805 u64 64),Z300,Z300⟩,(R u63 Z1581 63),Z2816,(R (R Z4214 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7081 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1875,(R u43 Z3009 43),(R Z5016 u112 112)⟩,⟨⟨Z1150,Z7406,Z1150,Z1150⟩,(R u107 Z2238 107),Z3432,(R (R (R Z5271 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5761 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1410,Z2648,Z3813⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z6843,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,(R (R Z1649 u16 16) u64 64),(R Z2865 u64 64),(R Z4572 u112 112)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z7303 u16 16),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,Z1956,Z3083,(R (R (R (R Z5203 u15 15) u79 79) u84 84) u112 112)⟩,⟨⟨Z1167,(R Z7560 u64 64),Z1167,Z1167⟩,(R (R Z2294 u106 106) u112 112),Z3519,(R (R Z5295 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6715 u16 16) u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u90 Z1443 90),Z2681,Z3842⟩,⟨⟨(R u43 Z522 43),(R Z6873 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u113 (R u65 Z1714 65) 113),Z2881,(R Z4696 u112 112)⟩,⟨⟨Z1002,(R Z7337 u16 16),Z1002,Z1002⟩,Z2052,Z3167,(R (R (R Z5223 u15 15) u79 79) u87 87)⟩,⟨⟨(R (R Z1251 u72 72) u87 87),Z7662,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u113 Z2506 113),Z3601,(R (R (R Z5325 u22 22) u84 84) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z6773 u16 16),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,Z1481,(R Z2757 u22 22),Z3879⟩,⟨⟨Z610,(R (R (R Z6931 u16 16) u64 64) u70 70),Z610,Z610⟩,(R u107 Z1815 107),Z2946,(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z1078,(R Z7373 u16 16),Z1078,Z1078⟩,(R u45 (R u43 Z2103 43) 45),Z3320,(R (R (R Z5253 u15 15) u79 79) u112 112)⟩,⟨⟨(R u90 Z1341 90),(R Z7772 u94 94),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u49 Z2527 49),Z3654,(R (R (R Z5423 u22 22) u87 87) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5548 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1393,(R Z7839 u64 64),Z1393,Z1393⟩,(R u49 Z2588 49),Z3765⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z6820 u94 94),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,Z1599,Z2840,(R (R (R Z4236 u15 15) u79 79) u112 112)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z7151 u64 64),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z1879,(R u107 Z3028 107),(R (R Z5042 u106 106) u112 112)⟩,⟨⟨Z1154,(R Z7433 u64 64),Z1154,Z1154⟩,(R u43 Z2244 43),Z3439,(R (R (R Z5275 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5769 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1419,Z2652,Z3818⟩,⟨⟨(R u1 Z417 1),(R Z6847 u64 64),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1658,Z2869,(R Z4589 u102 102)⟩,⟨⟨Z990,(R Z7312 u16 16),Z990,Z990⟩,(R Z2017 u47 47),Z3097,(R (R (R (R Z5208 u15 15) u22 22) u79 79) u87 87)⟩,⟨⟨(R u8 Z1207 8),(R Z7601 u94 94),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R (R (R Z2457 u16 16) u46 46) u47 47),Z3546,(R (R (R Z5300 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6732 u16 16),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u90 Z1452 90),(R u49 Z2700 49),Z3854⟩,⟨⟨(R u107 Z558 107),(R (R Z6885 u16 16) u70 70),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1745,Z2885,(R Z4716 u126 126)⟩,⟨⟨Z1006,(R Z7347 u16 16),Z1006,Z1006⟩,(R u8 Z2062 8),(R (R Z3182 u46 46) u64 64),(R (R (R (R Z5227 u15 15) u79 79) u87 87) u102 102)⟩,⟨⟨(R Z1278 u26 26),(R Z7684 u64 64),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2511 113),Z3614,(R (R Z5337 u84 84) u87 87)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z6779,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R (R (R Z1516 u77 77) u94 94) u125 125),Z2773,Z3883⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R (R Z7005 u70 70) u94 94),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,Z1847,Z2958,(R Z4942 u84 84)⟩,⟨⟨(R Z1091 u87 87),(R Z7377 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z2177 u46 46),Z3328,(R (R Z5258 u15 15) u79 79)⟩,⟨⟨(R u90 Z1348 90),(R Z7782 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u49 Z2531 49),Z3710,(R (R Z5473 u22 22) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5578 u87 87) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1398,(R Z7847 u64 64),Z1398,Z1398⟩,(R u113 Z2605 113),Z3793⟩,⟨⟨(R u8 Z356 8),Z6824,(R u8 Z356 8),(R u8 Z356 8)⟩,(R (R (R Z1623 u79 79) u87 87) u127 127),Z2846,(R Z4304 u84 84)⟩,⟨⟨Z941,(R Z7261 u94 94),Z941,Z941⟩,Z1886,(R u107 Z3045 107),(R (R (R (R Z5194 u15 15) u79 79) u84 84) u87 87)⟩,⟨⟨Z1158,(R Z7457 u94 94),Z1158,Z1158⟩,(R u43 Z2248 43),Z3491,(R (R Z5282 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5780 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1423,Z2666,Z3828⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z6857,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1668,Z2873,(R (R Z4632 u102 102) u112 112)⟩,⟨⟨Z994,(R (R Z7323 u16 16) u94 94),Z994,Z994⟩,Z2032,Z3102,(R (R (R Z5213 u15 15) u22 22) u79 79)⟩,⟨⟨(R u8 Z1218 8),Z7646,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u49 Z2490 49),Z3572,(R (R (R (R Z5305 u15 15) u79 79) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6754,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1466,(R (R Z2731 u101 101) u125 125),Z3861⟩,⟨⟨(R Z587 u16 16),(R (R Z6920 u16 16) u70 70),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1756,Z2892,(R (R (R Z4923 u15 15) u79 79) u87 87)⟩,⟨⟨Z1042,(R (R Z7361 u16 16) u64 64),Z1042,Z1042⟩,Z2066,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R (R Z5232 u15 15) u79 79) u87 87)⟩,⟨⟨(R u90 Z1284 90),Z7708,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u113 Z2516 113),Z3619,(R Z5369 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6787,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1541 u22 22) u26 26),(R (R Z2784 u102 102) u126 126),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R Z7033 u64 64) u70 70),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,Z1859,(R Z2970 u26 26),(R (R Z4960 u22 22) u106 106)⟩,⟨⟨Z1128,(R Z7385 u16 16),Z1128,Z1128⟩,(R u43 Z2214 43),Z3375,(R (R (R Z5262 u15 15) u79 79) u106 106)⟩,⟨⟨(R (R u90 Z1356 90) u94 94),(R Z7787 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u113 Z2551 113),Z3733,(R (R (R Z5483 u22 22) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5709 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1403,Z2628,Z3799⟩,⟨⟨(R u8 Z365 8),(R Z6839 u94 94),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1630,Z2853,(R Z4408 u87 87)⟩,⟨⟨Z960,(R (R Z7298 u16 16) u94 94),Z960,Z960⟩,(R u45 Z1892 45),(R Z3075 u64 64),(R (R (R Z5199 u15 15) u79 79) u84 84)⟩,⟨⟨Z1162,(R Z7511 u64 64),Z1162,Z1162⟩,(R u43 Z2252 43),Z3498,(R (R (R Z5288 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5854 u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1433,(R Z2677 u84 84),Z3832⟩,⟨⟨(R u90 Z488 90),Z6869,(R u90 Z488 90),(R u90 Z488 90)⟩,(R Z1673 u94 94),Z2877,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨Z998,(R Z7332 u16 16),Z998,Z998⟩,(R Z2047 u111 111),(R u45 Z3111 45),(R (R (R (R Z5217 u15 15) u22 22) u79 79) u112 112)⟩,⟨⟨(R Z1223 u22 22),(R Z7654 u94 94),(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R u49 Z2495 49),Z3582,(R (R (R Z5313 u22 22) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z6767 u16 16),(R u8 Z159 8),(R u8 Z159 8)⟩,Z1471,Z2748,Z3873⟩,⟨⟨Z596,(R (R Z6924 u16 16) u70 70),Z596,Z596⟩,(R Z1781 u106 106),Z2916,(R (R (R Z4929 u15 15) u79 79) u102 102)⟩,⟨⟨(R Z1067 u22 22),(R (R Z7366 u16 16) u94 94),(R Z1067 u22 22),(R Z1067 u22 22)⟩,Z2081,(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R Z5249 u15 15) u79 79)⟩,⟨⟨Z1306,(R (R Z7740 u64 64) u94 94),Z1306,Z1306⟩,(R u49 Z2523 49),Z3637,(R (R Z5380 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6796,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1573,(R u63 Z2796 63),(R (R Z4205 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7056 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1866,(R u90 Z2987 90),(R (R Z4974 u87 87) u112 112)⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R Z7394 u16 16) u64 64),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,(R (R u43 Z2225 43) u47 47),Z3399,(R (R (R Z5266 u15 15) u79 79) u126 126)⟩,⟨⟨Z1361,(R Z7792 u94 94),Z1361,Z1361⟩,(R u113 Z2555 113),Z3756,(R (R Z5499 u22 22) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5543 u87 87) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1387,(R Z7814 u64 64),Z1387,Z1387⟩,(R u49 Z2576 49),Z3762⟩,⟨⟨(R u8 Z310 8),Z6808,(R u8 Z310 8),(R u8 Z310 8)⟩,(R u63 Z1585 63),(R Z2834 u127 127),(R (R Z4220 u15 15) u79 79)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z7117 u64 64),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z1876,(R u63 (R u43 Z3011 43) 63),Z5018⟩,⟨⟨Z1151,(R Z7410 u64 64),Z1151,Z1151⟩,(R u107 Z2240 107),Z3433,(R (R (R Z5272 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5763 u102 102) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1411,Z2649,Z3814⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z6844,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R (R Z1650 u16 16) u64 64),(R Z2866 u64 64),Z4576⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z7304 u16 16),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z1959,Z3085,(R (R (R Z5204 u15 15) u79 79) u84 84)⟩,⟨⟨Z1168,(R Z7565 u64 64),Z1168,Z1168⟩,(R u45 Z2309 45),Z3521,(R (R (R Z5296 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6721 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1446,(R u49 Z2682 49),Z3843⟩,⟨⟨(R u107 Z542 107),(R Z6877 u64 64),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u113 (R u65 Z1720 65) 113),Z2882,(R Z4700 u112 112)⟩,⟨⟨Z1003,(R (R Z7342 u16 16) u64 64),Z1003,Z1003⟩,(R u8 Z2053 8),Z3176,(R (R (R Z5224 u15 15) u79 79) u87 87)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z7672 u64 64),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,(R u113 Z2507 113),Z3602,(R (R Z5330 u84 84) u87 87)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6775 u16 16),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1503,(R Z2759 u22 22),Z3880⟩,⟨⟨Z614,(R (R Z6945 u64 64) u70 70),Z614,Z614⟩,(R u107 Z1818 107),Z2947,(R (R Z4934 u15 15) u79 79)⟩,⟨⟨Z1088,(R Z7374 u16 16),Z1088,Z1088⟩,(R u45 (R u43 Z2114 43) 45),Z3321,(R (R Z5254 u15 15) u79 79)⟩,⟨⟨(R u90 Z1342 90),(R (R Z7775 u64 64) u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2528 49),Z3680,(R (R Z5449 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5549 u87 87) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1394,(R Z7841 u64 64),Z1394,Z1394⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z6821,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,(R (R Z1619 u79 79) u87 87),Z2841,(R (R Z4244 u15 15) u79 79)⟩,⟨⟨(R u90 Z926 90),(R Z7166 u64 64),(R u90 Z926 90),(R u90 Z926 90)⟩,Z1881,(R u107 Z3033 107),(R Z5044 u106 106)⟩,⟨⟨Z1155,(R Z7444 u94 94),Z1155,Z1155⟩,(R u43 Z2245 43),Z3447,(R (R (R Z5277 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5771,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1420,Z2659,Z3820⟩,⟨⟨(R u65 Z440 65),(R Z6850 u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1659,Z2870,(R Z4604 u112 112)⟩,⟨⟨Z991,(R Z7314 u16 16),Z991,Z991⟩,(R Z2018 u47 47),Z3099,(R (R (R Z5210 u15 15) u22 22) u79 79)⟩,⟨⟨(R u8 Z1209 8),(R (R Z7604 u64 64) u94 94),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3547,(R (R (R (R Z5301 u15 15) u79 79) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6738,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1455 90),(R u113 Z2708 113),Z3858⟩,⟨⟨Z565,(R (R Z6900 u64 64) u70 70),Z565,Z565⟩,Z1748,Z2886,(R Z4724 u126 126)⟩,⟨⟨Z1007,(R (R Z7352 u16 16) u64 64),Z1007,Z1007⟩,Z2063,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R (R (R Z5229 u15 15) u79 79) u87 87) u106 106)⟩,⟨⟨(R Z1279 u26 26),(R Z7686 u64 64),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u113 Z2512 113),Z3615,(R (R (R Z5338 u84 84) u87 87) u126 126)⟩⟩,⟨⟨⟨Z194,Z6781,Z194,Z194⟩,(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R Z2781 u102 102) u126 126),Z3884⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,Z1849,Z2960,(R (R Z4947 u84 84) u112 112)⟩,⟨⟨(R Z1094 u87 87),(R (R Z7382 u16 16) u64 64),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R Z2178 u46 46),Z3331,(R (R Z5259 u15 15) u79 79)⟩,⟨⟨(R u90 Z1353 90),(R Z7783 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2532 49),Z3713,(R (R Z5475 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5667 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1399,(R Z7848 u64 64),Z1399,Z1399⟩,(R u113 Z2614 113),Z3794⟩,⟨⟨(R u8 Z357 8),(R Z6828 u64 64),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1625,Z2847,(R (R Z4338 u22 22) u102 102)⟩,⟨⟨Z957,(R Z7293 u16 16),Z957,Z957⟩,Z1887,Z3052,(R (R (R Z5196 u15 15) u79 79) u84 84)⟩,⟨⟨Z1159,(R (R Z7460 u64 64) u94 94),Z1159,Z1159⟩,(R u43 Z2249 43),Z3493,(R (R (R Z5283 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5781 u112 112) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1430,Z2668,Z3829⟩,⟨⟨(R Z483 u26 26),(R Z6862 u64 64),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1669,Z2874,(R Z4636 u102 102)⟩,⟨⟨Z995,(R Z7324 u16 16),Z995,Z995⟩,(R (R Z2043 u101 101) u111 111),Z3103,(R (R (R (R Z5214 u15 15) u22 22) u79 79) u102 102)⟩,⟨⟨Z1219,Z7647,Z1219,Z1219⟩,(R u49 Z2491 49),Z3575,(R (R Z5307 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z6758,Z141,Z141⟩,Z1467,Z2734,Z3863⟩,⟨⟨(R Z588 u16 16),(R (R Z6921 u16 16) u70 70),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1778 u102 102) u106 106),Z2893,(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R Z1063 u22 22),(R (R Z7362 u16 16) u94 94),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u8 Z2067 8),Z3308,(R (R (R (R Z5233 u15 15) u79 79) u87 87) u126 126)⟩,⟨⟨(R u90 Z1286 90),(R Z7732 u64 64),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u113 Z2518 113),Z3620,(R Z5373 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6788,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z2786 u102 102) u126 126),(R (R (R Z4193 u15 15) u22 22) u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7035 u64 64) u70 70),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1862,(R Z2971 u26 26),(R (R Z4961 u22 22) u112 112)⟩,⟨⟨Z1134,(R Z7386 u16 16),Z1134,Z1134⟩,(R u43 Z2222 43),Z3378,(R (R (R Z5263 u15 15) u79 79) u112 112)⟩,⟨⟨(R (R u90 Z1358 90) u94 94),(R Z7788 u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u113 Z2552 113),Z3735,(R (R (R Z5486 u22 22) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5711 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1407,Z2645,Z3800⟩,⟨⟨(R u8 Z366 8),Z6840,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1636,Z2856,Z4556⟩,⟨⟨Z962,(R Z7299 u16 16),Z962,Z962⟩,Z1949,(R Z3077 u64 64),(R (R (R (R Z5200 u15 15) u79 79) u84 84) u102 102)⟩,⟨⟨Z1163,(R Z7522 u94 94),Z1163,Z1163⟩,(R u107 Z2276 107),Z3500,(R (R (R Z5289 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5989,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1435 u26 26),(R Z2678 u84 84),Z3833⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z6870,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,(R Z1674 u94 94),Z2878,(R Z4680 u106 106)⟩,⟨⟨Z999,(R Z7333 u16 16),Z999,Z999⟩,(R (R Z2048 u101 101) u111 111),(R u45 Z3115 45),(R (R (R Z5218 u15 15) u22 22) u79 79)⟩,⟨⟨Z1242,(R Z7656 u94 94),Z1242,Z1242⟩,(R u49 Z2496 49),Z3585,(R (R Z5317 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z6769 u16 16),(R u8 Z160 8),(R u8 Z160 8)⟩,Z1474,Z2751,Z3874⟩,⟨⟨Z597,(R (R Z6926 u16 16) u70 70),Z597,Z597⟩,(R (R Z1782 u102 102) u106 106),(R u113 Z2921 113),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z1068,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1068,Z1068⟩,(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R Z3316 u112 112) u126 126),(R (R (R Z5250 u15 15) u79 79) u102 102)⟩,⟨⟨(R u90 Z1335 90),(R Z7762 u64 64),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u49 Z2524 49),Z3639,(R (R Z5385 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u101 101),(R Z6797 u94 94),(R (R (R Z244 u70 70) u77 77) u101 101),(R (R (R Z244 u70 70) u77 77) u101 101)⟩,Z1574,(R u63 Z2802 63),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7060 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1870,(R (R Z2993 u106 106) u126 126),Z4992⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z7396 u16 16) u64 64),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u107 Z2228 107),Z3412,(R (R Z5268 u15 15) u79 79)⟩,⟨⟨Z1362,(R (R Z7793 u64 64) u94 94),Z1362,Z1362⟩,(R u113 Z2556 113),Z3758,(R (R (R Z5501 u22 22) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5545 u87 87) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1388,(R Z7832 u64 64),Z1388,Z1388⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z6812,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,(R u63 Z1587 63),(R (R Z2835 u87 87) u127 127),(R (R (R Z4224 u15 15) u79 79) u102 102)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z7141 u94 94),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z1877,(R u63 (R u43 Z3016 43) 63),(R Z5019 u126 126)⟩,⟨⟨Z1152,Z7424,Z1152,Z1152⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3434,(R (R Z5273 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5765 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1413,Z2650,Z3816⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z6845,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,(R (R Z1651 u16 16) u64 64),Z2867,Z4580⟩,⟨⟨(R Z986 u84 84),(R Z7308 u16 16),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1962,Z3089,(R (R (R Z5205 u15 15) u79 79) u84 84)⟩,⟨⟨Z1201,(R Z7577 u64 64),Z1201,Z1201⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3524,(R (R (R (R Z5298 u15 15) u79 79) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6725 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1449,(R u49 Z2688 49),Z3845⟩,⟨⟨(R u107 Z548 107),(R Z6880 u64 64),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1731,Z2883,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z1004,(R (R Z7344 u16 16) u94 94),Z1004,Z1004⟩,(R u8 Z2058 8),(R (R Z3179 u46 46) u64 64),(R (R (R Z5225 u15 15) u79 79) u87 87)⟩,⟨⟨(R Z1275 u26 26),(R Z7677 u64 64),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u113 Z2508 113),Z3604,(R (R Z5331 u84 84) u87 87)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z6777 u16 16),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R (R Z1514 u94 94) u125 125),(R Z2760 u22 22),Z3881⟩,⟨⟨Z615,(R (R Z6958 u64 64) u70 70),Z615,Z615⟩,Z1837,Z2949,(R (R (R Z4935 u15 15) u79 79) u126 126)⟩,⟨⟨(R Z1089 u87 87),(R Z7375 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2175,Z3322,(R (R Z5255 u15 15) u79 79)⟩,⟨⟨(R u90 Z1343 90),(R Z7778 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u49 Z2529 49),Z3684,(R (R Z5452 u22 22) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5572 u87 87) u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1395,(R Z7842 u64 64),Z1395,Z1395⟩,(R u113 Z2603 113),Z3769⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z6822,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R (R Z1620 u87 87) u127 127),Z2843,(R (R (R Z4248 u15 15) u79 79) u126 126)⟩,⟨⟨(R u90 Z927 90),(R Z7169 u64 64),(R u90 Z927 90),(R u90 Z927 90)⟩,Z1882,(R u107 Z3035 107),(R Z5048 u112 112)⟩,⟨⟨Z1156,Z7448,Z1156,Z1156⟩,(R u43 Z2246 43),Z3488,(R (R (R Z5279 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5772 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1421,Z2662,Z3823⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z6852 u94 94),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,Z1660,Z2871,Z4612⟩,⟨⟨Z992,(R (R Z7319 u16 16) u64 64),Z992,Z992⟩,(R Z2020 u47 47),Z3100,(R (R (R Z5211 u15 15) u22 22) u79 79)⟩,⟨⟨Z1210,Z7608,Z1210,Z1210⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3553,(R (R (R Z5303 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6742,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1458,(R u113 Z2714 113),Z3859⟩,⟨⟨Z568,(R (R Z6917 u16 16) u70 70),Z568,Z568⟩,Z1754,Z2888,(R (R (R Z4921 u15 15) u79 79) u84 84)⟩,⟨⟨Z1008,(R (R Z7353 u16 16) u94 94),Z1008,Z1008⟩,(R u8 Z2064 8),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R (R (R Z5230 u15 15) u79 79) u87 87) u112 112)⟩,⟨⟨(R u90 Z1281 90),(R Z7687 u64 64),(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u113 Z2513 113),Z3616,(R Z5353 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6783,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1523,(R Z2782 u126 126),Z3885⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u94 94),(R (R Z7015 u64 64) u70 70),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u94 94)⟩,Z1853,Z2963,(R Z4949 u84 84)⟩,⟨⟨Z1122,(R Z7383 u16 16),Z1122,Z1122⟩,(R u43 Z2212 43),Z3339,(R (R (R Z5260 u15 15) u79 79) u102 102)⟩,⟨⟨(R (R u90 Z1354 90) u94 94),(R Z7784 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u113 Z2549 113),Z3716,(R (R Z5481 u22 22) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5669,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1400,(R Z7850 u64 64),Z1400,Z1400⟩,(R u113 Z2616 113),Z3795⟩,⟨⟨(R u8 Z359 8),Z6829,(R u8 Z359 8),(R u8 Z359 8)⟩,Z1626,Z2850,(R Z4379 u87 87)⟩,⟨⟨Z958,(R Z7295 u16 16),Z958,Z958⟩,Z1888,Z3067,(R (R (R Z5197 u15 15) u79 79) u84 84)⟩,⟨⟨Z1160,(R Z7482 u64 64),Z1160,Z1160⟩,(R u43 Z2250 43),Z3495,(R (R (R (R Z5286 u15 15) u79 79) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5792 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1431,Z2671,Z3830⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6863,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1671,Z2875,(R Z4640 u102 102)⟩,⟨⟨Z996,(R Z7326 u16 16),Z996,Z996⟩,(R (R Z2044 u101 101) u111 111),Z3104,(R (R (R Z5215 u15 15) u22 22) u79 79)⟩,⟨⟨(R u8 Z1220 8),(R Z7651 u64 64),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u49 Z2492 49),Z3578,(R (R (R Z5308 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z6764 u16 16),(R u8 Z147 8),(R u8 Z147 8)⟩,Z1468,Z2742,Z3866⟩,⟨⟨(R Z590 u16 16),(R (R Z6922 u16 16) u70 70),(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1779 u102 102) u106 106),(R u49 Z2902 49),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R Z1064 u22 22),(R (R Z7363 u16 16) u94 94),(R Z1064 u22 22),(R Z1064 u22 22)⟩,(R u8 Z2068 8),(R (R (R Z3311 u112 112) u126 126) u127 127),(R (R Z5247 u15 15) u79 79)⟩,⟨⟨(R u90 Z1287 90),(R Z7733 u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u113 Z2521 113),Z3632,(R (R Z5374 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6792 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1545 u14 14) u22 22) u26 26),Z2787,(R (R (R Z4195 u15 15) u22 22) u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7036 u64 64) u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1863,(R Z2972 u26 26),(R (R Z4964 u22 22) u126 126)⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (R Z7387 u16 16) u64 64),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,(R u43 Z2223 43),Z3380,(R (R Z5264 u15 15) u79 79)⟩,⟨⟨(R (R u90 Z1359 90) u94 94),(R (R Z7790 u64 64) u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u113 Z2553 113),Z3737,(R (R (R Z5494 u22 22) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5753 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1408,Z2646,Z3810⟩,⟨⟨(R u8 Z369 8),Z6841,(R u8 Z369 8),(R u8 Z369 8)⟩,(R Z1647 u64 64),Z2859,(R Z4560 u102 102)⟩,⟨⟨Z982,(R Z7301 u16 16),Z982,Z982⟩,Z1953,(R Z3078 u64 64),(R (R (R Z5201 u15 15) u79 79) u84 84)⟩,⟨⟨Z1164,(R Z7535 u94 94),Z1164,Z1164⟩,(R u107 Z2277 107),Z3501,(R (R (R (R Z5290 u15 15) u79 79) u102 102) u126 126)⟩⟩,⟨⟨⟨Z88,Z6005,Z88,Z88⟩,(R u90 Z1440 90),(R Z2679 u84 84),Z3835⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z6871,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R Z1677 u94 94),Z2879,(R Z4684 u106 106)⟩,⟨⟨Z1000,(R (R Z7334 u16 16) u94 94),Z1000,Z1000⟩,Z2049,(R u63 (R u45 Z3121 45) 63),(R (R (R Z5219 u15 15) u22 22) u79 79)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z7659 u64 64) u94 94),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,(R u49 Z2499 49),Z3598,(R (R (R Z5319 u22 22) u84 84) u102 102)⟩⟩,⟨⟨⟨Z161,(R (R Z6770 u16 16) u94 94),Z161,Z161⟩,Z1477,Z2755,Z3875⟩,⟨⟨Z605,(R (R Z6928 u16 16) u70 70),Z605,Z605⟩,Z1784,(R u113 Z2928 113),(R (R (R Z4931 u15 15) u79 79) u106 106)⟩,⟨⟨Z1076,(R Z7371 u16 16),Z1076,Z1076⟩,(R (R (R Z2099 u72 72) u102 102) u112 112),Z3317,(R (R Z5251 u15 15) u79 79)⟩,⟨⟨(R u90 Z1336 90),(R Z7765 u64 64),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u49 Z2525 49),Z3641,(R (R Z5408 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u8 Z251 8),Z6800,(R u8 Z251 8),(R u8 Z251 8)⟩,(R u63 Z1576 63),(R u63 Z2807 63),(R (R Z4209 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7062 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1873,Z2999,Z4999⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z7399,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u107 Z2229 107),Z3415,(R (R (R Z5269 u15 15) u79 79) u102 102)⟩,⟨⟨Z1365,(R (R Z7795 u64 64) u94 94),Z1365,Z1365⟩,(R u113 Z2557 113),Z3759,(R Z5521 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17262 ok17262)
